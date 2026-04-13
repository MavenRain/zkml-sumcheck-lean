import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import KanTactics

/-!
# Sumcheck Protocol: Core Definitions

Formalizes the interactive sumcheck protocol for functions over finite
fields.  The protocol reduces a claim about the sum of a function
over the boolean hypercube `{0,1}^n` to a single evaluation query
via `n` rounds of prover-verifier interaction.

## Overview

The file is organized into four sections:

1. **Boolean embedding** (`ofBool`).  Maps `Bool` into an arbitrary
   commutative ring: `false |-> 0`, `true |-> 1`.

2. **Hypercube sum** (`hypercubeSum`).  Sums `g : F^n -> F` over all
   boolean assignments `{0,1}^n`.  Defined recursively on `n` (not
   via `Finset.univ.sum` over `Fin n -> Bool`) so that one-round
   completeness is a definitional unfolding rather than a Finset
   induction.

3. **Marginal** (`marginal`, `partialEval`).  Fixes the first
   variable to a field element `x` and sums the remaining `n`
   variables over the hypercube.  Defined directly in terms of
   `hypercubeSum` so that the completeness equation
   `marginal g 0 + marginal g 1 = hypercubeSum (n+1) g` reduces to
   expanding the `Bool` sum.

4. **Protocol transcript** (`Transcript`, `roundTarget`, `roundCheck`,
   `oracleCheck`, `verifierAccepts`).  Models an `n`-round sumcheck
   execution as a sequence of prover polynomials and verifier
   challenges, with the verifier's acceptance predicate.

## Design rationale

The recursive `hypercubeSum` is the key design choice.  In the
standard Finset-based formulation, one-round completeness requires
an explicit bijection between `Fin (n+1) -> Bool` and
`Bool x (Fin n -> Bool)`, plus reasoning about `Finset.sum` over
products.  The recursive definition avoids all of this: peeling one
variable off the hypercube is literally the recursive case.

All tactic proofs use kan-tactics exclusively.
-/

open Finset Polynomial

namespace ZkmlSumcheck

/-! ## Boolean embedding -/

section BoolEmbed

variable {F : Type*} [CommRing F]

/-- Embed `Bool` into a commutative ring: `false |-> 0`, `true |-> 1`. -/
def ofBool : Bool -> F
  | false => 0
  | true => 1

@[simp]
theorem ofBool_false : (ofBool : Bool -> F) false = 0 := rfl

@[simp]
theorem ofBool_true : (ofBool : Bool -> F) true = 1 := rfl

end BoolEmbed

/-! ## Hypercube sum (recursive) -/

section HypercubeSum

variable {F : Type*} [CommRing F]

/-- Sum a function `g : F^n -> F` over the boolean hypercube `{0,1}^n`.

    Defined recursively:
    * `hypercubeSum 0 g = g (!)` (the unique empty assignment)
    * `hypercubeSum (n+1) g = sum_{b in {0,1}} hypercubeSum n (v |-> g(ofBool b :: v))`

    The recursive structure mirrors the sumcheck protocol: each round
    peels off one variable. -/
noncomputable def hypercubeSum : (n : Nat) -> ((Fin n -> F) -> F) -> F
  | 0, g => g Fin.elim0
  | n + 1, g =>
    (univ : Finset Bool).sum fun b =>
      hypercubeSum n (fun v => g (Fin.cons (ofBool b) v))

@[simp]
theorem hypercubeSum_zero (g : (Fin 0 -> F) -> F) :
    hypercubeSum 0 g = g Fin.elim0 := rfl

@[simp]
theorem hypercubeSum_succ {n : Nat} (g : (Fin (n + 1) -> F) -> F) :
    hypercubeSum (n + 1) g =
      (univ : Finset Bool).sum fun b =>
        hypercubeSum n (fun v => g (Fin.cons (ofBool b) v)) := rfl

end HypercubeSum

/-! ## Marginal (partial summation) -/

section Marginal

variable {F : Type*} [CommRing F] {n : Nat}

/-- The first-variable marginal: fix variable 0 to `x`, sum over the
    remaining `n` boolean variables.

    `marginal g x = sum_{v in {0,1}^n} g(x, v_0, ..., v_{n-1})`

    Defined in terms of `hypercubeSum` so that completeness is
    immediate. -/
noncomputable def marginal (g : (Fin (n + 1) -> F) -> F) (x : F) : F :=
  hypercubeSum n (fun v => g (Fin.cons x v))

/-- Partially evaluate a function by fixing the first variable to `r`.

    `partialEval g r` is the function `v |-> g(r :: v)`, which maps
    assignments in `F^n` to `F` by prepending the fixed value `r`.
    This is the operation the verifier implicitly performs when it
    replaces a variable with a challenge: the reduced claim after
    round `i` is about `partialEval g r_i`. -/
def partialEval (g : (Fin (n + 1) -> F) -> F) (r : F) :
    (Fin n -> F) -> F :=
  fun v => g (Fin.cons r v)

/-- Unfolding lemma for `marginal`: exposes the underlying
    `hypercubeSum` call.  Registered as `@[simp]` so that the
    simplifier can reduce `marginal g x` to its definition. -/
@[simp]
theorem marginal_unfold (g : (Fin (n + 1) -> F) -> F) (x : F) :
    marginal g x = hypercubeSum n (fun v => g (Fin.cons x v)) := rfl

/-- The marginal equals the hypercube sum of the partial evaluation. -/
theorem marginal_eq_hypercubeSum (g : (Fin (n + 1) -> F) -> F) (x : F) :
    marginal g x = hypercubeSum n (partialEval g x) := rfl

end Marginal

/-! ## Protocol transcript

A sumcheck execution is modeled as a `Transcript`: a record of the
prover's messages (univariate polynomials, one per round) and the
verifier's messages (random field element challenges, one per round).

The verifier's acceptance predicate `verifierAccepts` conjoins:

  * **Round checks** (`roundCheck`): at each round `i`, the prover's
    polynomial `s_i` must satisfy `s_i(0) + s_i(1) = target_i`, where
    `target_0 = H` (the claimed sum) and `target_i = s_{i-1}(r_{i-1})`
    for subsequent rounds.

  * **Oracle check** (`oracleCheck`): after the final round, the last
    polynomial evaluated at the last challenge must equal the oracle
    value `g(r_1, ..., r_n)`.
-/

section Protocol

variable {F : Type*} [CommRing F]

/-- A sumcheck transcript for an `n`-round protocol over `F`.

    The prover sends one univariate polynomial per round; the verifier
    replies with a random field element challenge.  This structure
    records both sides of the interaction but does not enforce any
    correctness invariant; the invariants are expressed as separate
    propositions (`roundCheck`, `oracleCheck`, `verifierAccepts`). -/
structure Transcript (F : Type*) [Semiring F] (n : Nat) where
  /-- Univariate polynomial sent by the prover at round `i`. -/
  proverPoly : Fin n -> Polynomial F
  /-- Random challenge chosen by the verifier at round `i`. -/
  challenge : Fin n -> F

variable [Fintype F] [DecidableEq F]

/-- The target value for round `i`: the claimed sum `H` at round 0,
    or `s_{i-1}(r_{i-1})` for subsequent rounds. -/
noncomputable def roundTarget {n : Nat} (t : Transcript F n) (claim : F)
    (i : Fin n) : F :=
  match i with
  | ⟨0, _⟩ => claim
  | ⟨k + 1, hk⟩ =>
      Polynomial.eval (t.challenge ⟨k, by omega⟩)
        (t.proverPoly ⟨k, by omega⟩)

/-- The verifier's check at round `i`:
    `s_i(0) + s_i(1) = roundTarget i`. -/
noncomputable def roundCheck {n : Nat} (t : Transcript F n) (claim : F)
    (i : Fin n) : Prop :=
  Polynomial.eval 0 (t.proverPoly i) + Polynomial.eval 1 (t.proverPoly i) =
    roundTarget t claim i

/-- The final oracle check: the last polynomial evaluated at the last
    challenge must equal the oracle value `g(r_1, ..., r_n)`. -/
noncomputable def oracleCheck {n : Nat} (t : Transcript F n) (oracleVal : F) : Prop :=
  if h : 0 < n then
    Polynomial.eval (t.challenge ⟨n - 1, by omega⟩)
      (t.proverPoly ⟨n - 1, by omega⟩) = oracleVal
  else
    True

/-- The verifier accepts: every round check passes and the oracle
    check passes.

    This is the top-level acceptance predicate for the sumcheck
    protocol.  An honest prover produces a transcript where
    `verifierAccepts` holds (completeness), while a cheating prover
    causes `verifierAccepts` to fail with high probability
    (soundness). -/
noncomputable def verifierAccepts {n : Nat} (t : Transcript F n) (claim : F)
    (oracleVal : F) : Prop :=
  (forall (i : Fin n), roundCheck t claim i) /\ oracleCheck t oracleVal

end Protocol

end ZkmlSumcheck
