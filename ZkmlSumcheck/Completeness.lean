import ZkmlSumcheck.Basic
import KanTactics

/-!
# Sumcheck Protocol: Completeness

Proves that an honest prover always convinces the verifier.

## Statement

The key theorem `one_round_completeness` states:

    `marginal g 0 + marginal g 1 = hypercubeSum (n+1) g`

In words: if the prover sends the true marginal polynomial
`s(X) = marginal g X`, then `s(0) + s(1)` equals the full hypercube
sum, which is exactly what the verifier checks at each round.

## Proof strategy

Because `hypercubeSum` is defined recursively by peeling the first
variable, and `marginal g x` is `hypercubeSum n (v |-> g(x :: v))`,
both sides of the equation share the same recursive skeleton.  The
proof proceeds in six `kan_rw` steps:

  1. Unfold `marginal g 0` and `marginal g 1` (definitional, via `rfl`).
  2. Unfold `hypercubeSum (n+1) g` to a sum over `Bool` (definitional).
  3. Rewrite `Finset.univ : Finset Bool` to `{true, false}` via
     `Fintype.univ_bool`.
  4. Expand the two-element sum via `Finset.sum_pair`.
  5. Replace `ofBool true` with `1` and `ofBool false` with `0`
     (definitional).
  6. Close with `add_comm`.

Each `kan_rw` argument is wrapped in `show TYPE from PROOF` to work
around a typeclass elaboration limitation in the kan-tactics
`kan_rw`/`kan_simp_only` implementation (they call `elabTerm`
without type context, which causes typeclass resolution to get stuck
for polymorphic lemma names).

All tactic proofs use kan-tactics exclusively.
-/

open Finset

namespace ZkmlSumcheck

variable {F : Type*} [CommRing F] {n : Nat}

/-! ## One-round completeness -/

/-- **One-round completeness.**

    `marginal g 0 + marginal g 1 = hypercubeSum (n+1) g`

    The honest prover's marginal, evaluated at `0` and `1` and summed,
    equals the full hypercube sum. -/
theorem one_round_completeness (g : (Fin (n + 1) -> F) -> F) :
    marginal g 0 + marginal g 1 = hypercubeSum (n + 1) g := by
  -- Unfold marginal (definitional)
  kan_rw [show marginal g (0 : F) =
      hypercubeSum n (fun v => g (Fin.cons 0 v)) from rfl]
  kan_rw [show marginal g (1 : F) =
      hypercubeSum n (fun v => g (Fin.cons 1 v)) from rfl]
  -- Unfold hypercubeSum (n+1) (definitional)
  kan_rw [show hypercubeSum (n + 1) g =
      (Finset.univ : Finset Bool).sum (fun b =>
        hypercubeSum n (fun v => g (Fin.cons (ofBool b) v))) from rfl]
  -- Expand Finset.univ for Bool
  kan_rw [show (Finset.univ : Finset Bool) = ({true, false} : Finset Bool)
      from Fintype.univ_bool]
  -- Expand the pair sum
  kan_rw [show ({true, false} : Finset Bool).sum
      (fun b => hypercubeSum n (fun v => g (Fin.cons (ofBool b) v))) =
    hypercubeSum n (fun v => g (Fin.cons (ofBool true) v)) +
    hypercubeSum n (fun v => g (Fin.cons (ofBool false) v))
      from Finset.sum_pair (Ne.symm Bool.false_ne_true)]
  -- ofBool true = 1 and ofBool false = 0 (definitional)
  kan_rw [show ofBool true = (1 : F) from rfl]
  kan_rw [show ofBool false = (0 : F) from rfl]
  -- Now: A + B = B + A
  kan_exact add_comm _ _

end ZkmlSumcheck
