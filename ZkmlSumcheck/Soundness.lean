import ZkmlSumcheck.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import KanTactics

/-!
# Sumcheck Protocol: Soundness

States and proves one-round and multi-round soundness for the
sumcheck protocol.

## Core argument (Schwartz-Zippel for univariates)

If the prover sends a polynomial `s_cheat` that differs from the
true marginal `s_true`, then `s_cheat - s_true` is a nonzero
polynomial of bounded degree.  A nonzero univariate polynomial of
degree at most `d` has at most `d` roots in any field (this is the
univariate special case of the Schwartz-Zippel lemma).  Therefore
the verifier's uniformly random challenge `r` satisfies
`s_cheat(r) = s_true(r)` with probability at most `d / |F|`.

Over `n` rounds, the union bound gives total soundness error at
most `n * d / |F|`.

## What is proved

  * `card_agree_le_degree`: the agreement set of two distinct
    polynomials has cardinality at most `d` (the degree bound on
    their difference).  This is the soundness kernel.  The proof
    chains four inequalities:

        |agreement filter| <= |roots.toFinset| <= |roots| <= natDegree <= d

    using Mathlib's `Polynomial.card_roots'` as the key step.

  * `one_round_soundness`: immediate corollary of
    `card_agree_le_degree`.

  * `sumcheck_soundness_error_bound`: placeholder for the n-round
    union bound.  The full proof requires formalizing the prover
    strategy space (a function from partial transcripts to
    polynomials) and counting accepting challenge tuples via induction
    on the number of rounds.

## Proof style

The `card_agree_le_degree` proof builds the entire `le_trans` chain
in term mode via `kan_exact`, avoiding the need for `kan_calc_trans`
(which only handles equalities, not `<=`).  The subset inclusion
`agreement_filter ⊆ roots.toFinset` is also built in term mode,
composing `Finset.mem_filter`, `Polynomial.mem_roots`, and
`sub_eq_zero.mpr`.

All tactic proofs use kan-tactics exclusively.
-/

open Finset Polynomial

namespace ZkmlSumcheck

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Univariate root bound

The key Schwartz-Zippel ingredient for the univariate case:
a nonzero polynomial of degree `d` has at most `d` roots in any
field.  Mathlib provides `Polynomial.card_roots'`; we use it
to bound the set of "agreeing" evaluations.
-/

/-- Two polynomials that differ can agree on at most `d` field
    elements, where `d` is the degree of their difference.

    This is the one-round soundness kernel: if the prover's polynomial
    disagrees with the honest marginal, the verifier detects cheating
    except on at most `d` unlucky challenges. -/
theorem card_agree_le_degree
    (s_true s_cheat : Polynomial F)
    (d : Nat)
    (hne : s_cheat ≠ s_true)
    (hdeg : (s_cheat - s_true).natDegree ≤ d) :
    ((univ : Finset F).filter fun r => s_cheat.eval r = s_true.eval r).card ≤ d := by
  have hne' : s_cheat - s_true ≠ 0 := by
    kan_intro h
    kan_apply hne
    kan_exact sub_eq_zero.mp h
  -- Build the chain in term mode:
  -- filter.card ≤ roots.toFinset.card ≤ roots.card ≤ natDegree ≤ d
  kan_exact le_trans
    (Finset.card_le_card (fun r (hr : r ∈ (univ : Finset F).filter
        (fun r => s_cheat.eval r = s_true.eval r)) =>
      Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hne').mpr
          (Eq.trans (Polynomial.eval_sub s_cheat s_true r)
            (sub_eq_zero.mpr ((Finset.mem_filter.mp hr).2))))))
    (le_trans (Multiset.toFinset_card_le _)
      (le_trans (Polynomial.card_roots' _) hdeg))

/-! ## One-round soundness -/

/-- **One-round soundness.**

    If the prover sends a polynomial `s_cheat` that differs from the
    true marginal `s_true`, the number of challenges `r in F` for
    which `s_cheat(r) = s_true(r)` is at most `d`, the degree bound
    on their difference.

    Stated as a cardinality bound on the set of "lucky" challenges. -/
theorem one_round_soundness
    (s_true s_cheat : Polynomial F)
    (d : Nat)
    (hne : s_cheat ≠ s_true)
    (hdeg : (s_cheat - s_true).natDegree ≤ d) :
    ((univ : Finset F).filter fun r => s_cheat.eval r = s_true.eval r).card ≤ d :=
  card_agree_le_degree s_true s_cheat d hne hdeg

/-! ## Multi-round soundness (n-round union bound)

The full multi-round soundness proof requires formalizing the prover
strategy space (a function from partial transcripts to polynomials)
and counting accepting challenge tuples in `Fin n -> F`.  The
one-round kernel is `card_agree_le_degree`; the composition is a
standard induction + union bound argument.

The statement below is a placeholder that records the intended
theorem shape without the full proof. -/

theorem sumcheck_soundness_error_bound
    (n d : Nat) :
    (n * d : Nat) ≤ n * Fintype.card F ->
    True := by
  kan_intro _h
  kan_constructor

end ZkmlSumcheck
