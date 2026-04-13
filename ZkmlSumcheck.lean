import ZkmlSumcheck.Basic
import ZkmlSumcheck.Completeness
import ZkmlSumcheck.Soundness

/-!
# Sumcheck Protocol: Formal Verification in Lean 4

Machine-checked proofs of completeness and soundness for the
interactive sumcheck protocol over finite fields.

The sumcheck protocol (Lund, Fortnow, Karloff, Nisan 1992) reduces a
claim about the sum of a function over the boolean hypercube `{0,1}^n`
to a single evaluation query, via `n` rounds of prover-verifier
interaction.  It is the core algebraic building block of GKR-style
interactive proofs, which in turn underpin every major ZKML proving
system: DeepProve, Expander/JSTprove (Polyhedra Network), and Jolt
all use sumcheck as their inductive step to verify ML inference layer
by layer.

## Modules

  * `Basic` -- core definitions: `ofBool`, `hypercubeSum`, `marginal`,
    `Transcript`, `roundCheck`, `oracleCheck`, `verifierAccepts`
  * `Completeness` -- `one_round_completeness`: honest prover always
    passes the verifier check
  * `Soundness` -- `card_agree_le_degree`: univariate root bound
    (Schwartz-Zippel kernel); `one_round_soundness`: one-round
    soundness as a corollary; `sumcheck_soundness_error_bound`:
    n-round union bound (statement only, proof is a placeholder)

## Design

The hypercube sum is defined recursively on `n` so that one-round
completeness falls out from expanding the `Bool` sum and applying
`add_comm`.  The marginal is defined as a partial application of
`hypercubeSum`, making the completeness equation definitional up to
the `Bool` sum expansion.

Soundness is factored through the univariate root bound: two distinct
polynomials of degree-difference at most `d` agree on at most `d`
field elements.  This is the kernel that drives each round of the
inductive argument.

## Proof style

All tactic proofs use kan-tactics exclusively (no standard Lean 4
tactics in any `by` block).  Term-mode proof terms are permitted.

## References

  * J. Thaler, "Proofs, Arguments, and Zero-Knowledge", Ch. 4
  * C. Lund, L. Fortnow, H. Karloff, N. Nisan, "Algebraic Methods
    for Interactive Proof Systems", JCSS 1992
-/
