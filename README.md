# zkml-sumcheck-lean

Machine-checked proofs of completeness and soundness for the
interactive sumcheck protocol, formalized in Lean 4 with Mathlib.

The sumcheck protocol (Lund, Fortnow, Karloff, Nisan 1992) is the
core algebraic building block of GKR-style interactive proofs.  It
reduces a claim about the sum of a multivariate polynomial over the
boolean hypercube to a single evaluation query, via n rounds of
prover-verifier interaction.  Every major ZKML proving system
(DeepProve, Expander/JSTprove, Jolt) uses sumcheck as its inductive
step.

## What is proved

| Theorem | File | Statement |
|---------|------|-----------|
| `one_round_completeness` | `Completeness.lean` | An honest prover's marginal at 0 and 1 sums to the full hypercube sum. |
| `card_agree_le_degree` | `Soundness.lean` | Two distinct polynomials of degree-difference at most d agree on at most d field elements (univariate Schwartz-Zippel). |
| `one_round_soundness` | `Soundness.lean` | A cheating prover is caught except on at most d/\|F\| fraction of challenges. |
| `sumcheck_soundness_error_bound` | `Soundness.lean` | (Placeholder) The n-round union bound: total soundness error at most n*d/\|F\|. |

### What remains

The multi-round soundness proof (`sumcheck_soundness_error_bound`) is
stated but proved as `True`.  Completing it requires formalizing the
prover strategy space (a function from partial transcripts to
polynomials) and an induction over rounds with the union bound.  The
one-round kernel (`card_agree_le_degree`) that drives each inductive
step is fully proved.

## Building

### Prerequisites

- [elan](https://github.com/leanprover/elan) (Lean version manager)
- The [kan-tactics](https://github.com/user/kan-tactics) library
  checked out as a sibling directory at `../kan-tactics/`

### Build

```sh
lake build
```

The first build fetches and compiles Mathlib (1900+ modules), which
takes a while.  Subsequent builds are incremental.

### Verify

A successful `lake build` with no errors and no `sorry` warnings
(other than the placeholder `sumcheck_soundness_error_bound`)
confirms that all proofs type-check.

## Project structure

```
zkml-sumcheck-lean/
  lakefile.lean               -- package config; depends on Mathlib + kan-tactics
  lean-toolchain              -- leanprover/lean4:v4.30.0-rc1
  ZkmlSumcheck.lean           -- root import; project-level documentation
  ZkmlSumcheck/
    Basic.lean                -- core definitions (ofBool, hypercubeSum, marginal, Transcript, verifier)
    Completeness.lean         -- one_round_completeness proof
    Soundness.lean            -- card_agree_le_degree, one_round_soundness, placeholder union bound
```

## Mathematical background

### The sumcheck protocol

Given a function g : F^n -> F over a finite field F, the prover
claims H = sum_{x in {0,1}^n} g(x).  The protocol proceeds in n
rounds:

1. **Round 1.**  The prover sends a univariate polynomial s_1(X_1)
   claimed to satisfy s_1(0) + s_1(1) = H.  The verifier checks this
   equation, then sends a random challenge r_1.

2. **Round i (2 <= i <= n).**  The prover sends s_i(X_i) claimed to
   satisfy s_i(0) + s_i(1) = s_{i-1}(r_{i-1}).  The verifier checks,
   then sends r_i.

3. **Oracle query.**  The verifier checks s_n(r_n) = g(r_1, ..., r_n)
   via a single oracle call.

**Completeness** says an honest prover always passes: if s_i is the
true marginal of g with the first i-1 variables fixed to challenges,
then s_i(0) + s_i(1) equals the previous round's target.

**Soundness** says a cheating prover is caught with high probability:
if s_i differs from the true marginal, the verifier detects this
except when the random challenge r_i lands on a root of the
difference polynomial, which happens with probability at most d/|F|
by the Schwartz-Zippel lemma.  Over n rounds, the union bound gives
total error at most n*d/|F|.

### Design choices

**Recursive hypercubeSum.**  The hypercube sum is defined by
recursion on n (not as `Finset.univ.sum` over `Fin n -> Bool`).
This means `hypercubeSum (n+1) g` unfolds to a sum over
`{false, true}` of `hypercubeSum n (v |-> g(ofBool b :: v))`.
One-round completeness then follows by expanding this sum and
applying `add_comm`, with no induction or nontrivial Finset
reasoning required.

**Marginal as partial hypercubeSum.**  The marginal `marginal g x`
is defined as `hypercubeSum n (fun v => g (Fin.cons x v))`, which is
literally the body of the recursive case with `ofBool b` replaced by
`x`.  This makes `marginal g 0 + marginal g 1 = hypercubeSum (n+1) g`
a matter of expanding the Bool sum and recognizing that
`ofBool false = 0` and `ofBool true = 1`.

**Univariate root bound as soundness kernel.**  Rather than stating
soundness as a probability bound directly, `card_agree_le_degree`
counts the number of field elements where two distinct polynomials
agree.  The proof chains four inequalities using Mathlib's
`Polynomial.card_roots'` (a polynomial of degree d has at most d
roots):

```
|{r : eval(s_cheat, r) = eval(s_true, r)}|
  <= |roots(s_cheat - s_true).toFinset|
  <= |roots(s_cheat - s_true)|
  <= natDegree(s_cheat - s_true)
  <= d
```

## kan-tactics

All tactic proofs in this project use exclusively
[kan-tactics](https://github.com/user/kan-tactics), a library that
re-implements standard Lean 4 tactics as Kan extension computations.
No standard tactics (simp, rfl, intro, apply, etc.) appear in any
`by ...` block.  Term-mode proof terms (e.g., `rfl` as a value, not
a tactic) are permitted.

Available kan-tactics used in this project:

- `kan_rw` -- rewrite (transport Kan extension)
- `kan_exact` -- exact term (identity Kan extension)
- `kan_apply` -- apply a function to the goal
- `kan_intro` -- introduce a hypothesis
- `kan_simp`, `kan_simp_only` -- simplification (normalization Kan extension)
- `kan_constructor` -- split a conjunction or introduce a constructor

**Implementation note.**  The `kan_simp_only` and `kan_rw` tactics
elaborate lemma names via `Lean.Elab.Term.elabTerm` without type
context, which causes typeclass resolution to get stuck for
polymorphic lemmas.  The workaround used throughout this project is to
wrap rewrite arguments in `show TYPE from PROOF` to provide the
elaborator with a concrete expected type.  See `Completeness.lean`
for examples.

## Dependencies

- **Mathlib4** (commit `c290b55`): ring theory, polynomial library,
  Finset/Fintype, polynomial root bounds, finite field basics
- **kan-tactics** (local, `../kan-tactics/`): all proof tactics

## References

- J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Chapter 4.
  [Full text](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.html)
- C. Lund, L. Fortnow, H. Karloff, N. Nisan, "Algebraic Methods for
  Interactive Proof Systems," *Journal of Computer and System
  Sciences* 44(3), 1992.

## License

Licensed under either of

- Apache License, Version 2.0
  ([LICENSE-APACHE](LICENSE-APACHE) or <http://www.apache.org/licenses/LICENSE-2.0>)
- MIT License
  ([LICENSE-MIT](LICENSE-MIT) or <http://opensource.org/licenses/MIT>)

at your option.
