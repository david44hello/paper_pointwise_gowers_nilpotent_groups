<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given two cited theorems from the literature (listed below; no custom axioms are added).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean's kernel. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pointwise_gowers_nilpotent_groups/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Bilinear and Two-Step Nilpotent Ergodic Averages Collapse into Centralizer Boxes

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_pointwise_gowers_nilpotent_groups).

All twenty-one main theorem and corollary statements of the paper (Theorems 2(a)–(b), 3, 5(a)–(b), Corollary 6(a)–(b), and Theorems 7(a)–(c), 8(a)–(c), and 9(a)–(b)) are formalized, compared with Comparator, and proved in pure Mathlib (`v4.37.1`) using only Lean's three standard axioms. Ten of the twenty-one compared statements are completely unconditional; eleven take one or both of two explicitly named published nilsequence results from the literature (`HostKraNilsequenceCriterion` and `LeibmanNilsequenceLimit`) as explicit Lean hypotheses (not proved in this repository), with no custom axioms and no steps of the paper's own proofs assumed. All fourteen supporting statements (Definition 1 subgroup properties and Lemmas 11–15) are also proved in the library (thirteen unconditionally, and Lemma 11(d) given `HostKraNilsequenceCriterion`).

For the proof architecture, file layout, and modeling details, see [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Main results proved and compared

| Paper result | Lean declaration | What Lean proves | Assumed inputs |
| --- | --- | --- | --- |
| Theorem 2(a) | `NilpotentGowers.Statements.thm_engel_a` | Exact `c`-step Engel-commutator Gowers `U^{s+1}([1,N])` box bound with constant `2^{s+2}` independent of `c` and exponent `2^{-r}`. | None |
| Theorem 2(b) | `NilpotentGowers.Statements.thm_engel_b` | Uniformly weighted `L^2` Engel-commutator peeling bound over all 1-bounded weights with exponent `2^{-(r+1)}`. | None |
| Theorem 3 | `NilpotentGowers.Statements.thm_2step` | Two-phase `k`-fold central-box reduction for `2`-step nilpotent groups into `C_G(T_l)` (and into `⟨T_l, Z(G)⟩` when no other `T_m` commutes with `T_l`) with `s`-independent Gowers `U^{s+1}` and uniformly weighted `L^2` bounds. | None |
| Theorem 5(a) (Case I) | `NilpotentGowers.Statements.thm_halfspace_a_caseI` | Quantitative `N^{-γ}` Gowers `U^{s+1}` and uniformly weighted `L^2` decay for `H_{U,V}`-covariant `φ`-martingale differences with 1-transverse `φ`. | None |
| Theorem 5(a) (Case II) | `NilpotentGowers.Statements.thm_halfspace_a_caseII` | Quantitative `N^{-γ}` Gowers `U^{s+1}` and uniformly weighted `L^2` decay for `H`-covariant `φ`-martingale differences on `2`-step `k`-tuples. | None |
| Theorem 5(b) (Case I) | `NilpotentGowers.Statements.thm_halfspace_b_caseI` | Pointwise Gowers `U^q` uniformity (unconditional), fixed-weight a.e. vanishing (unconditional), and simultaneous nilsequence vanishing for `c`-step pairs. | `[HK]` for nilsequence vanishing only |
| Theorem 5(b) (Case II) | `NilpotentGowers.Statements.thm_halfspace_b_caseII` | Pointwise Gowers `U^q` uniformity (unconditional), fixed-weight a.e. vanishing (unconditional), and simultaneous nilsequence vanishing for `2`-step `k`-tuples. | `[HK]` for nilsequence vanishing only |
| Corollary 6(a) (Case I) | `NilpotentGowers.Statements.cor_pinsker_a_caseI` | Existence of 1-transverse `φ` and reduction to the abelian-subgroup Pinsker factor `Π_H(X)` for finitely generated abelian `H_{U,V}`. | `[HK]` for nilsequence vanishing only |
| Corollary 6(a) (Case II) | `NilpotentGowers.Statements.cor_pinsker_a_caseII` | Existence of `l`-transverse `φ` and reduction to the abelian-subgroup Pinsker factor `Π_H(X)` for finitely generated abelian `H` on `2`-step `k`-tuples. | `[HK]` for nilsequence vanishing only |
| Corollary 6(b) | `NilpotentGowers.Statements.cor_pinsker_b` | Simultaneous-nilsequence convergence for torsion-free `c`-step nilpotent actions whose relevant finitely generated abelian subgroups `H_l` have trivial Pinsker factor. | `[HK]`, `[Leibman]` |
| Corollary 6(b) (Bernoulli) | `NilpotentGowers.Statements.cor_pinsker_b_bernoulli` | Simultaneous-nilsequence convergence for Bernoulli shifts of countable torsion-free `c`-step nilpotent groups. | `[HK]`, `[Leibman]` |
| Theorem 7(a) | `NilpotentGowers.Statements.thm_solenoid_a` | Explicit faithful measure-preserving continuous automorphism action of `H_3(ℤ)` on `Σ_6^ℤ` with zero `H_3(ℤ)`-entropy. | None |
| Theorem 7(b) | `NilpotentGowers.Statements.thm_solenoid_b` | Explicit trivial-tail covariant filtrations on `C_{H_3(ℤ)}(T)` for `a ≠ 0` (arbitrary `φ(T_0) = λ`, `φ(Z) = -1`) and on `⟨T⟩` for `T ∈ ⟨V, Z⟩ \ {1}`. | None |
| Theorem 7(c) | `NilpotentGowers.Statements.thm_solenoid_c` | Simultaneous-nilsequence convergence on the zero-entropy solenoid action for all pairwise distinct `k`-tuples in `H_3(ℤ) \ {1}` with at most one element in `⟨V, Z⟩`. | `[HK]`, `[Leibman]` |
| Theorem 8(a) (Case I) | `NilpotentGowers.Statements.thm_gaussian_a_caseI` | Product factor reduction on `X_0 × X_φ` for `c`-step pairs with arbitrary logarithmic decay `α > 0` (and fixed arbitrary bounded weights when `α > 2^{r-1}`). | `[HK]` for nilsequence vanishing only |
| Theorem 8(a) (Case II) | `NilpotentGowers.Statements.thm_gaussian_a_caseII` | Product factor reduction on `X_0 × X_φ` for `2`-step `k`-tuples with arbitrary logarithmic decay `α > 0` (and fixed arbitrary bounded weights when `α > 2^{r_0-1}`). | `[HK]` for nilsequence vanishing only |
| Theorem 8(b) | `NilpotentGowers.Statements.thm_gaussian_b` | Simultaneous-nilsequence convergence on stationary real Gaussian actions of torsion-free finitely generated `c`-step nilpotent groups with any logarithmic decay `α > 0`. | `[HK]`, `[Leibman]` |
| Theorem 8(c) | `NilpotentGowers.Statements.thm_gaussian_c` | Zero-entropy singular Riesz-product Gaussian `H_3(ℤ)`-action for every `0 < α < 1/2` with zero entropies on `H_3(ℤ)`, `⟨U, Z⟩`, `⟨V, Z⟩`, full coordinate and finite coordinate-grid half-space tails, and simultaneous nilsequence convergence for `k ≥ 2`. | `[HK]`, `[Leibman]` for part (iii) only |
| Theorem 9(a) (Case I) | `NilpotentGowers.Statements.thm_mixing_a_caseI` | Quantitative multiple mixing at order `2^{s+2}` with `β > 2^r` implies fixed-weight vanishing (`s = 0`), Gowers `U^{s+1}` vanishing (`s ≥ 1`), and simultaneous `U^q` and polynomial-phase vanishing. | None |
| Theorem 9(a) (Case II) | `NilpotentGowers.Statements.thm_mixing_a_caseII` | Quantitative multiple mixing at order `2^{s+1+t_0+L}` with `β > 2^{r_0}` for `2`-step `k`-tuples implies fixed-weight, Gowers `U^{s+1}`, and simultaneous `U^q` and polynomial-phase vanishing. | None |
| Theorem 9(b) | `NilpotentGowers.Statements.thm_mixing_b` | Sharpness of commutator transversality: faithful `H_3(ℤ)`-action with `φ(U) = 1`, `φ(Z) = 0`, trivial tail and `⟨U⟩`-Pinsker orthogonality, yet `f_1(U^n x) f_2(V^n x) = 1` identically. | None |

## What is assumed

No custom axioms, no unchecked computer calculations, and no steps of this paper's own proofs are assumed. Two published results from the literature are passed explicitly as `Prop`-valued hypotheses where nilsequence convergence is deduced; these two external results are not proved in this repository:

1. **`HostKraNilsequenceCriterion` (`[HK]`):** B. Host and B. Kra, *Uniformity seminorms on $\ell^\infty$ and applications*, J. Anal. Math. 108 (2009), 219–276, Proposition 2.2 and Corollary 2.14 ([DOI 10.1007/s11854-009-0024-1](https://doi.org/10.1007/s11854-009-0024-1)). For `q ≥ 2`, any 1-bounded sequence satisfying the Host–Kra uniformity condition is orthogonal to every `(q - 1)`-step nilsequence. (The `q = 1` case is proved directly in Lean.)
2. **`LeibmanNilsequenceLimit` (`[Leibman]`):** A. Leibman, *Pointwise convergence of ergodic averages for polynomial sequences of translations on a nilmanifold*, Ergodic Theory Dynam. Systems 25 (2005), no. 1, 201–213, Theorem A ([DOI 10.1017/S0143385704000215](https://doi.org/10.1017/S0143385704000215)). Every finite-step nilsequence has a convergent Cesàro mean.

All finite-scale commutator-box reductions (Theorems 2 and 3), quantitative half-space peeling bounds (Theorem 5(a)), pointwise Gowers uniformity and fixed-weight vanishing (Theorems 5(b), 8(a), 9(a)), the zero-entropy solenoid construction and filtrations (Theorems 7(a)–(b)), the singular Riesz-product Gaussian action, zero-entropy bounds, and full half-space tails (Theorem 8(c)(i)–(ii)), the sharpness counterexample (Theorem 9(b)), and all supporting lemmas (Lemmas 11(a)–(c), 11(e), 12, 13, 14, and 15) are proved unconditionally from Mathlib.

## How to verify

Install [elan](https://github.com/leanprover/elan) (which selects the pinned Lean `v4.37.1` toolchain from `lean-toolchain`), then from this `lean/` directory run:

```bash
bash scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and 35 axiom reports.
```

To run Comparator directly after the build:

```bash
lake --no-cache comparator
```

Expected final line:

```text
Your solution is okay!
```

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [../LICENSE](../LICENSE).
