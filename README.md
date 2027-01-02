# Bilinear and Two-Step Nilpotent Ergodic Averages Collapse into Centralizer Boxes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/MMNNW.TQJBN  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25853258  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25853257

## Abstract

While L²-norm convergence of multiple ergodic averages for measure-preserving actions of nilpotent groups was established by Walsh, almost-everywhere pointwise convergence and pointwise Gowers uniformity beyond distal systems remain widely open, even for linear bilinear averages (1/N) ∑_(n=1..N) f_1(T_U^n x) f_2(T_V^n x) of the discrete Heisenberg group H_3(ℤ). We introduce commutator-box peeling, a quantitative finite-scale reduction method that collapses non-abelian nilpotent multiple ergodic averages and all integrated finite-interval Gowers U^(s+1)([1,N])-moments of ∏_(m=1..k) f_m(T_m^n x)—for arbitrary distinct pairs in c-step nilpotent groups and arbitrary pairwise distinct k-tuples in 2-step nilpotent groups—into explicit finite-scale boxes supported inside the centralizer C_G(T_l), and inside the abelian subgroup ⟨T_l, Z(G)⟩ whenever G is 2-step nilpotent and T_l fails to commute with every other T_m (or whenever the Engel length equals c for c-step pairs). First, for any two transformations U, V in a c-step nilpotent group G of arbitrary step c ≥ 1, an exact iterated-commutator identity reduces every finite-interval Gowers U^(s+1)([1,N])-moment and every weighted L²-average (uniformly over 1-bounded weights) in r ≤ c steps, with explicit constant 2^(s+2) independent of c, to a commuting (s+2)-fold box along (U, y_r(h)) where y_r is the terminal Engel commutator. Second, for arbitrary k ≥ 2 pairwise distinct elements T_1, …, T_k of any 2-step nilpotent group G, a two-phase commuting/non-commuting symbolic PET reduction with a zero-shift specialization invariant and closed-form central PET collapses every Gowers U^(s+1)([1,N])-moment and weighted L²-average into a non-degenerate box inside C_G(T_l). Even though every homomorphism G → ℤ vanishes on [G, G], restricting to the subgroup H ≤ C_G(T_l) containing the commutator box permits l-transverse homomorphisms φ : H → ℤ that do not vanish on commutators. This yields quantitative N^(−γ) Gowers decay for H-covariant φ-martingale differences, unconditional simultaneous-nilsequence reduction to the abelian-subgroup Pinsker factor Π_H(X) (strictly refining the full-group Pinsker factor Π_G(X)), and unconditional simultaneous-nilsequence convergence for Bernoulli and K-subgroup actions. Inside zero H_3(ℤ)-entropy (where Π_(H_3(ℤ))(X) = ℬ), we exhibit an explicit faithful automorphism action of H_3(ℤ) on the solenoid product Σ_6^ℤ with h_(H_3(ℤ))(Σ_6^ℤ) = 0 yet trivial subgroup half-space tails for every non-central element outside ⟨V, Z⟩, proving simultaneous-nilsequence convergence for all pairwise distinct non-identity k-tuples with at most one element in ⟨V, Z⟩. Finally, combining commutator-box peeling with a self-contained Mal'cev coordinate word-length bound and edge-cover Gowers boosting removes the α > 1 Borel–Cantelli barrier for pointwise Gowers uniformity and simultaneous-nilsequence convergence of stationary real Gaussian actions of finitely generated nilpotent groups G with arbitrarily slow logarithmic covariance decay |φ(g)| = O((log(2 + |g|_G))^(−α)) (α > 0; fixed arbitrary bounded weights for α > 2^(r_0−1)), separated from half-space peeling by an explicit zero-H_3(ℤ)-entropy singular Riesz-product Gaussian Heisenberg action whose finite coordinate-grid half-space tails on ⟨U, Z⟩ and ⟨V, Z⟩ are full. A quantitative multiple-mixing criterion and a sharpness counterexample complete the paper.

## Contents

- `paper/pointwise_gowers_nilpotent_groups_v1.pdf`: the paper (v1, 33 pages).
- `paper/pointwise_gowers_nilpotent_groups_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 23:55:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982537** (`2026-12-31 23:59:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
