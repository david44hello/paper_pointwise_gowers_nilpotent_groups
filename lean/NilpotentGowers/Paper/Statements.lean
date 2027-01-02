-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs
import NilpotentGowers.Proofs.Gowers
import NilpotentGowers.Proofs.SmallVal
import NilpotentGowers.Proofs.EngelBox
import NilpotentGowers.Proofs.Malcev
import NilpotentGowers.Proofs.TwoStepPET
import NilpotentGowers.Proofs.BirkhoffMartingale
import NilpotentGowers.Proofs.HalfSpace
import NilpotentGowers.Proofs.Pinsker
import NilpotentGowers.Proofs.BernoulliPinsker
import NilpotentGowers.Proofs.Solenoid
import NilpotentGowers.Proofs.EdgeCover
import NilpotentGowers.Proofs.Gaussian
import NilpotentGowers.Proofs.MixingSharpness
import NilpotentGowers.Proofs.MixingCaseII
import NilpotentGowers.Proofs.GaussianSep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Statements

/-! # Paper Statements for Nilpotent Ergodic Averages and Centralizer Boxes

All numbered theorems, corollaries, and lemmas match version 1 of the paper.
The only external published inputs are `HostKraNilsequenceCriterion` ([HK], 2009)
and `LeibmanNilsequenceLimit` ([Leibman], 2005), passed explicitly where used.
-/

/-! ## Lemma 11: Gowers norms, L¹ stability, Host–Kra criterion, and weight elimination -/

/-- Lemma 11(a): For `N ≥ 1` and `q ≥ 2`, `‖a‖_{U^q([1,N])}^{2^q}` is real and non-negative,
Gowers–Cauchy–Schwarz, the triangle inequality, and definiteness on `[1, N]` hold,
and for every `q ≥ 1`, `‖a‖_{U^q([1,N])} ≤ 2^{1/4} ‖a‖_{U^{q+1}([1,N])}`. -/
theorem lem_gowers_a {N : ℕ} (hN : 1 ≤ N) :
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
      (gowersPow q N a).im = 0 ∧ 0 ≤ (gowersPow q N a).re) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : (Fin q → Bool) → ℤ → ℂ),
      ‖gowersInner q N a‖ ≤ ∏ ω : Fin q → Bool, gowersNorm q N (a ω)) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a b : ℤ → ℂ),
      gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ),
      gowersNorm q N a = 0 ↔ ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → a n = 0) ∧
    (∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ → ℂ),
      gowersNorm q N a ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * gowersNorm (q + 1) N a) :=
  NilpotentGowers.Proofs.Gowers.lem_gowers_a hN

/-- Lemma 11(b): For `N ≥ 1`, `q ≥ 1`, `M ≥ 0`, and `|a(n)| ≤ M` on `[1, N]`
(with no `L^∞` bound assumed on `b`), `‖a‖_{U^q} ≤ 2^{q/2^q} M` and asymmetric `L¹` stability holds. -/
theorem lem_gowers_b {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) {M : ℝ} (hM : 0 ≤ M)
    (a b : ℤ → ℂ) (ha : ∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) :
    gowersNorm q N a ≤ (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) * M ∧
    (gowersNorm q N a) ^ (2 ^ q) ≤
      gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
        ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
          (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) :=
  NilpotentGowers.Proofs.Gowers.lem_gowers_b hN hq hM a b ha

/-- Lemma 11(c): Lacunary interpolation (eq. (21)) for `1`-bounded `a : ℤ → ℂ`, `1 ≤ N ≤ M`,
`q ≥ 1`, and its lacunary-subsequence convergence corollary. -/
theorem lem_gowers_c {q : ℕ} (hq : 1 ≤ q) (a : ℤ → ℂ) (ha : ∀ n : ℤ, ‖a n‖ ≤ 1) :
    (∀ (N M : ℕ), 1 ≤ N → N ≤ M →
      gowersNorm q N a ≤
        ((M : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q M a +
          2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ))) ∧
    ((∀ ρ : ℚ, 1 < ρ → ρ < 2 →
        Tendsto (fun j : ℕ => gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ a) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => gowersNorm q N a) atTop (𝓝 0)) :=
  NilpotentGowers.Proofs.Gowers.lem_gowers_c hq a ha

/-- Lemma 11(d): Host–Kra nilsequence criterion (eq. (22)); internally `q = 1` does not invoke
`HostKraNilsequenceCriterion`, while `q ≥ 2` uses the explicit published input `hHK`. -/
theorem lem_gowers_d (hHK : HostKraNilsequenceCriterion) {q : ℕ} (hq : 1 ≤ q)
    (a : ℤ → ℂ) (ha : ∀ n : ℤ, ‖a n‖ ≤ 1) (hcond : SatisfiesHKCondition q a) :
    ∀ (ψ : ℤ → ℂ), IsNilsequence (q - 1) ψ →
      Tendsto (fun N : ℕ => weightedErgAvg N ψ a) atTop (𝓝 0) :=
  NilpotentGowers.Proofs.Gowers.lem_gowers_d hHK hq a ha hcond

/-- Lemma 11(e): Universal weight elimination (eq. (23)) for any group `G`, measure-preserving
action `S`, measurable bounded `f_1, ..., f_k`, `1`-bounded weights `w`, and `N ≥ 1`. -/
theorem lem_gowers_e {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k N : ℕ} (hN : 1 ≤ N)
    (T : Fin k → G) (f : Fin k → X → ℂ)
    (hf_meas : ∀ m, Measurable (f m))
    (hf_bdd : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (w : ℤ → ℂ) (hw : ∀ n : ℤ, ‖w n‖ ≤ 1) :
    ∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ ≤
      Real.sqrt
        (∫ p : X × X,
          ‖ergAvg N (orbitProd (prodMPSystem S S) T
            (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p)‖ ^ 2 ∂(μ.prod μ)) :=
  NilpotentGowers.Proofs.universal_weight_elim S hN T f hf_meas hf_bdd w hw

/-! ## Lemma 12: Polynomial small-value count -/

/-- Lemma 12(a): Schwartz–Zippel zero count for a nonzero integer-valued polynomial
`P ∈ ℚ[x_1, ..., x_d]` of total degree `D ≥ 1` on `(-N, N)^d ∩ ℤ^d` (`N ≥ 1`). -/
theorem lem_smallval_a {d N : ℕ} (hN : 1 ≤ N)
    (P : MvPolynomial (Fin d) ℚ) (hP : P ≠ 0) (hdeg : 1 ≤ P.totalDegree)
    (hint : ∀ x : Fin d → ℤ, ∃ z : ℤ, MvPolynomial.eval (fun i => (x i : ℚ)) P = (z : ℚ)) :
    ((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
      (fun x => MvPolynomial.eval (fun i => (x i : ℚ)) P = 0)).card ≤
      P.totalDegree * (2 * N - 1) ^ (d - 1) :=
  NilpotentGowers.Proofs.lem_smallval_a hN P hP hdeg hint

/-- Lemma 12(b): Polynomial small-value count (eq. (24)) for a nonzero integer-valued polynomial
`P ∈ ℚ[x_1, ..., x_d]` of total degree `D ≥ 1`, uniform in `N ≥ 1` and `M ≥ 0`. -/
theorem lem_smallval_b {d : ℕ}
    (P : MvPolynomial (Fin d) ℚ) (hP : P ≠ 0) (hdeg : 1 ≤ P.totalDegree)
    (hint : ∀ x : Fin d → ℤ, ∃ z : ℤ, MvPolynomial.eval (fun i => (x i : ℚ)) P = (z : ℚ)) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (M : ℝ), 0 ≤ M →
      (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => |(MvPolynomial.eval (fun i => (x i : ℚ)) P : ℝ)| ≤ M)).card : ℝ) ≤
        C_P * (M + 1) * ((2 * (N : ℝ) - 1) ^ (d - 1)) :=
  NilpotentGowers.Proofs.lem_smallval_b P hP hdeg hint

/-! ## Lemma 13: Mal'cev polynomial coordinates and collector word-length bound -/

/-- Lemma 13(a): Every finitely generated `c`-step nilpotent group `G` (with symmetric generating
set `S`) has every subgroup finitely generated, finite normal torsion subgroup `Tor(G)`, and
Mal'cev polynomial coordinates satisfying the collector word-length bound (eq. (25)). -/
theorem lem_malcev_a {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (S : Finset G) (hS : IsSymmetricGenSet S) :
    (∀ H : Subgroup G, Subgroup.FG H) ∧ Nonempty (MalcevCoords c G S) :=
  NilpotentGowers.Proofs.lem_malcev_a hG S hS

/-- Lemma 13(b) (first sentence): For a finitely generated `c`-step nilpotent group `G` with
Mal'cev coordinates `MC`, every subgroup homomorphism `φ : H → ℤ` is a rational polynomial in
the Mal'cev coordinates on `H`. -/
theorem lem_malcev_b_hom {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (S : Finset G) (hS : IsSymmetricGenSet S) (MC : MalcevCoords c G S)
    (H : Subgroup G) (φ : IntHom H) :
    ∃ Q : MvPolynomial (Fin MC.D) ℚ, ∀ g : H,
      MvPolynomial.eval (fun i => (MC.coord (QuotientGroup.mk g.1) i : ℚ)) Q = (evalInt φ g : ℚ) :=
  NilpotentGowers.Proofs.lem_malcev_b_hom hG S hS MC H φ

/-- Lemma 13(b) (second sentence): For any `U, V` in any `c`-step nilpotent group `G` and any
`φ : H_{U,V} → ℤ`, the map `φ ∘ y_r : ℤ^r → ℤ` is an integer-valued rational polynomial. -/
theorem lem_malcev_b_engel {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (U V : G) (φ : IntHom (subgroupH_UV c U V)) :
    ∃ Q : MvPolynomial (Fin (engelLength c U V)) ℚ,
      ∀ h : Fin (engelLength c U V) → ℤ,
        MvPolynomial.eval (fun i => (h i : ℚ)) Q =
          (evalInt φ ⟨terminalEngelShift c U V h, Subgroup.subset_closure (Or.inr ⟨h, rfl⟩)⟩ : ℚ) :=
  NilpotentGowers.Proofs.lem_malcev_b_engel hG U V φ

/-- Lemma 13(c): Word-length small-value count (eq. (26)): if `P : ℤ^d → G` has polynomial
Mal'cev coordinates in `G / Tor(G)` and is nonconstant modulo `Tor(G)`, then with `θ₀ = 1/(2c)`
the fraction of `x ∈ (-N, N)^d` with `|P(x)|_G ≤ N^{θ₀}` is `≤ C N^{-1/2}` for all `N ≥ 2`. -/
theorem lem_malcev_c {c d : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (S : Finset G) (hS : IsSymmetricGenSet S) (MC : MalcevCoords c G S)
    (P : (Fin d → ℤ) → G)
    (hpoly : ∀ i : Fin MC.D, ∃ Q : MvPolynomial (Fin d) ℚ, ∀ x : Fin d → ℤ,
      MvPolynomial.eval (fun j => (x j : ℚ)) Q = (MC.coord (QuotientGroup.mk (P x)) i : ℚ))
    (hnonconst : ∃ x y : Fin d → ℤ,
      QuotientGroup.mk (s := MC.torSub) (P x) ≠ QuotientGroup.mk (s := MC.torSub) (P y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N →
      (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => (wordLength S (P x) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))))).card : ℝ) /
          ((2 * (N : ℝ) - 1) ^ d) ≤
        C * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
  NilpotentGowers.Proofs.lem_malcev_c hG S hS MC P hpoly hnonconst

/-! ## Theorem 2: Exact `c`-step Engel-commutator box reduction -/

/-- Definition 1 & Abstract subgroup properties: for `U ≠ 1` and `U ≠ V` in a `c`-step nilpotent
group `G`, `1 ≤ r(U, V) ≤ c`, `y_r` is not identically `1`, `H_{U,V} ≤ C_G(U)`, and whenever
`r(U, V) = c`, `H_{U,V} ≤ ⟨U, Z(G)⟩` and `H_{U,V}` is abelian. -/
theorem prop_engel_subgroup {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V) :
    (1 ≤ engelLength c U V ∧ engelLength c U V ≤ c) ∧
    (∃ h : Fin (engelLength c U V) → ℤ, terminalEngelShift c U V h ≠ 1) ∧
    subgroupH_UV c U V ≤ Subgroup.centralizer ({U} : Set G) ∧
    (engelLength c U V = c →
      subgroupH_UV c U V ≤ Subgroup.closure ({U} ∪ (Subgroup.center G : Set G)) ∧
      ∀ x ∈ subgroupH_UV c U V, ∀ y ∈ subgroupH_UV c U V, Commute x y) :=
  NilpotentGowers.Proofs.prop_engel_subgroup hG U V hU hUV

/-- Theorem 2(a): Exact `c`-step Engel-commutator Gowers `U^{s+1}([1,N])` box bound (eq. (4))
for a measure-preserving action of a `c`-step nilpotent group `G`, `U ≠ 1`, `U ≠ V`,
`1`-bounded measurable `f_1, f_2`, any `s ≥ 0`, and any `N ≥ 1`. -/
theorem thm_engel_a {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1)
    (s N : ℕ) (hN : 1 ≤ N) :
    ∫ x, (gowersNorm (s + 1) N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) ^
        (2 ^ (s + 1)) ∂μ ≤
      (2 : ℝ) ^ (s + 2) *
        (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
          avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
            ‖engelBoxIntegral S c U V s f₁ v h‖))) ^
          ((2 : ℝ) ^ (-(engelLength c U V : ℤ))) :=
  NilpotentGowers.Proofs.thm_engel_a hG S U V hU hUV f₁ f₂ hf₁m hf₂m hf₁ hf₂ s N hN

/-- Theorem 2(b): Uniformly weighted `L²` bound (eq. (6)) for `c`-step Engel-commutator peeling,
uniform over all `1`-bounded weights `w : ℤ → ℂ`, for `U ≠ 1`, `U ≠ V`, and `N ≥ 1`. -/
theorem thm_engel_b {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1)
    (w : ℤ → ℂ) (hw : ∀ n : ℤ, ‖w n‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ∫ x, ‖weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ^ 2 ∂μ ≤
      2 *
        (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
          avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
            ‖engelBoxIntegral S c U V 0 f₁ v₁ h‖ ^ 2))) ^
          ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ))) :=
  NilpotentGowers.Proofs.thm_engel_b hG S U V hU hUV f₁ f₂ hf₁m hf₂m hf₁ hf₂ w hw N hN

/-! ## Theorem 3: Two-phase `k`-fold central-box reduction for `2`-step nilpotent groups -/

/-- Theorem 3: For a `2`-step nilpotent group `G`, `k ≥ 2`, pairwise distinct `T_1, ..., T_k ∈ G`,
and target slot `l` with `T_l ≠ 1`, there exist `(k, T, l)`-dependent integers `M₁, t₀, L, R`
(`R ≥ 1`) and explicit box-direction maps `d_t` (into `C_G(T_l)`) and `z_j` (into `Z(G)`)
satisfying structure/non-degeneracy (i) and the `s`-independent Gowers `U^{s+1}` and uniformly
weighted `L²` bounds (ii) (eqs. (9)–(10)) for every measure-preserving left `G`-system. -/
theorem thm_2step {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1) :
    ∃ (M₁ t₀ L R p : ℕ) (ht₀ : t₀ ≤ M₁ + 1) (hp : p = M₁ + 1 + L)
      (d : Fin t₀ → (Fin p → ℤ) → G)
      (z : Fin L → (Fin p → ℤ) → G)
      (b : Fin L → Multiplicative (Fin (M₁ + 1) → ℤ) →* G),
      1 ≤ R ∧
      (let hasC := ∃ m : Fin k, m ≠ l ∧ Commute (T l) (T m)
       let hasN := ∃ m : Fin k, m ≠ l ∧ ¬ Commute (T l) (T m)
       ((¬ hasC → t₀ = 0 ∧ 1 ≤ L ∧
          ∀ (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ)
            (ω : Fin (s + 1) → Bool) (τ : Fin t₀ → Bool) (ε : Fin L → Bool),
            twoStepVertexShift (T l) d z v h ω τ ε ∈
              Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))) ∧
        (hasC ∧ hasN → 1 ≤ t₀ ∧ t₀ ≤ M₁ ∧ 1 ≤ L) ∧
        (¬ hasN → t₀ = M₁ + 1 ∧ L = 0))) ∧
      -- (i) Structure and non-degeneracy of d_t
      (∀ t : Fin t₀,
        let tIdx : Fin p := ⟨t.1, hp ▸ Nat.lt_of_lt_of_le t.2 (Nat.le_trans ht₀ (Nat.le_add_right _ _))⟩
        (∀ h, d t h ∈ Subgroup.centralizer ({T l} : Set G)) ∧
        (∀ h₁ h₂ : Fin p → ℤ, (∀ i : Fin p, i.1 ≤ t.1 → h₁ i = h₂ i) → d t h₁ = d t h₂) ∧
        ∃ (m_t : Fin k),
          m_t ≠ l ∧ Commute (T l) (T m_t) ∧
          (∀ h, h tIdx = 0 → d t h = 1) ∧
          (∀ a : ℤ, d t (Pi.single tIdx a) = (T l * (T m_t)⁻¹) ^ a) ∧
          (∀ h, d t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹ ∈ Subgroup.center G) ∧
          IsCentralPolyDegLe2 T (fun h => d t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹)) ∧
      -- (i) Structure and non-degeneracy of z_j = b_j(h, h')^{u_j}
      (∀ j : Fin L,
        let uIdx : Fin p := ⟨M₁ + 1 + j.1, hp ▸ Nat.add_lt_add_left j.2 (M₁ + 1)⟩
        let proj : (Fin p → ℤ) → Fin (M₁ + 1) → ℤ := fun h i => h ⟨i.1, hp ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
        (∀ u, b j u ∈ Subgroup.center G) ∧
        (∀ h, z j h = (b j (Multiplicative.ofAdd (proj h))) ^ (h uIdx)) ∧
        (∀ h, z j h ∈ Subgroup.center G) ∧
        ((∃ m_star : Fin k, m_star ≠ l ∧ ¬ Commute (T l) (T m_star) ∧
            ∀ a : ℤ,
              b j (Multiplicative.ofAdd (Pi.single ⟨M₁, Nat.lt_succ_self M₁⟩ a)) =
                ⁅T l, T m_star⁆ ^ (-a)) ∨
         (∃ (r : Fin (M₁ + 1)) (m_r : Fin k) (sgn : ℤ),
            t₀ ≤ r.1 ∧ r.1 < M₁ ∧ (sgn = 1 ∨ sgn = -1) ∧
            m_r ≠ l ∧ ¬ Commute (T l) (T m_r) ∧
            ∀ a : ℤ,
              b j (Multiplicative.ofAdd (Pi.single r a)) = ⁅T l, T m_r⁆ ^ (sgn * a)))) ∧
      -- (ii) Finite-scale Gowers U^{s+1} and weighted L² bounds for all systems
      (∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) (S : MPSystem G X μ)
         (f : Fin k → X → ℂ),
         (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) →
         (∀ (s N : ℕ), 1 ≤ N →
           ∫ x, (gowersNorm (s + 1) N (orbitProd S T f x)) ^ (2 ^ (s + 1)) ∂μ ≤
             (2 : ℝ) ^ (s + 2) *
               (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                 avgSymBox N (fun h : Fin p → ℤ =>
                   ‖twoStepBoxIntegral S (T l) d z (f l) v h‖))) ^
                 ((2 : ℝ) ^ (-(R : ℤ)))) ∧
         (∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) → ∀ (N : ℕ), 1 ≤ N →
           ∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ ≤
             2 *
               (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
                 avgSymBox N (fun h : Fin p → ℤ =>
                   ‖twoStepBoxIntegral S (T l) d z (f l) v₁ h‖ ^ 2))) ^
                 ((2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ))))) :=
  NilpotentGowers.Proofs.TwoStepPET.thm_2step hG hk T hT l hTl

/-! ## Theorem 5: Subgroup half-space peeling -/

/-- Theorem 5(a) (Case I, `c`-step pairs): Quantitative Gowers `U^{s+1}` and uniformly weighted `L²`
decay (eqs. (12)–(13)) for `H_{U,V}`-covariant `φ`-martingale differences with `1`-transverse `φ`. -/
theorem thm_halfspace_a_caseI {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (φ : IntHom (subgroupH_UV c U V)) (hφ : IsTransverseCaseI c U V φ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
        (S : MPSystem G X μ)
        (fil : CovariantFiltration S (subgroupH_UV c U V) φ)
        (m₀ : ℤ) (d f₂ : X → ℂ),
        Measurable[fil.F m₀] d → Measurable f₂ →
        (∀ x, ‖d x‖ ≤ 1) → (∀ x, ‖f₂ x‖ ≤ 1) →
        (μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) →
        (∀ (s N : ℕ), 2 ≤ N →
          ∫ x, (gowersNorm (s + 1) N (fun n => d (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) ^
              (2 ^ (s + 1)) ∂μ ≤
            (2 : ℝ) ^ (s + 2) *
              ((C₀ + (s : ℝ) + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-(engelLength c U V : ℤ)))) ∧
        (∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) → ∀ (N : ℕ), 2 ≤ N →
          ∫ x, ‖weightedErgAvg N w (fun n => d (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ^ 2 ∂μ ≤
            2 * ((C₀ + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ)))) :=
  NilpotentGowers.Proofs.HalfSpace.thm_halfspace_a_caseI_of
    thm_engel_a thm_engel_b lem_smallval_a lem_malcev_b_engel hG U V hU hUV φ hφ

/-- Theorem 5(a) (Case II, `2`-step `k`-tuples): Quantitative Gowers `U^{s+1}` and uniformly
weighted `L²` decay (eqs. (12)–(13)) for `H`-covariant `φ`-martingale differences. -/
theorem thm_halfspace_a_caseII {G : Type*} [Group G]
    (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1)
    (H : Subgroup G) (hH : H = Subgroup.centralizer ({T l} : Set G) ∨
      ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧
        H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))))
    (φ : IntHom H) (hφ : IsTransverseCaseII T l H φ) :
    ∃ (r₀ : ℕ) (C₀ : ℝ), 1 ≤ r₀ ∧ 0 < C₀ ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
        (S : MPSystem G X μ)
        (fil : CovariantFiltration S H φ)
        (m₀ : ℤ) (d : X → ℂ) (f : Fin k → X → ℂ),
        Measurable[fil.F m₀] d → (∀ m, Measurable (f m)) →
        (∀ x, ‖d x‖ ≤ 1) → (∀ m x, ‖f m x‖ ≤ 1) →
        (μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) →
        let fd : Fin k → X → ℂ := Function.update f l d
        (∀ (s N : ℕ), 2 ≤ N →
          ∫ x, (gowersNorm (s + 1) N (orbitProd S T fd x)) ^ (2 ^ (s + 1)) ∂μ ≤
            (2 : ℝ) ^ (s + 2) *
              ((C₀ + (s : ℝ) + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-(r₀ : ℤ)))) ∧
        (∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) → ∀ (N : ℕ), 2 ≤ N →
          ∫ x, ‖weightedErgAvg N w (orbitProd S T fd x)‖ ^ 2 ∂μ ≤
            2 * ((C₀ + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-((r₀ + 1 : ℕ) : ℤ)))) :=
  NilpotentGowers.Proofs.HalfSpace.thm_halfspace_a_caseII_of
    thm_2step lem_smallval_a hG hk T hT l hTl H hH φ hφ

/-- Theorem 5(b) (Case I): Pointwise Gowers uniformity for all `q ≥ 1`, simultaneous nilsequence
vanishing (given `[HK]`), and fixed-weight a.e. vanishing for `f₁ ∈ L^∞(ℱ_∞)` with `𝔼[f₁|ℱ_{-∞}]=0`. -/
theorem thm_halfspace_b_caseI {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (φ : IntHom (subgroupH_UV c U V)) (hφ : IsTransverseCaseI c U V φ)
    (fil : CovariantFiltration S (subgroupH_UV c U V) φ)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable[fil.F_infty] f₁) (hf₂m : Measurable f₂)
    (hf₁b : ∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) (hf₂b : ∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C)
    (hf₁0 : μ[f₁ | fil.F_neg_infty] =ᵐ[μ] 0) :
    (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
        atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion →
      ∀ᵐ x ∂μ, ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
        Tendsto (fun N => weightedErgAvg N ψ
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) :=
  NilpotentGowers.Proofs.HalfSpace.thm_halfspace_b_caseI_of
    thm_engel_a thm_engel_b lem_gowers_b lem_gowers_c lem_gowers_d lem_smallval_a
    lem_malcev_b_engel hG S U V hU hUV φ hφ fil f₁ f₂ hf₁m hf₂m hf₁b hf₂b hf₁0

/-- Theorem 5(b) (Case II): Pointwise Gowers uniformity, simultaneous nilsequence vanishing
(given `[HK]`), and fixed-weight a.e. vanishing for `2`-step `k`-tuples. -/
theorem thm_halfspace_b_caseII {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G) (S : MPSystem G X μ)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1)
    (H : Subgroup G) (hH : H = Subgroup.centralizer ({T l} : Set G) ∨
      ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧
        H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))))
    (φ : IntHom H) (hφ : IsTransverseCaseII T l H φ)
    (fil : CovariantFiltration S H φ)
    (f : Fin k → X → ℂ) (hflm : Measurable[fil.F_infty] (f l)) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl0 : μ[f l | fil.F_neg_infty] =ᵐ[μ] 0) :
    (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion →
      ∀ᵐ x ∂μ, ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
    (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0)) :=
  NilpotentGowers.Proofs.HalfSpace.thm_halfspace_b_caseII_of
    thm_2step lem_gowers_b lem_gowers_c lem_gowers_d lem_smallval_a
    hG S hk T hT l hTl H hH φ hφ fil f hflm hfm hfb hfl0

/-! ## Lemma 14 & Corollary 6: Half-space tail containment and abelian-subgroup Pinsker reduction -/

/-- Lemma 14: For a finitely generated abelian group `H ≃* ℤ^d × F` (`d ≥ 1`, `F` finite abelian)
acting measure-preservingly and any nonzero `φ : H → ℤ`, every finite measurable partition `p`
satisfies `𝒯_φ(p) ⊆ Π_H(X)` modulo `μ`-null sets. -/
theorem lem_crs {G X ι F : Type*} [Group G] [MeasurableSpace X]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) {d : ℕ} (hd : 1 ≤ d)
    (e : H ≃* Multiplicative (Fin d → ℤ) × F)
    (φ : IntHom H) (hφ : ∃ g : H, evalInt φ g ≠ 0)
    (p : X → ι) (hp : Measurable p) :
    SigmaAlgebraLeAE μ (partitionHalfSpaceTail S H φ p) (abelianPinsker S H e) :=
  NilpotentGowers.Proofs.Pinsker.lem_crs S H hd e φ hφ p hp

/-- Corollary 6(a) (Case I): When `H_{U,V}` is finitely generated abelian (`≃* ℤ^d × F`) and
`U` and some `y_r(h₀)` have infinite order, a `1`-transverse `φ : H_{U,V} → ℤ` exists and
`𝔼[f₁ | Π_H(X)] = 0` yields all conclusions of Theorem 5(b). -/
theorem cor_pinsker_a_caseI {c : ℕ} {G X F : Type*} [Group G] [MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    {d : ℕ} (e : subgroupH_UV c U V ≃* Multiplicative (Fin d → ℤ) × F)
    (hUinf : ¬ IsOfFinOrder U)
    (hyinf : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀)) :
    (∃ φ : IntHom (subgroupH_UV c U V), IsTransverseCaseI c U V φ) ∧
    (∀ (f₁ f₂ : X → ℂ), Measurable f₁ → Measurable f₂ →
      (∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) →
      (μ[f₁ | abelianPinsker S (subgroupH_UV c U V) e] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
          atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ
            (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0))) :=
  NilpotentGowers.Proofs.Pinsker.cor_pinsker_a_caseI_of
    thm_halfspace_b_caseI lem_gowers_b hG S U V hU hUV e hUinf hyinf

/-- Corollary 6(a) (Case II): Existence of an `l`-transverse `φ : H → ℤ` and reduction to
`Π_H(X)` for a `2`-step `k`-tuple when `H ≃* ℤ^d × F` and all directions have infinite order. -/
theorem cor_pinsker_a_caseII {G X F : Type*} [Group G] [MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G) (S : MPSystem G X μ)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1)
    (H : Subgroup G) (hH : H = Subgroup.centralizer ({T l} : Set G) ∨
      ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧
        H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))))
    {d : ℕ} (e : H ≃* Multiplicative (Fin d → ℤ) × F)
    (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    (∃ φ : IntHom H, IsTransverseCaseII T l H φ) ∧
    (∀ (f : Fin k → X → ℂ), (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
      (μ[f l | abelianPinsker S H e] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0))) :=
  NilpotentGowers.Proofs.Pinsker.cor_pinsker_a_caseII_of
    thm_halfspace_b_caseII lem_gowers_b hG S hk T hT l hTl H hH e hTlinf hCinf hNinf

/-- Corollary 6(b): Simultaneous-nilsequence convergence (eq. (14)) for torsion-free `c`-step
nilpotent actions whose relevant finitely generated abelian subgroups `H_l` have trivial
Pinsker factor `Π_{H_l}(X) = {∅, X}` (covering both Case I pairs and Case II `2`-step `k`-tuples
with at most one central element). -/
theorem cor_pinsker_b (hHK : HostKraNilsequenceCriterion) (hLeib : LeibmanNilsequenceLimit)
    {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    (S : MPSystem G X μ) {k : ℕ} (hk : 1 ≤ k)
    (T : Fin k → G) (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (hcases :
      (k = 2 ∧ ∀ (i j : Fin k), i ≠ j →
        ∃ (d : ℕ) (e : subgroupH_UV c (T i) (T j) ≃* Multiplicative (Fin d → ℤ) × PUnit),
          IsTrivialSigmaAlgebraAE μ (abelianPinsker S (subgroupH_UV c (T i) (T j)) e)) ∨
      (c ≤ 2 ∧
        (∀ m : Fin k, T m ∉ Subgroup.center G →
          ∃ (H : Subgroup G) (d : ℕ) (e : H ≃* Multiplicative (Fin d → ℤ) × PUnit),
            (H = Subgroup.centralizer ({T m} : Set G) ∨
              ((∀ j : Fin k, j ≠ m → ¬ Commute (T m) (T j)) ∧
                H = Subgroup.closure ({T m} ∪ (Subgroup.center G : Set G)))) ∧
            IsTrivialSigmaAlgebraAE μ (abelianPinsker S H e)) ∧
        (∀ m₁ m₂ : Fin k, T m₁ ∈ Subgroup.center G → T m₂ ∈ Subgroup.center G → m₁ = m₂) ∧
        (∀ m : Fin k, T m ∈ Subgroup.center G →
          ∃ (e : Subgroup.zpowers (T m) ≃* Multiplicative (Fin 1 → ℤ) × PUnit),
            IsTrivialSigmaAlgebraAE μ (abelianPinsker S (Subgroup.zpowers (T m)) e))))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ) * L)) :=
  NilpotentGowers.Proofs.Pinsker.cor_pinsker_b_of
    thm_halfspace_b_caseI thm_halfspace_b_caseII lem_gowers_b
    hHK hLeib hG htf S hk T hTinj hTne hcases f hfm hfb

/-- Corollary 6(b) (Bernoulli shift specialization): Unconditional simultaneous-nilsequence
convergence (eq. (14)) for every Bernoulli shift `(Ω^G, ν₀^{⊗G})` of a countable torsion-free
`c`-step nilpotent group `G` (covering Case I pairs with `H_{T_1,T_2}, H_{T_2,T_1}` abelian,
and Case II `c ≤ 2, k ≥ 1` restricting to `G₀ = ⟨T_1, ..., T_k⟩` with `H_l^{(0)}` abelian for
non-central slots and at most one central element in `Z(G)`). -/
theorem cor_pinsker_b_bernoulli (hHK : HostKraNilsequenceCriterion)
    (hLeib : LeibmanNilsequenceLimit)
    {c : ℕ} {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀]
    (hG : IsNilpotentOfStep c G) (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    {k : ℕ} (hk : 1 ≤ k)
    (T : Fin k → G) (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (hcases :
      (k = 2 ∧ ∀ (i j : Fin k), i ≠ j →
        ∀ x ∈ subgroupH_UV c (T i) (T j), ∀ y ∈ subgroupH_UV c (T i) (T j), Commute x y) ∨
      (c ≤ 2 ∧
        (let G₀ : Subgroup G := Subgroup.closure (Set.range T)
         let ZG₀ : Subgroup G := G₀ ⊓ Subgroup.centralizer (G₀ : Set G)
         (∀ m : Fin k, T m ∉ Subgroup.center G →
           ∃ H₀ : Subgroup G,
             (H₀ = G₀ ⊓ Subgroup.centralizer ({T m} : Set G) ∨
               ((∀ j : Fin k, j ≠ m → ¬ Commute (T m) (T j)) ∧
                 H₀ = Subgroup.closure ({T m} ∪ (ZG₀ : Set G)))) ∧
             (∀ x ∈ H₀, ∀ y ∈ H₀, Commute x y)) ∧
         (∀ m₁ m₂ : Fin k, T m₁ ∈ Subgroup.center G → T m₂ ∈ Subgroup.center G → m₁ = m₂))))
    (f : Fin k → (G → Ω) → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    let μ := Measure.infinitePi (fun _ : G => ν₀)
    let S := bernoulliMPSystem G Ω ν₀
    ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ) * L)) :=
  NilpotentGowers.Proofs.BernoulliPinsker.cor_pinsker_b_bernoulli
    hHK hLeib ν₀ hG htf hk T hTinj hTne hcases f hfm hfb

/-! ## Theorem 7: Zero-`H_3(ℤ)`-entropy solenoid action -/

/-- Theorem 7(a): The explicit automorphism action `solenoidAct` of `H_3(ℤ)` on `Σ_6^ℤ`
equipped with `solenoidProductMeasure` is a faithful measure-preserving left action by
continuous group automorphisms with zero `H_3(ℤ)`-entropy along `Heisenberg3.folnerBox`. -/
theorem thm_solenoid_a :
    ∃ S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure,
      (∀ g x, S.act g x = solenoidAct g x) ∧
      (∀ g : Heisenberg3, Continuous (solenoidAct g) ∧
        ∀ x y : ℤ → Solenoid6, solenoidAct g (x + y) = solenoidAct g x + solenoidAct g y) ∧
      (∀ g : Heisenberg3, (∀ x, S.act g x = x) → g = 1) ∧
      systemFolnerEntropy S Heisenberg3.folnerBox = 0 :=
  NilpotentGowers.Proofs.Solenoid.thm_solenoid_a_normalized

/-- Theorem 7(b): Explicit trivial-tail `C_{H_3(ℤ)}(T)`-covariant `φ`-filtrations for every
`T = U^a V^b Z^c` with `a ≠ 0` (any `φ(T₀) = λ ∈ ℤ`, `φ(Z) = -1`) and trivial-tail
`⟨T⟩`-covariant filtrations for every `T ∈ ⟨V, Z⟩ \ {1}`. -/
theorem thm_solenoid_b
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x) :
    (∀ (T : Heisenberg3), T.a ≠ 0 →
      let g₀ : ℤ := (Int.gcd T.a T.b : ℤ)
      let T₀ : Heisenberg3 := ⟨T.a / g₀, T.b / g₀, 0⟩
      Subgroup.centralizer ({T} : Set Heisenberg3) = Subgroup.closure {T₀, Heisenberg3.Z} ∧
      ∀ lam : ℤ, ∃ (φ : IntHom (Subgroup.centralizer ({T} : Set Heisenberg3)))
        (fil : CovariantFiltration S (Subgroup.centralizer ({T} : Set Heisenberg3)) φ),
        (∃ hT₀ : T₀ ∈ Subgroup.centralizer ({T} : Set Heisenberg3), evalInt φ ⟨T₀, hT₀⟩ = lam) ∧
        (∃ hZ : Heisenberg3.Z ∈ Subgroup.centralizer ({T} : Set Heisenberg3), evalInt φ ⟨Heisenberg3.Z, hZ⟩ = -1) ∧
        SigmaAlgebraEqAE solenoidProductMeasure fil.F_infty inferInstance ∧
        IsTrivialSigmaAlgebraAE solenoidProductMeasure fil.F_neg_infty) ∧
    (∀ (T : Heisenberg3), T ∈ Heisenberg3.subVZ → T ≠ 1 →
      ∃ (φ : IntHom (Subgroup.zpowers T))
        (fil : CovariantFiltration S (Subgroup.zpowers T) φ),
        evalInt φ ⟨T, Subgroup.mem_zpowers T⟩ ≠ 0 ∧
        SigmaAlgebraEqAE solenoidProductMeasure fil.F_infty inferInstance ∧
        IsTrivialSigmaAlgebraAE solenoidProductMeasure fil.F_neg_infty) :=
  NilpotentGowers.Proofs.Solenoid.thm_solenoid_b S hS

/-- Theorem 7(c): Unconditional simultaneous-nilsequence convergence (eq. (14)) on the zero-entropy
solenoid action for all pairwise distinct `T_1, ..., T_k ∈ H_3(ℤ) \ {1}` with at most one in `⟨V, Z⟩`. -/
theorem thm_solenoid_c (hHK : HostKraNilsequenceCriterion) (hLeib : LeibmanNilsequenceLimit)
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    {k : ℕ} (hk : 1 ≤ k) (T : Fin k → Heisenberg3)
    (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (hVZ : ∀ m₁ m₂ : Fin k, T m₁ ∈ Heisenberg3.subVZ → T m₂ ∈ Heisenberg3.subVZ → m₁ = m₂)
    (f : Fin k → (ℤ → Solenoid6) → ℂ)
    (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    ∀ᵐ x ∂solenoidProductMeasure, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂solenoidProductMeasure) * L)) :=
  NilpotentGowers.Proofs.Solenoid.thm_solenoid_c_of
    thm_halfspace_b_caseI.{0, 0} thm_halfspace_b_caseII.{0, 0}
    hHK hLeib S hS hk T hTinj hTne hVZ f hfm hfb

/-! ## Lemma 15 & Theorem 8: Gaussian edge-cover boosting and zero-entropy singular separation -/

/-- Lemma 15: Exact Gaussian edge-cover bound (eq. (37)): for a stationary real Gaussian action
of `G`, finite `F ⊂ G`, `t : F → ℝ`, index set `V` of even cardinality `2m` (`m ≥ 1`), sign map
`σ : V → Bool`, shifts `g : V → G`, and maximum off-diagonal covariance `δ`, the `2m`-fold
correlation of `ẽ_t` is bounded by `(2 e^{2δ})^{|V|^2} δ^{|V|/2}`. -/
theorem lem_edgecover {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ)
    (F : Finset G) (t : F → ℝ)
    {m : ℕ} (hm : 1 ≤ m) (σ : Fin (2 * m) → Bool) (g : Fin (2 * m) → G)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ v v' : Fin (2 * m), v ≠ v' →
      |∫ y, (∑ u : F, t u * y ((g v)⁻¹ * u.1)) * (∑ u : F, t u * y ((g v')⁻¹ * u.1)) ∂μ| ≤ δ) :
    ‖∫ y, (∏ v : Fin (2 * m),
      conjPow (if σ v then 1 else 0)
        (centeredGaussianExp μ F t (GS.toMPSystem.act (g v) y))) ∂μ‖ ≤
      (2 * Real.exp (2 * δ)) ^ ((2 * m) ^ 2) * δ ^ m :=
  NilpotentGowers.Proofs.EdgeCover.lem_edgecover GS F t hm σ g δ hδ0 hδ

/-- Theorem 8(a) (Case I, `c`-step pairs): Product factor reduction on `Y = X₀ × X_φ` for
arbitrary logarithmic decay `α > 0` (eq. (16)), and fixed bounded weights when `α > 2^{r-1}`. -/
theorem thm_gaussian_a_caseI {c : ℕ} {G X₀ : Type*} [Group G] [MeasurableSpace X₀]
    {μ₀ : Measure X₀} {φ : G → ℝ} {μ_φ : Measure (G → ℝ)}
    (hG : IsNilpotentOfStep c G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (S₀ : MPSystem G X₀ μ₀) (GS : StationaryGaussianSystem G φ μ_φ)
    (C_φ α : ℝ) (hC : 0 < C_φ) (hα : 0 < α)
    (hdecay : ∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α))
    (U V : G) (hU : ¬ IsOfFinOrder U)
    (hy : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀))
    (f₁ f₂ : X₀ × (G → ℝ) → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁b : ∃ C : ℝ, ∀ y, ‖f₁ y‖ ≤ C) (hf₂b : ∃ C : ℝ, ∀ y, ‖f₂ y‖ ≤ C)
    (hf₁0 : (μ₀.prod μ_φ)[f₁ | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0) :
    let SY := prodMPSystem S₀ GS.toMPSystem
    (∀ᵐ y ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (fun n => f₁ (SY.act (U ^ n) y) * f₂ (SY.act (V ^ n) y)))
        atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion →
      ∀ᵐ y ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ
          (fun n => f₁ (SY.act (U ^ n) y) * f₂ (SY.act (V ^ n) y))) atTop (𝓝 0)) ∧
    ((2 : ℝ) ^ ((engelLength c U V : ℤ) - 1) < α →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ y ∂(μ₀.prod μ_φ), Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (SY.act (U ^ n) y) * f₂ (SY.act (V ^ n) y))) atTop (𝓝 0)) :=
  NilpotentGowers.Proofs.Gaussian.thm_gaussian_a_caseI_of
    thm_engel_a thm_engel_b lem_gowers_a lem_gowers_b lem_gowers_c lem_gowers_d
    lem_malcev_a lem_malcev_c
    hG Sgen hSgen S₀ GS C_φ α hC hα hdecay U V hU hy f₁ f₂ hf₁m hf₂m hf₁b hf₂b hf₁0

/-- Theorem 8(a) (Case II, `2`-step `k`-tuples): Product factor reduction on `Y = X₀ × X_φ` for
arbitrary logarithmic decay `α > 0`, and fixed bounded weights when `α > 2^{R-1}`. -/
theorem thm_gaussian_a_caseII {G : Type*} [Group G]
    (hG : IsNilpotentOfStep 2 G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      ∀ (X₀ : Type*) [MeasurableSpace X₀] (μ₀ : Measure X₀)
        (φ : G → ℝ) (μ_φ : Measure (G → ℝ))
        (S₀ : MPSystem G X₀ μ₀) (GS : StationaryGaussianSystem G φ μ_φ)
        (C_φ α : ℝ), 0 < C_φ → 0 < α →
        (∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α)) →
        ∀ (f : Fin k → X₀ × (G → ℝ) → ℂ),
          (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C) →
          ((μ₀.prod μ_φ)[f l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0) →
          let SY := prodMPSystem S₀ GS.toMPSystem
          (∀ᵐ y ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N => gowersNorm q N (orbitProd SY T f y)) atTop (𝓝 0)) ∧
          (HostKraNilsequenceCriterion →
            ∀ᵐ y ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
              Tendsto (fun N => weightedErgAvg N ψ (orbitProd SY T f y)) atTop (𝓝 0)) ∧
          ((2 : ℝ) ^ ((r₀ : ℤ) - 1) < α →
            ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
              ∀ᵐ y ∂(μ₀.prod μ_φ), Tendsto (fun N => weightedErgAvg N w (orbitProd SY T f y))
                atTop (𝓝 0)) :=
  NilpotentGowers.Proofs.Gaussian.thm_gaussian_a_caseII_of
    thm_2step lem_gowers_a lem_gowers_b lem_gowers_c lem_gowers_d
    lem_malcev_a lem_malcev_c
    hG Sgen hSgen hk T hT l hTlinf hCinf hNinf

/-- Theorem 8(b): Unconditional simultaneous-nilsequence convergence (eq. (14)) on `X_φ` for
torsion-free finitely generated `c`-step nilpotent `G` (`k = 2` arbitrary `c`, or `c ≤ 2`
arbitrary `k ≥ 2`) with any logarithmic decay `α > 0`. -/
theorem thm_gaussian_b (hHK : HostKraNilsequenceCriterion) (hLeib : LeibmanNilsequenceLimit)
    {c : ℕ} {G : Type*} [Group G] {φ : G → ℝ} {μ_φ : Measure (G → ℝ)}
    (hG : IsNilpotentOfStep c G) (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (GS : StationaryGaussianSystem G φ μ_φ)
    (C_φ α : ℝ) (hC : 0 < C_φ) (hα : 0 < α)
    (hdecay : ∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α))
    {k : ℕ} (hk : k = 2 ∨ (c ≤ 2 ∧ 2 ≤ k))
    (T : Fin k → G) (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (f : Fin k → (G → ℝ) → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    ∀ᵐ x ∂μ_φ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ_φ) * L)) :=
  NilpotentGowers.Proofs.Gaussian.thm_gaussian_b_of
    thm_engel_a thm_engel_b thm_2step lem_gowers_a lem_gowers_b lem_gowers_c lem_gowers_d
    lem_malcev_a lem_malcev_c
    hHK hLeib hG htf Sgen hSgen GS C_φ α hC hα hdecay hk T hTinj hTne f hfm hfb

/-- Theorem 8(c): Zero-entropy singular Heisenberg Gaussian separation: for every `0 < α < 1/2`,
there exists a symmetric purely singular Borel probability measure `ν ⟂ₘ haarAddCircle` with
`|ν̂(n)| = O((log(2+|n|))^{-α})` such that `φ = heisRieszCov ν` is symmetric positive-definite
on `H_3(ℤ)` satisfying logarithmic word-metric decay, and any stationary Gaussian `H_3(ℤ)`-action
with covariance `φ` has (i) zero entropies on `H_3(ℤ)`, `⟨U, Z⟩`, `⟨V, Z⟩`, (ii) full coordinate
and finite coordinate-grid half-space tails on `⟨U, Z⟩` and `⟨V, Z⟩`, and (iii) simultaneous
nilsequence convergence (eq. (14)) for all pairwise distinct `k`-tuples (`k ≥ 2`) in `H_3(ℤ) \ {1}`. -/
theorem thm_gaussian_c
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < (1 : ℝ) / 2) :
    ∃ (ν : Measure (AddCircle (1 : ℝ))) (C_ν C_φ : ℝ),
      IsProbabilityMeasure ν ∧
      ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))) ∧
      0 < C_ν ∧ 0 < C_φ ∧
      (∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n ∧
        (torusFourierCoeff ν n).im = 0 ∧
        ‖torusFourierCoeff ν n‖ ≤ C_ν * (Real.log (2 + (|n| : ℝ))) ^ (-α)) ∧
      IsSymmPosDef (heisRieszCov ν) ∧
      (∀ g : Heisenberg3,
        |heisRieszCov ν g| ≤
          C_φ * (Real.log (2 + (wordLength Heisenberg3.stdGenSet g : ℝ))) ^ (-α)) ∧
      (∃ (μ_φ : Measure (Heisenberg3 → ℝ)),
        Nonempty (StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)) ∧
      (∀ (μ_φ : Measure (Heisenberg3 → ℝ))
        (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ),
        -- (i) Zero entropies on H_3(ℤ), ⟨U, Z⟩, and ⟨V, Z⟩
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBox = 0 ∧
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBoxUZ = 0 ∧
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBoxVZ = 0 ∧
        -- (ii-a) Full half-space tails for all finite coordinate-grid interval partitions
        (∀ (H : Subgroup Heisenberg3), (H = Heisenberg3.subUZ ∨ H = Heisenberg3.subVZ) →
          ∀ (φH : IntHom H),
            (∃ hZ : Heisenberg3.Z ∈ H, evalInt φH ⟨Heisenberg3.Z, hZ⟩ ≠ 0) →
            ∀ (F : Finset Heisenberg3) (n : F → ℕ) (q : (u : F) → ℝ → Fin (n u)),
              (∀ u : F, Measurable (q u) ∧ ∀ i : Fin (n u), ((q u) ⁻¹' {i}).OrdConnected) →
              let gridPart : (Heisenberg3 → ℝ) → ((u : F) → Fin (n u)) :=
                fun y u => q u (y u.1)
              SigmaAlgebraEqAE μ_φ
                (partitionHalfSpaceTail GS.toMPSystem H φH gridPart)
                (⨆ g : H, MeasurableSpace.comap
                  (fun y : Heisenberg3 → ℝ => gridPart (GS.toMPSystem.act g.1 y)) ⊤)) ∧
        -- (ii-b) Single-coordinate measurability wrt coordinate half-space tail
        (∀ (H : Subgroup Heisenberg3), (H = Heisenberg3.subUZ ∨ H = Heisenberg3.subVZ) →
          ∀ (φH : IntHom H),
            (∃ hZ : Heisenberg3.Z ∈ H, evalInt φH ⟨Heisenberg3.Z, hZ⟩ ≠ 0) →
            ∀ (u₀ : Heisenberg3),
              SigmaAlgebraLeAE μ_φ
                (MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y u₀) inferInstance)
                (⨅ m : ℤ, ⨆ (g : H) (_ : evalInt φH g ≤ m),
                  MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y (g.1⁻¹ * u₀))
                    inferInstance)) ∧
        -- (iii) Simultaneous nilsequence convergence for all pairwise distinct k ≥ 2 tuples
        (HostKraNilsequenceCriterion → LeibmanNilsequenceLimit →
          ∀ {k : ℕ}, 2 ≤ k → ∀ (T : Fin k → Heisenberg3),
            Function.Injective T → (∀ m, T m ≠ 1) →
            ∀ (f : Fin k → (Heisenberg3 → ℝ) → ℂ),
              (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
              ∀ᵐ x ∂μ_φ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
                ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
                  Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T f x)) atTop
                    (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ_φ) * L)))) :=
  NilpotentGowers.Proofs.GaussianSep.thm_gaussian_c_of
    (fun hHK hLeib {_ _ _ _ _} hG htf Sgen hSgen GS C_φ α hC hα hdecay {_} hk T hTinj hTne f hfm hfb =>
      thm_gaussian_b hHK hLeib hG htf Sgen hSgen GS C_φ α hC hα hdecay hk T hTinj hTne f hfm hfb)
    α hα0 hα1

/-! ## Theorem 9: Quantitative multiple mixing and sharpness of commutator transversality -/

/-- Theorem 9(a) (Case I, `c`-step pairs): Quantitative multiple mixing at order `2^{s+2}` with
`β > 2^r` implies fixed-weight a.e. vanishing (`s = 0`), a.e. Gowers `U^{s+1}` vanishing (`s ≥ 1`),
and simultaneous `U^q` and polynomial-phase vanishing when satisfied for infinitely many `s ≥ 1`. -/
theorem thm_mixing_a_caseI {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    (S : MPSystem G X μ)
    (U V : G) (hU : ¬ IsOfFinOrder U)
    (hy : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀))
    (D : Set (X → ℂ))
    (hD_meas : ∀ f ∈ D, Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ ∫ x, f x ∂μ = 0)
    (hD_dense : ∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (cs : Fin n → ℂ) (gs : Fin n → X → ℂ),
        (∀ i, gs i ∈ D) ∧ ∫ x, ‖f x - ∑ i : Fin n, cs i * gs i x‖ ^ 2 ∂μ < ε)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁b : ∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) (hf₂b : ∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C)
    (hf₁0 : ∫ x, f₁ x ∂μ = 0) :
    let qMixAt (s : ℕ) : Prop :=
      ∃ β : ℝ, (2 : ℝ) ^ (engelLength c U V) < β ∧
        ∀ f ∈ D, ∃ C_f : ℝ, 0 < C_f ∧
          ∀ (F : Finset G), F.card = 2 ^ (s + 2) →
            ∀ (Δ : ℕ), 1 ≤ Δ →
              (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
              ∀ (σ : G → Bool),
                ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (f (S.act g w))) ∂μ‖ ≤
                  C_f * (Real.log (2 + (Δ : ℝ))) ^ (-β)
    (qMixAt 0 →
      ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    (∀ s : ℕ, 1 ≤ s → qMixAt s →
      ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    ((∃ᶠ s : ℕ in atTop, qMixAt s) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂μ, ∀ (P : Polynomial ℝ),
        Tendsto (fun N => weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ)))
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0))) :=
  NilpotentGowers.Proofs.MixingSharpness.thm_mixing_a_caseI_of
    thm_engel_a thm_engel_b lem_gowers_a lem_gowers_b lem_gowers_c
    lem_malcev_a lem_malcev_c
    (fun hT f C hf hfb => by
      rcases NilpotentGowers.Proofs.BirkhoffMartingale.birkhoff_ae_bounded hT hf
        (fun x => (hfb x).1) (fun x => (hfb x).2) with ⟨fs, hfsm, _, hint, hae⟩
      exact ⟨fs, hfsm, hint, hae⟩)
    hG Sgen hSgen S U V hU hy D hD_meas hD_dense f₁ f₂ hf₁m hf₂m hf₁b hf₂b hf₁0

/-- Theorem 9(a) (Case II, `2`-step `k`-tuples): Quantitative multiple mixing at order
`2^{s+1+t₀+L}` with `β > 2^{r₀}` implies fixed-weight a.e. vanishing (`s = 0`),
Gowers `U^{s+1}` a.e. vanishing (`s ≥ 1`), and simultaneous `U^q` and polynomial-phase
a.e. vanishing when satisfied for infinitely many `s ≥ 1`. -/
theorem thm_mixing_a_caseII {G : Type*} [Group G]
    (hG : IsNilpotentOfStep 2 G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    ∃ (r₀ t₀ L : ℕ), 1 ≤ r₀ ∧ 1 ≤ t₀ + L ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
        (S : MPSystem G X μ)
        (D : Set (X → ℂ)),
        (∀ f ∈ D, Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ ∫ x, f x ∂μ = 0) →
        (∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
          ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (cs : Fin n → ℂ) (gs : Fin n → X → ℂ),
            (∀ i, gs i ∈ D) ∧ ∫ x, ‖f x - ∑ i : Fin n, cs i * gs i x‖ ^ 2 ∂μ < ε) →
        ∀ (f : Fin k → X → ℂ),
          (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
          ∫ x, f l x ∂μ = 0 →
          let qMixAt (s : ℕ) : Prop :=
            ∃ β : ℝ, (2 : ℝ) ^ r₀ < β ∧
              ∀ g₀ ∈ D, ∃ C_g : ℝ, 0 < C_g ∧
                ∀ (F : Finset G), F.card = 2 ^ (s + 1 + t₀ + L) →
                  ∀ (Δ : ℕ), 1 ≤ Δ →
                    (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
                    ∀ (σ : G → Bool),
                      ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (g₀ (S.act g w))) ∂μ‖ ≤
                        C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)
          (qMixAt 0 →
            ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
              ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x))
                atTop (𝓝 0)) ∧
          (∀ s : ℕ, 1 ≤ s → qMixAt s →
            ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N (orbitProd S T f x))
              atTop (𝓝 0)) ∧
          ((∃ᶠ s : ℕ in atTop, qMixAt s) →
            (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
              Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
            (∀ᵐ x ∂μ, ∀ (P : Polynomial ℝ),
              Tendsto (fun N => weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ)))
                (orbitProd S T f x)) atTop (𝓝 0))) :=
  NilpotentGowers.Proofs.MixingCaseII.thm_mixing_a_caseII
    hG Sgen hSgen hk T hT l hTlinf hCinf hNinf

/-- Theorem 9(b): Sharpness of commutator transversality: there exists a faithful measure-preserving
`H_3(ℤ)`-action with a `⟨U, Z⟩`-covariant `φ`-filtration for `φ(U^a Z^c) = a` (`φ(U) = 1`, `φ(Z) = 0`)
and `1`-bounded `f_1, f_2` satisfying `𝔼[f_1 | ℱ_{-∞}] = 0` and `𝔼[f_1 | Π_{⟨U⟩}(X)] = 0`,
yet `f_1(U^n x) f_2(V^n x) = 1` identically for all `n ∈ ℤ` and all `x ∈ X`. -/
theorem thm_mixing_b :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
      (S : MPSystem Heisenberg3 X μ)
      (φ : IntHom Heisenberg3.subUZ)
      (fil : CovariantFiltration S Heisenberg3.subUZ φ)
      (eU : Subgroup.zpowers Heisenberg3.U ≃* Multiplicative (Fin 1 → ℤ) × PUnit)
      (f₁ f₂ : X → ℂ),
      (∀ g : Heisenberg3, (∀ x, S.act g x = x) → g = 1) ∧
      (evalInt φ ⟨Heisenberg3.U, Subgroup.subset_closure (Or.inl rfl)⟩ = 1) ∧
      (evalInt φ ⟨Heisenberg3.Z, Subgroup.subset_closure (Or.inr rfl)⟩ = 0) ∧
      Measurable f₁ ∧ Measurable f₂ ∧
      (∀ x, ‖f₁ x‖ ≤ 1) ∧ (∀ x, ‖f₂ x‖ ≤ 1) ∧
      (μ[f₁ | fil.F_neg_infty] =ᵐ[μ] 0) ∧
      (μ[f₁ | abelianPinsker S (Subgroup.zpowers Heisenberg3.U) eU] =ᵐ[μ] 0) ∧
      (∀ (n : ℤ) (x : X),
        f₁ (S.act (Heisenberg3.U ^ n) x) * f₂ (S.act (Heisenberg3.V ^ n) x) = 1) :=
  NilpotentGowers.Proofs.MixingSharpness.thm_mixing_b

end NilpotentGowers.Statements
