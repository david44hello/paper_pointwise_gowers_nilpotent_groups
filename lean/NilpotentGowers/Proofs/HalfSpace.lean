-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
public import NilpotentGowers.Proofs.BirkhoffMartingale
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open NilpotentGowers.Proofs.BirkhoffMartingale
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs.HalfSpace

universe u v

/-! ## Section 1: Explicit external signature abbreviations (matching `Statements.lean`) -/

abbrev LemGowersBType : Prop :=
  ∀ {N q : ℕ}, 1 ≤ N → 1 ≤ q → ∀ {M : ℝ}, 0 ≤ M →
    ∀ (a b : ℤ → ℂ), (∀ n : ℤ, 1 ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) →
      gowersNorm q N a ≤ (2 : ℝ) ^ ((q : ℝ) / ((2 ^ q : ℕ) : ℝ)) * M ∧
      (gowersNorm q N a) ^ (2 ^ q) ≤
        gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
          ((2 ^ q : ℕ) : ℝ) * M ^ (2 ^ q - 1) *
            (((N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖)

abbrev LemGowersCType : Prop :=
  ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) →
    (∀ (N M : ℕ), 1 ≤ N → N ≤ M →
      gowersNorm q N a ≤
        ((M : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) * gowersNorm q M a +
          2 * (((M - N : ℕ) : ℝ) / (N : ℝ)) ^ (((q + 1 : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ))) ∧
    ((∀ ρ : ℚ, 1 < ρ → ρ < 2 →
        Tendsto (fun j : ℕ => gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ a) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => gowersNorm q N a) atTop (𝓝 0))

abbrev LemGowersDType : Prop :=
  HostKraNilsequenceCriterion → ∀ {q : ℕ}, 1 ≤ q →
    ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) → SatisfiesHKCondition q a →
      ∀ (ψ : ℤ → ℂ), IsNilsequence (q - 1) ψ →
        Tendsto (fun N : ℕ => weightedErgAvg N ψ a) atTop (𝓝 0)

abbrev LemSmallValAType : Prop :=
  ∀ {d N : ℕ}, 1 ≤ N →
    ∀ (P : MvPolynomial (Fin d) ℚ), P ≠ 0 → 1 ≤ P.totalDegree →
      (∀ x : Fin d → ℤ, ∃ z : ℤ, MvPolynomial.eval (fun i => (x i : ℚ)) P = (z : ℚ)) →
      ((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => MvPolynomial.eval (fun i => (x i : ℚ)) P = 0)).card ≤
        P.totalDegree * (2 * N - 1) ^ (d - 1)

abbrev LemMalcevBEngelType : Prop :=
  ∀ {c : ℕ} {G : Type u} [Group G], IsNilpotentOfStep c G →
    ∀ (U V : G) (φ : IntHom (subgroupH_UV c U V)),
      ∃ Q : MvPolynomial (Fin (engelLength c U V)) ℚ,
        ∀ h : Fin (engelLength c U V) → ℤ,
          MvPolynomial.eval (fun i => (h i : ℚ)) Q =
            (evalInt φ ⟨terminalEngelShift c U V h,
              Subgroup.subset_closure (Or.inr ⟨h, rfl⟩)⟩ : ℚ)

abbrev ThmEngelAType : Prop :=
  ∀ {c : ℕ} {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X},
    IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ) (U V : G), U ≠ 1 → U ≠ V →
      ∀ (f₁ f₂ : X → ℂ), Measurable f₁ → Measurable f₂ →
        (∀ x, ‖f₁ x‖ ≤ 1) → (∀ x, ‖f₂ x‖ ≤ 1) →
        ∀ (s N : ℕ), 1 ≤ N →
          ∫ x, (gowersNorm (s + 1) N
              (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) ^ (2 ^ (s + 1)) ∂μ ≤
            (2 : ℝ) ^ (s + 2) *
              (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
                  ‖engelBoxIntegral S c U V s f₁ v h‖))) ^
                ((2 : ℝ) ^ (-(engelLength c U V : ℤ)))

abbrev ThmEngelBType : Prop :=
  ∀ {c : ℕ} {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X},
    IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ) (U V : G), U ≠ 1 → U ≠ V →
      ∀ (f₁ f₂ : X → ℂ), Measurable f₁ → Measurable f₂ →
        (∀ x, ‖f₁ x‖ ≤ 1) → (∀ x, ‖f₂ x‖ ≤ 1) →
        ∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) →
        ∀ (N : ℕ), 1 ≤ N →
          ∫ x, ‖weightedErgAvg N w
              (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ^ 2 ∂μ ≤
            2 *
              (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
                avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
                  ‖engelBoxIntegral S c U V 0 f₁ v₁ h‖ ^ 2))) ^
                ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ)))

abbrev Thm2StepType : Prop :=
  ∀ {G : Type u} [Group G], IsNilpotentOfStep 2 G →
    ∀ {k : ℕ}, 2 ≤ k → ∀ (T : Fin k → G), Function.Injective T →
      ∀ (l : Fin k), T l ≠ 1 →
        ∃ (M₁ t₀ L R p : ℕ) (_ht₀ : t₀ ≤ M₁ + 1) (_hp : p = M₁ + 1 + L)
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
          (∀ t : Fin t₀,
            let tIdx : Fin p := ⟨t.1, by omega⟩
            (∀ h, d t h ∈ Subgroup.centralizer ({T l} : Set G)) ∧
            (∀ h₁ h₂ : Fin p → ℤ, (∀ i : Fin p, i.1 ≤ t.1 → h₁ i = h₂ i) → d t h₁ = d t h₂) ∧
            ∃ (m_t : Fin k),
              m_t ≠ l ∧ Commute (T l) (T m_t) ∧
              (∀ h, h tIdx = 0 → d t h = 1) ∧
              (∀ a : ℤ, d t (Pi.single tIdx a) = (T l * (T m_t)⁻¹) ^ a) ∧
              (∀ h, d t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹ ∈ Subgroup.center G) ∧
              IsCentralPolyDegLe2 T (fun h => d t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹)) ∧
          (∀ j : Fin L,
            let uIdx : Fin p := ⟨M₁ + 1 + j.1, by omega⟩
            let proj : (Fin p → ℤ) → Fin (M₁ + 1) → ℤ := fun h i => h ⟨i.1, by omega⟩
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
          (∀ (X : Type v) [MeasurableSpace X] (μ : Measure X) (S : MPSystem G X μ)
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
                     ((2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ)))))

/-! ## Section 2: Basic algebraic, clamping, and Gowers norm helpers -/

section Helpers

@[simp]
lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs <;> simp

lemma conjPow_mul (k : ℕ) (z₁ z₂ : ℂ) :
    conjPow k (z₁ * z₂) = conjPow k z₁ * conjPow k z₂ := by
  unfold conjPow
  split_ifs <;> simp

lemma conjPow_prod {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℂ) :
    conjPow k (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow k (f i) := by
  unfold conjPow
  split_ifs <;> simp

lemma conjPow_ofReal_mul (k : ℕ) (r : ℝ) (z : ℂ) :
    conjPow k ((r : ℂ) * z) = (r : ℂ) * conjPow k z := by
  unfold conjPow
  split_ifs <;> simp

lemma conjPow_add_one (k : ℕ) (z : ℂ) :
    conjPow (k + 1) z = starRingEnd ℂ (conjPow k z) := by
  unfold conjPow
  by_cases hk : Even k
  · have hnot : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp [hk, hnot]
  · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp [hk, hev]

lemma evalInt_one {H : Type*} [Group H] (φ : IntHom H) : evalInt φ 1 = 0 := by
  simp [evalInt]

lemma evalInt_mul {H : Type*} [Group H] (φ : IntHom H) (a b : H) :
    evalInt φ (a * b) = evalInt φ a + evalInt φ b := by
  simp [evalInt, map_mul, toAdd_mul]

lemma evalInt_zpow {H : Type*} [Group H] (φ : IntHom H) (a : H) (n : ℤ) :
    evalInt φ (a ^ n) = n * evalInt φ a := by
  simp [evalInt, map_zpow, toAdd_zpow]

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private lemma tendsto_sum_finset {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter β} (s : Finset α) {f : α → β → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun b => ∑ i ∈ s, f i b) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : E)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Radial clamping onto the closed unit disk `{z : ℂ | ‖z‖ ≤ 1}`. -/
def clampUnitDisk (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else ((‖z‖ : ℂ))⁻¹ * z

lemma norm_clampUnitDisk_le_one (z : ℂ) : ‖clampUnitDisk z‖ ≤ 1 := by
  unfold clampUnitDisk
  split_ifs with h
  · exact h
  · push Not at h
    have hpos : 0 < ‖z‖ := lt_trans zero_lt_one h
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']

lemma clampUnitDisk_eq_self {z : ℂ} (hz : ‖z‖ ≤ 1) : clampUnitDisk z = z := by
  simp [clampUnitDisk, hz]

lemma measurable_clampUnitDisk : Measurable clampUnitDisk := by
  unfold clampUnitDisk
  refine Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_id ?_
  exact ((Complex.continuous_ofReal.comp continuous_norm).measurable.inv).mul measurable_id

private lemma measurable_comp_clamp_sub {X : Type*} (m : MeasurableSpace X)
    {f : X → ℂ} (hf : Measurable[m] f) :
    Measurable[m] (fun x => clampUnitDisk (f x)) := by
  let _ : MeasurableSpace X := m
  exact measurable_clampUnitDisk.comp hf

private lemma stronglyMeasurable_mul_sub {X : Type*} (m : MeasurableSpace X)
    {u v : X → ℂ} (hu : StronglyMeasurable[m] u) (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun x => u x * v x) := by
  let _ : MeasurableSpace X := m
  exact hu.mul hv

private lemma stronglyMeasurable_const_sub {X : Type*} (m : MeasurableSpace X) (c : ℂ) :
    StronglyMeasurable[m] (fun _ : X => c) := by
  let _ : MeasurableSpace X := m
  exact stronglyMeasurable_const

private lemma stronglyMeasurable_conjPow_sub {X : Type*} (m : MeasurableSpace X)
    (k : ℕ) {u : X → ℂ} (hu : StronglyMeasurable[m] u) :
    StronglyMeasurable[m] (fun x => conjPow k (u x)) := by
  let _ : MeasurableSpace X := m
  unfold conjPow
  split_ifs
  · exact hu
  · exact Complex.continuous_conj.comp_stronglyMeasurable hu

private lemma measurable_of_stronglyMeasurable_complex_sub {X : Type*} (m : MeasurableSpace X)
    {u : X → ℂ} (hu : StronglyMeasurable[m] u) : Measurable[m] u := by
  let _ : MeasurableSpace X := m
  exact hu.measurable

lemma aestronglyMeasurable_conjPow_sub {X : Type*} {m : MeasurableSpace X}
    [MeasurableSpace X] {μ : Measure X} (k : ℕ) {u : X → ℂ}
    (hu : AEStronglyMeasurable[m] u μ) :
    AEStronglyMeasurable[m] (fun x => conjPow k (u x)) μ := by
  rcases hu with ⟨g, hg_sm, hg_ae⟩
  refine ⟨fun x => conjPow k (g x), stronglyMeasurable_conjPow_sub m k hg_sm, ?_⟩
  filter_upwards [hg_ae] with x hx
  rw [hx]

lemma aestronglyMeasurable_prod_sub {X ι : Type*} {m : MeasurableSpace X}
    [MeasurableSpace X] {μ : Measure X} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ) :
    AEStronglyMeasurable[m] (fun x => ∏ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, stronglyMeasurable_const_sub m 1, by simp⟩
  | @insert a s ha ih =>
    have ha_m : AEStronglyMeasurable[m] (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_m : AEStronglyMeasurable[m] (fun x => ∏ i ∈ s, f i x) μ :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rcases ha_m with ⟨ga, hga_sm, hga_ae⟩
    rcases hs_m with ⟨gs, hgs_sm, hgs_ae⟩
    refine ⟨fun x => ga x * gs x, stronglyMeasurable_mul_sub m hga_sm hgs_sm, ?_⟩
    filter_upwards [hga_ae, hgs_ae] with x hxa hxs
    rw [Finset.prod_insert ha, hxa, hxs]

/-- Replace an `AEStronglyMeasurable[m]` `1`-bounded complex function by an `a.e.`-equal
strictly `Measurable[m]` `1`-bounded function. -/
lemma exists_measurable_le_one_ae_eq {X : Type*} {m : MeasurableSpace X}
    [MeasurableSpace X] {μ : Measure X} {u : X → ℂ}
    (hu_m : AEStronglyMeasurable[m] u μ) (hu_b : ∀ x, ‖u x‖ ≤ 1) :
    ∃ u' : X → ℂ, Measurable[m] u' ∧ (∀ x, ‖u' x‖ ≤ 1) ∧ u' =ᵐ[μ] u := by
  rcases hu_m with ⟨g, hg_sm, hg_ae⟩
  have hg_m : Measurable[m] g := measurable_of_stronglyMeasurable_complex_sub m hg_sm
  refine ⟨fun x => clampUnitDisk (g x), measurable_comp_clamp_sub m hg_m,
    fun x => norm_clampUnitDisk_le_one (g x), ?_⟩
  filter_upwards [hg_ae] with x hx
  rw [← hx, clampUnitDisk_eq_self (hu_b x)]

lemma gowersNorm_nonneg (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  exact Real.rpow_nonneg (le_max_left 0 _) _

lemma gowersNorm_const_mul (q N : ℕ) {K : ℝ} (hK : 0 ≤ K) (a : ℤ → ℂ) :
    gowersNorm q N (fun n => (K : ℂ) * a n) = K * gowersNorm q N a := by
  have hpow : gowersPow q N (fun n => (K : ℂ) * a n) =
      ((K ^ (2 ^ q) : ℝ) : ℂ) * gowersPow q N a := by
    have hsum_eq :
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
            ∏ ω : Fin q → Bool,
              conjPow (bitWeight ω) (onInterval N (fun m => (K : ℂ) * a m) (n + bitDot ω v))) =
        ((K ^ (2 ^ q) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
              ∏ ω : Fin q → Bool,
                conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hfactor : ∀ ω : Fin q → Bool,
          conjPow (bitWeight ω) (onInterval N (fun m => (K : ℂ) * a m) (n + bitDot ω v)) =
            (K : ℂ) * conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v)) := by
        intro ω
        unfold onInterval
        split_ifs
        · exact conjPow_ofReal_mul _ K _
        · unfold conjPow; split_ifs <;> simp
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcard : (Finset.univ : Finset (Fin q → Bool)).card = 2 ^ q := by simp
      rw [hcard]
      push_cast
      rfl
    unfold gowersPow gowersInner
    rw [hsum_eq]
    ring
  unfold gowersNorm
  rw [hpow]
  let Kp : ℝ := K ^ (2 ^ q)
  have hKp : 0 ≤ Kp := pow_nonneg hK _
  have hre : ((Kp : ℂ) * gowersPow q N a).re = Kp * (gowersPow q N a).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hmax : max (0 : ℝ) (Kp * (gowersPow q N a).re) = Kp * max 0 (gowersPow q N a).re := by
    have h1 := mul_max_of_nonneg (0 : ℝ) (gowersPow q N a).re hKp
    simpa using h1.symm
  change (max 0 (((Kp : ℂ) * gowersPow q N a).re)) ^ ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ)) = _
  rw [hre, hmax, Real.mul_rpow hKp (le_max_left 0 _)]
  have hexp : Kp ^ ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ)) = K := by
    dsimp [Kp]
    rw [← Real.rpow_natCast K (2 ^ q), ← Real.rpow_mul hK]
    have hne : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_one_div_cancel hne, Real.rpow_one]
  rw [hexp]

/-! ### Self-contained Gowers–Cauchy–Schwarz and Gowers triangle inequality for all `q ≥ 1` -/

private lemma gowersInner_cs_coord {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (a : (Fin q → Bool) → ℤ → ℂ) (i : Fin q) :
    let aF : (Fin q → Bool) → ℤ → ℂ := fun ω => a (Function.update ω i false)
    let aT : (Fin q → Bool) → ℤ → ℂ := fun ω => a (Function.update ω i true)
    (gowersInner q N aF).im = 0 ∧ 0 ≤ (gowersInner q N aF).re ∧
    (gowersInner q N aT).im = 0 ∧ 0 ≤ (gowersInner q N aT).re ∧
    ‖gowersInner q N a‖ ^ 2 ≤ (gowersInner q N aF).re * (gowersInner q N aT).re := by
  classical
  have _ := hq
  let S_rest : Finset (Fin q → ℤ) :=
    (Fintype.piFinset (fun _ : Fin q => symBox N)).filter (fun v' => v' i = 0)
  let CubeF : Finset (Fin q → Bool) := Finset.univ.filter (fun ω => ω i = false)
  have hzero_box : (0 : ℤ) ∈ symBox N := by
    simp only [symBox, Finset.mem_Ioo]
    omega
  have hdecomp : ∀ (b : (Fin q → Bool) → ℤ → ℂ),
      gowersInner q N b =
        ((N : ℂ) ^ (q + 1))⁻¹ *
          ∑ v' ∈ S_rest,
            (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ ω ∈ CubeF, conjPow (bitWeight ω)
                (onInterval N (b (Function.update ω i false)) (m + bitDot ω v'))) *
            starRingEnd ℂ
              (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∏ ω ∈ CubeF, conjPow (bitWeight ω)
                  (onInterval N (b (Function.update ω i true)) (m + bitDot ω v'))) := by
    intro b
    unfold gowersInner
    congr 1
    have hv_split : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
          (∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N (b ω) (n + bitDot ω v))) =
        ∑ v' ∈ S_rest, ∑ t ∈ symBox N,
          (∏ ω : Fin q → Bool,
            conjPow (bitWeight ω)
              (onInterval N (b ω) (n + bitDot ω (Function.update v' i t)))) := by
      intro n _
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun v _ => (Function.update v i 0, v i)) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Fintype.mem_piFinset] at hv
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, hv i⟩
        · intro j
          by_cases hji : j = i
          · subst hji; simpa using hzero_box
          · simpa [Function.update_of_ne hji] using hv j
        · simp
      · intro v₁ _ v₂ _ hpair
        simp only [Prod.mk.injEq] at hpair
        ext j
        by_cases hji : j = i
        · subst hji; exact hpair.2
        · have := congrFun hpair.1 j
          simpa [Function.update_of_ne hji] using this
      · rintro ⟨v', t⟩ hvt
        rcases Finset.mem_product.mp hvt with ⟨hv', ht⟩
        rcases Finset.mem_filter.mp hv' with ⟨hv'_box, hv'0⟩
        dsimp only at hv'_box hv'0 ht
        simp only [Fintype.mem_piFinset] at hv'_box
        refine ⟨Function.update v' i t, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji; simpa using ht
          · simpa [Function.update_of_ne hji] using hv'_box j
        · refine Prod.ext (funext fun j => ?_) (by simp)
          by_cases hji : j = i
          · subst hji
            dsimp only
            rw [Function.update_self]
            exact hv'0.symm
          · simp [Function.update_of_ne hji]
      · intro v _
        have hupd : Function.update (Function.update v i 0) i (v i) = v := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]
        rw [hupd]
    rw [Finset.sum_congr rfl hv_split, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' hv' => ?_
    have _hv'0 : v' i = 0 := (Finset.mem_filter.mp hv').2
    have hcube_prod : ∀ (n t : ℤ),
        (∏ ω : Fin q → Bool,
          conjPow (bitWeight ω)
            (onInterval N (b ω) (n + bitDot ω (Function.update v' i t)))) =
        (∏ ω ∈ CubeF,
          conjPow (bitWeight ω)
            (onInterval N (b (Function.update ω i false)) (n + bitDot ω v'))) *
        starRingEnd ℂ
          (∏ ω ∈ CubeF,
            conjPow (bitWeight ω)
              (onInterval N (b (Function.update ω i true)) ((n + t) + bitDot ω v'))) := by
      intro n t
      let CubeT : Finset (Fin q → Bool) := Finset.univ.filter (fun ω => ω i = true)
      have hunion : (Finset.univ : Finset (Fin q → Bool)) = CubeF ∪ CubeT := by
        ext ω
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, CubeF, CubeT, true_and,
          true_iff]
        cases ω i <;> simp
      have hdisj : Disjoint CubeF CubeT := by
        rw [Finset.disjoint_filter]
        intro ω _ h1 h2; rw [h1] at h2; cases h2
      rw [hunion, Finset.prod_union hdisj, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun ω hω => ?_
        have hωi : ω i = false := (Finset.mem_filter.mp hω).2
        have hupd : Function.update ω i false = ω := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hωi]
          · simp [Function.update_of_ne hji]
        have hdot : bitDot ω (Function.update v' i t) = bitDot ω v' := by
          unfold bitDot
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp [hωi]
          · simp [Function.update_of_ne hji]
        rw [hupd, hdot]
      · refine Finset.prod_bij (fun ω _ => Function.update ω i false) ?_ ?_ ?_ ?_
        · intro ω _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · intro ω₁ hω₁ ω₂ hω₂ heq
          have h1 : ω₁ i = true := (Finset.mem_filter.mp hω₁).2
          have h2 : ω₂ i = true := (Finset.mem_filter.mp hω₂).2
          ext j
          by_cases hji : j = i
          · subst hji; rw [h1, h2]
          · have := congrFun heq j
            simpa [Function.update_of_ne hji] using this
        · intro ω hω
          have hωi : ω i = false := (Finset.mem_filter.mp hω).2
          refine ⟨Function.update ω i true,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
          ext j
          by_cases hji : j = i
          · subst hji; simp [hωi]
          · simp [Function.update_of_ne hji]
        · intro ω hω
          have hωi : ω i = true := (Finset.mem_filter.mp hω).2
          set ωF := Function.update ω i false
          have hupdT : Function.update ωF i true = ω := by
            ext j; by_cases hji : j = i
            · subst hji; simp [ωF, hωi]
            · simp [ωF, Function.update_of_ne hji]
          have hbw : bitWeight ω = bitWeight ωF + 1 := by
            unfold bitWeight
            have hset : (Finset.univ.filter fun j => ω j = true) =
                insert i (Finset.univ.filter fun j => ωF j = true) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hji : j = i
              · subst hji; simp [hωi]
              · simp [ωF, hji]
            have hnot : i ∉ (Finset.univ.filter fun j => ωF j = true) := by simp [ωF]
            rw [hset, Finset.card_insert_of_notMem hnot]
          have hdot : n + bitDot ω (Function.update v' i t) = (n + t) + bitDot ωF v' := by
            unfold bitDot
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
              ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
            have hsum_eq : ∑ x ∈ Finset.univ.erase i,
                (if ω x = true then Function.update v' i t x else 0) =
                ∑ x ∈ Finset.univ.erase i, (if ωF x = true then v' x else 0) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              simp [ωF, Function.update_of_ne hji]
            have hF_i : ωF i = false := by simp [ωF]
            rw [hsum_eq]
            simp [hωi, hF_i]
            ring
          rw [hupdT, hbw, hdot, conjPow_add_one]
    simp_rw [hcube_prod, ← Finset.mul_sum]
    have ht_eq : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (∑ t ∈ symBox N,
          starRingEnd ℂ
            (∏ ω ∈ CubeF,
              conjPow (bitWeight ω)
                (onInterval N (b (Function.update ω i true)) ((n + t) + bitDot ω v')))) =
        starRingEnd ℂ
          (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ω ∈ CubeF,
              conjPow (bitWeight ω)
                (onInterval N (b (Function.update ω i true)) (m + bitDot ω v'))) := by
      intro n hn
      rw [map_sum]
      simp only [Finset.mem_Icc] at hn
      let Shifted := Finset.Ioo (n - (N : ℤ)) (n + (N : ℤ))
      have hbij : (∑ t ∈ symBox N,
          starRingEnd ℂ
            (∏ ω ∈ CubeF,
              conjPow (bitWeight ω)
                (onInterval N (b (Function.update ω i true)) ((n + t) + bitDot ω v')))) =
          ∑ m ∈ Shifted,
            starRingEnd ℂ
              (∏ ω ∈ CubeF,
                conjPow (bitWeight ω)
                  (onInterval N (b (Function.update ω i true)) (m + bitDot ω v'))) := by
        refine Finset.sum_bij (fun t _ => n + t) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [symBox, Finset.mem_Ioo] at ht
          simp only [Shifted, Finset.mem_Ioo]
          omega
        · intro t₁ _ t₂ _ heq; omega
        · intro m hm
          simp only [Shifted, Finset.mem_Ioo] at hm
          exact ⟨m - n, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by ring⟩
        · intro _ _; rfl
      rw [hbij]
      symm
      refine Finset.sum_subset (fun m hm => ?_) (fun m _ hnot => ?_)
      · simp only [Finset.mem_Icc] at hm
        simp only [Shifted, Finset.mem_Ioo]
        omega
      · have hω0 : (fun _ : Fin q => false) ∈ CubeF :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hzero_fac : conjPow (bitWeight (fun _ : Fin q => false))
            (onInterval N (b (Function.update (fun _ : Fin q => false) i true))
              (m + bitDot (fun _ : Fin q => false) v')) = 0 := by
          have hdot0 : bitDot (fun _ : Fin q => false) v' = 0 := by simp [bitDot]
          rw [hdot0, add_zero]
          have hnot_mem : ¬ (1 ≤ m ∧ m ≤ (N : ℤ)) :=
            fun hmem => hnot (Finset.mem_Icc.mpr hmem)
          have hon0 : onInterval N (b (Function.update (fun _ : Fin q => false) i true)) m = 0 := by
            simp [onInterval, hnot_mem]
          rw [hon0]
          unfold conjPow; split_ifs <;> simp
        rw [Finset.prod_eq_zero hω0 hzero_fac, map_zero]
    rw [Finset.sum_congr rfl fun n hn => by rw [ht_eq n hn], ← Finset.sum_mul]
  intro aF aT
  let A : (Fin q → ℤ) → ℂ := fun v' =>
    ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∏ ω ∈ CubeF, conjPow (bitWeight ω)
        (onInterval N (a (Function.update ω i false)) (m + bitDot ω v'))
  let B : (Fin q → ℤ) → ℂ := fun v' =>
    ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∏ ω ∈ CubeF, conjPow (bitWeight ω)
        (onInterval N (a (Function.update ω i true)) (m + bitDot ω v'))
  let rF : ℝ := ((N : ℝ) ^ (q + 1))⁻¹ * ∑ v' ∈ S_rest, ‖A v'‖ ^ 2
  let rT : ℝ := ((N : ℝ) ^ (q + 1))⁻¹ * ∑ v' ∈ S_rest, ‖B v'‖ ^ 2
  have ha_eq : gowersInner q N a =
      ((N : ℂ) ^ (q + 1))⁻¹ * ∑ v' ∈ S_rest, A v' * starRingEnd ℂ (B v') := hdecomp a
  have haF_eq : gowersInner q N aF = (rF : ℂ) := by
    rw [hdecomp aF]
    have h1 : ∀ (ω : Fin q → Bool),
        aF (Function.update ω i false) = a (Function.update ω i false) ∧
        aF (Function.update ω i true) = a (Function.update ω i false) := by
      intro ω
      dsimp [aF]
      simp
    have hsum : (∑ v' ∈ S_rest,
        (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ω ∈ CubeF, conjPow (bitWeight ω)
            (onInterval N (aF (Function.update ω i false)) (m + bitDot ω v'))) *
        starRingEnd ℂ
          (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ω ∈ CubeF, conjPow (bitWeight ω)
              (onInterval N (aF (Function.update ω i true)) (m + bitDot ω v')))) =
        ∑ v' ∈ S_rest, ((‖A v'‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun v' _ => ?_
      simp_rw [(h1 _).1, (h1 _).2]
      change A v' * starRingEnd ℂ (A v') = ((‖A v'‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum]
    dsimp [rF]
    push_cast
    rfl
  have haT_eq : gowersInner q N aT = (rT : ℂ) := by
    rw [hdecomp aT]
    have h1 : ∀ (ω : Fin q → Bool),
        aT (Function.update ω i false) = a (Function.update ω i true) ∧
        aT (Function.update ω i true) = a (Function.update ω i true) := by
      intro ω
      dsimp [aT]
      simp
    have hsum : (∑ v' ∈ S_rest,
        (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ω ∈ CubeF, conjPow (bitWeight ω)
            (onInterval N (aT (Function.update ω i false)) (m + bitDot ω v'))) *
        starRingEnd ℂ
          (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ω ∈ CubeF, conjPow (bitWeight ω)
              (onInterval N (aT (Function.update ω i true)) (m + bitDot ω v')))) =
        ∑ v' ∈ S_rest, ((‖B v'‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun v' _ => ?_
      simp_rw [(h1 _).1, (h1 _).2]
      change B v' * starRingEnd ℂ (B v') = ((‖B v'‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum]
    dsimp [rT]
    push_cast
    rfl
  have _hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hinv_nn : (0 : ℝ) ≤ ((N : ℝ) ^ (q + 1))⁻¹ := by positivity
  refine ⟨by rw [haF_eq, Complex.ofReal_im], ?_, by rw [haT_eq, Complex.ofReal_im], ?_, ?_⟩
  · rw [haF_eq, Complex.ofReal_re]
    exact mul_nonneg hinv_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [haT_eq, Complex.ofReal_re]
    exact mul_nonneg hinv_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [ha_eq, haF_eq, haT_eq, Complex.ofReal_re, Complex.ofReal_re, norm_mul, norm_inv,
      norm_pow, Complex.norm_natCast]
    dsimp [rF, rT]
    have hsum_le : ‖∑ v' ∈ S_rest, A v' * starRingEnd ℂ (B v')‖ ≤
        ∑ v' ∈ S_rest, ‖A v'‖ * ‖B v'‖ := by
      calc
        ‖∑ v' ∈ S_rest, A v' * starRingEnd ℂ (B v')‖
          ≤ ∑ v' ∈ S_rest, ‖A v' * starRingEnd ℂ (B v')‖ := norm_sum_le _ _
        _ = ∑ v' ∈ S_rest, ‖A v'‖ * ‖B v'‖ := by simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_rest (fun v' => ‖A v'‖) (fun v' => ‖B v'‖)
    calc
      (((N : ℝ) ^ (q + 1))⁻¹ * ‖∑ v' ∈ S_rest, A v' * starRingEnd ℂ (B v')‖) ^ 2
        = (((N : ℝ) ^ (q + 1))⁻¹) ^ 2 * ‖∑ v' ∈ S_rest, A v' * starRingEnd ℂ (B v')‖ ^ 2 :=
            mul_pow _ _ 2
      _ ≤ (((N : ℝ) ^ (q + 1))⁻¹) ^ 2 * (∑ v' ∈ S_rest, ‖A v'‖ * ‖B v'‖) ^ 2 := by
            gcongr
      _ ≤ (((N : ℝ) ^ (q + 1))⁻¹) ^ 2 *
            ((∑ v' ∈ S_rest, ‖A v'‖ ^ 2) * (∑ v' ∈ S_rest, ‖B v'‖ ^ 2)) := by
            gcongr
      _ = (((N : ℝ) ^ (q + 1))⁻¹ * ∑ v' ∈ S_rest, ‖A v'‖ ^ 2) *
            (((N : ℝ) ^ (q + 1))⁻¹ * ∑ v' ∈ S_rest, ‖B v'‖ ^ 2) := by
            ring

lemma gowersPow_im_zero_and_re_nonneg {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) (u : ℤ → ℂ) :
    (gowersPow q N u).im = 0 ∧ 0 ≤ (gowersPow q N u).re := by
  have hi : Fin q := ⟨0, Nat.succ_le_iff.mp hq⟩
  have hcs := gowersInner_cs_coord hq hN (fun _ => u) hi
  exact ⟨hcs.1, hcs.2.1⟩

lemma gowersInner_norm_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    ‖gowersInner q N a‖ ≤ ∏ ω : Fin q → Bool, gowersNorm q N (a ω) := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ q),
      ‖gowersInner q N a‖ ^ (2 ^ m) ≤
        ∏ τ : Fin m → Bool,
          ‖gowersInner q N (fun ω => a (fun j => if h : j.1 < m then τ ⟨j.1, h⟩ else ω j))‖ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [pow_zero, pow_one]
      have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext τ
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim τ Fin.elim0
      rw [hcard, Finset.prod_singleton]
      have heq : (fun (ω : Fin q → Bool) =>
          a (fun j => if h : j.1 < 0 then Fin.elim0 ⟨j.1, h⟩ else ω j)) = a := by
        ext ω; simp
      rw [heq]
    | succ m ih =>
      intro hm
      have hm_lt : m < q := Nat.lt_of_succ_le hm
      have hprev := ih (Nat.le_of_lt hm_lt)
      have hsq : ‖gowersInner q N a‖ ^ (2 ^ (m + 1)) ≤
          ∏ τ : Fin m → Bool,
            ‖gowersInner q N
              (fun ω => a (fun j => if h : j.1 < m then τ ⟨j.1, h⟩ else ω j))‖ ^ 2 := by
        rw [pow_succ, pow_mul, Finset.prod_pow]
        exact pow_le_pow_left₀ (by positivity) hprev 2
      refine hsq.trans ?_
      have hsplit_prod :
          (∏ τ' : Fin (m + 1) → Bool,
            ‖gowersInner q N
              (fun ω => a (fun j => if h : j.1 < m + 1 then τ' ⟨j.1, h⟩ else ω j))‖) =
          ∏ τ : Fin m → Bool,
            (‖gowersInner q N
              (fun ω => a (fun j =>
                if h : j.1 < m then τ ⟨j.1, h⟩ else if j.1 = m then false else ω j))‖ *
             ‖gowersInner q N
              (fun ω => a (fun j =>
                if h : j.1 < m then τ ⟨j.1, h⟩ else if j.1 = m then true else ω j))‖) := by
        rw [Finset.prod_mul_distrib]
        let hequiv : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) ⊕ (Fin m → Bool) :=
          { toFun := fun τ' =>
              if τ' ⟨m, Nat.lt_succ_self m⟩ = false then
                Sum.inl (fun i => τ' i.castSucc)
              else
                Sum.inr (fun i => τ' i.castSucc)
            invFun := Sum.elim
              (fun τ i => if h : i.1 < m then τ ⟨i.1, h⟩ else false)
              (fun τ i => if h : i.1 < m then τ ⟨i.1, h⟩ else true)
            left_inv := fun τ' => by
              by_cases hb : τ' ⟨m, Nat.lt_succ_self m⟩ = false
              · simp only [hb, ↓reduceIte, Sum.elim_inl]
                ext ⟨j, hj⟩
                by_cases hjm : j < m
                · simp [hjm, Fin.castSucc]
                · have hjeq : j = m := by omega
                  subst hjeq; simpa using hb.symm
              · have hb' : τ' ⟨m, Nat.lt_succ_self m⟩ = true := by
                  cases h : τ' ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
                simp only [hb', Bool.true_eq_false, ↓reduceIte, Sum.elim_inr]
                ext ⟨j, hj⟩
                by_cases hjm : j < m
                · simp [hjm, Fin.castSucc]
                · have hjeq : j = m := by omega
                  subst hjeq; simpa using hb'.symm
            right_inv := by
              rintro (τ | τ)
              · simp only [Sum.elim_inl, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
                congr 1; ext ⟨j, hj⟩; simp [hj, Fin.castSucc]
              · simp only [Sum.elim_inr, lt_self_iff_false, ↓reduceDIte, Bool.true_eq_false,
                  ↓reduceIte]
                congr 1; ext ⟨j, hj⟩; simp [hj, Fin.castSucc] }
        rw [Fintype.prod_equiv hequiv _
          (Sum.elim
            (fun τ => ‖gowersInner q N
              (fun ω => a (fun j =>
                if h : j.1 < m then τ ⟨j.1, h⟩ else if j.1 = m then false else ω j))‖)
            (fun τ => ‖gowersInner q N
              (fun ω => a (fun j =>
                if h : j.1 < m then τ ⟨j.1, h⟩ else if j.1 = m then true else ω j))‖))]
        · simp [Fintype.prod_sum_type]
        · intro τ'
          by_cases hb : τ' ⟨m, Nat.lt_succ_self m⟩ = false
          · simp only [hequiv, Equiv.coe_fn_mk, hb, ↓reduceIte, Sum.elim_inl]
            congr 2; ext ω _z; congr 1; ext ⟨j, hj⟩
            by_cases hjm : j < m
            · have hjm1 : j < m + 1 := by omega
              simp [hjm, hjm1, Fin.castSucc]
            · by_cases hjeq : j = m
              · subst hjeq; simp [hb]
              · have hnot : ¬ j < m + 1 := by omega
                simp [hjm, hjeq, hnot]
          · have hb' : τ' ⟨m, Nat.lt_succ_self m⟩ = true := by
              cases h : τ' ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
            simp only [hequiv, Equiv.coe_fn_mk, hb', Bool.true_eq_false, ↓reduceIte, Sum.elim_inr]
            congr 2; ext ω _z; congr 1; ext ⟨j, hj⟩
            by_cases hjm : j < m
            · have hjm1 : j < m + 1 := by omega
              simp [hjm, hjm1, Fin.castSucc]
            · by_cases hjeq : j = m
              · subst hjeq; simp [hb']
              · have hnot : ¬ j < m + 1 := by omega
                simp [hjm, hjeq, hnot]
      rw [hsplit_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun τ _ => ?_
      let b_τ : (Fin q → Bool) → ℤ → ℂ :=
        fun ω => a (fun j => if h : j.1 < m then τ ⟨j.1, h⟩ else ω j)
      have hcs := gowersInner_cs_coord hq hN b_τ ⟨m, hm_lt⟩
      have hF_eq : (fun ω => b_τ (Function.update ω ⟨m, hm_lt⟩ false)) =
          (fun ω => a (fun j =>
            if h : j.1 < m then τ ⟨j.1, h⟩ else if j.1 = m then false else ω j)) := by
        ext ω m_z
        dsimp [b_τ]
        congr 1; ext ⟨j, hj⟩
        by_cases hjm : j < m
        · simp [hjm]
        · by_cases hjeq : j = m
          · subst hjeq; simp
          · have hne : (⟨j, hj⟩ : Fin q) ≠ ⟨m, hm_lt⟩ := fun h => hjeq (congrArg Fin.val h)
            rw [Function.update_of_ne hne]
            simp [hjm, hjeq]
      have hT_eq : (fun ω => b_τ (Function.update ω ⟨m, hm_lt⟩ true)) =
          (fun ω => a (fun j =>
            if h : j.1 < m then τ ⟨j.1, h⟩ else if j.1 = m then true else ω j)) := by
        ext ω m_z
        dsimp [b_τ]
        congr 1; ext ⟨j, hj⟩
        by_cases hjm : j < m
        · simp [hjm]
        · by_cases hjeq : j = m
          · subst hjeq; simp
          · have hne : (⟨j, hj⟩ : Fin q) ≠ ⟨m, hm_lt⟩ := fun h => hjeq (congrArg Fin.val h)
            rw [Function.update_of_ne hne]
            simp [hjm, hjeq]
      have hre_le_norm : ∀ z : ℂ, z.re ≤ ‖z‖ := Complex.re_le_norm
      calc
        ‖gowersInner q N b_τ‖ ^ 2
          ≤ (gowersInner q N (fun ω => b_τ (Function.update ω ⟨m, hm_lt⟩ false))).re *
              (gowersInner q N (fun ω => b_τ (Function.update ω ⟨m, hm_lt⟩ true))).re :=
            hcs.2.2.2.2
        _ ≤ ‖gowersInner q N (fun ω => b_τ (Function.update ω ⟨m, hm_lt⟩ false))‖ *
              ‖gowersInner q N (fun ω => b_τ (Function.update ω ⟨m, hm_lt⟩ true))‖ :=
            mul_le_mul (hre_le_norm _) (hre_le_norm _) hcs.2.2.2.1 (norm_nonneg _)
        _ = _ := by rw [hF_eq, hT_eq]
  have hfull := hstep q (le_refl q)
  have hrhs : (∏ τ : Fin q → Bool,
      ‖gowersInner q N (fun ω => a (fun j => if h : j.1 < q then τ ⟨j.1, h⟩ else ω j))‖) =
      (∏ τ : Fin q → Bool, gowersNorm q N (a τ)) ^ (2 ^ q) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have hfun : (fun (ω : Fin q → Bool) =>
        a (fun j : Fin q => if h : j.1 < q then τ ⟨j.1, h⟩ else ω j)) =
        (fun _ => a τ) := by
      ext ω m_z; congr 1; ext ⟨j, hj⟩; simp [hj]
    rw [hfun]
    change ‖gowersPow q N (a τ)‖ = (gowersNorm q N (a τ)) ^ (2 ^ q)
    rcases gowersPow_im_zero_and_re_nonneg hq hN (a τ) with ⟨him, hre⟩
    let rτ : ℝ := (gowersPow q N (a τ)).re
    have hnorm_eq : ‖gowersPow q N (a τ)‖ = rτ := by
      have hz : gowersPow q N (a τ) = (rτ : ℂ) := by
        apply Complex.ext
        · exact (Complex.ofReal_re rτ).symm
        · rw [him, Complex.ofReal_im]
      rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]
    rw [hnorm_eq]
    unfold gowersNorm
    dsimp [rτ]
    rw [max_eq_right hre, ← Real.rpow_natCast _ (2 ^ q),
      ← Real.rpow_mul hre]
    have hne : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_cancel hne, Real.rpow_one]
  rw [hrhs] at hfull
  exact le_of_pow_le_pow_left₀ (by positivity)
    (Finset.prod_nonneg fun _ _ => gowersNorm_nonneg _ _ _) hfull

/-- Triangle inequality for `gowersNorm q N` for all `q ≥ 1` and `N ≥ 1`. -/
lemma gowersNorm_add_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) (u v : ℤ → ℂ) :
    gowersNorm q N (fun n => u n + v n) ≤ gowersNorm q N u + gowersNorm q N v := by
  classical
  have hexpand : gowersPow q N (fun n => u n + v n) =
      ∑ σ : (Fin q → Bool) → Bool,
        gowersInner q N (fun ω => if σ ω then u else v) := by
    have hsum_eq :
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ w ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
            ∏ ω : Fin q → Bool,
              conjPow (bitWeight ω) (onInterval N (fun m => u m + v m) (n + bitDot ω w))) =
        ∑ σ : (Fin q → Bool) → Bool,
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ w ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
              ∏ ω : Fin q → Bool,
                conjPow (bitWeight ω)
                  (onInterval N (if σ ω then u else v) (n + bitDot ω w)) := by
      calc
        _ = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ w ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                ∑ σ : (Fin q → Bool) → Bool,
                  ∏ ω : Fin q → Bool,
                    conjPow (bitWeight ω)
                      (onInterval N (if σ ω then u else v) (n + bitDot ω w)) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
            have hterm : ∀ ω : Fin q → Bool,
                conjPow (bitWeight ω) (onInterval N (fun m => u m + v m) (n + bitDot ω w)) =
                  ∑ b : Bool,
                    conjPow (bitWeight ω)
                      (onInterval N (if b then u else v) (n + bitDot ω w)) := by
              intro ω
              rw [Fintype.sum_bool]
              simp only [↓reduceIte, Bool.false_eq_true]
              by_cases h1 : 1 ≤ n + bitDot ω w ∧ n + bitDot ω w ≤ (N : ℤ)
              · simp only [onInterval, h1]
                unfold conjPow
                split_ifs <;> simp
              · simp only [onInterval, h1]
                unfold conjPow
                split_ifs <;> simp
            simp_rw [hterm]
            rw [Fintype.prod_sum]
        _ = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ σ : (Fin q → Bool) → Bool,
                ∑ w ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                  ∏ ω : Fin q → Bool,
                    conjPow (bitWeight ω)
                      (onInterval N (if σ ω then u else v) (n + bitDot ω w)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    unfold gowersPow gowersInner
    rw [hsum_eq, Finset.mul_sum]
  rcases gowersPow_im_zero_and_re_nonneg hq hN (fun n => u n + v n) with ⟨_, hre_nn⟩
  have hpow_le : (gowersPow q N (fun n => u n + v n)).re ≤
      (gowersNorm q N u + gowersNorm q N v) ^ (2 ^ q) := by
    calc
      (gowersPow q N (fun n => u n + v n)).re
        ≤ ‖gowersPow q N (fun n => u n + v n)‖ := Complex.re_le_norm _
      _ ≤ ∑ σ : (Fin q → Bool) → Bool,
            ‖gowersInner q N (fun ω => if σ ω then u else v)‖ := by
          rw [hexpand]; exact norm_sum_le _ _
      _ ≤ ∑ σ : (Fin q → Bool) → Bool,
            ∏ ω : Fin q → Bool, gowersNorm q N (if σ ω then u else v) := by
          gcongr with σ _
          exact gowersInner_norm_le hq hN _
      _ = ∏ _ω : Fin q → Bool, (gowersNorm q N u + gowersNorm q N v) := by
          have hps := (Fintype.prod_sum
            (fun (_ : Fin q → Bool) (b : Bool) => gowersNorm q N (if b then u else v))).symm
          refine hps.trans ?_
          refine Finset.prod_congr rfl fun _ _ => ?_
          simp
      _ = (gowersNorm q N u + gowersNorm q N v) ^ (2 ^ q) := by
          rw [Finset.prod_const]
          have hcard : (Finset.univ : Finset (Fin q → Bool)).card = 2 ^ q := by simp
          rw [hcard]
  have hsum_nn : 0 ≤ gowersNorm q N u + gowersNorm q N v :=
    add_nonneg (gowersNorm_nonneg _ _ _) (gowersNorm_nonneg _ _ _)
  unfold gowersNorm
  rw [max_eq_right hre_nn]
  calc
    ((gowersPow q N (fun n => u n + v n)).re) ^ ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ))
      ≤ ((gowersNorm q N u + gowersNorm q N v) ^ (2 ^ q)) ^
          ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hre_nn hpow_le (by positivity)
    _ = gowersNorm q N u + gowersNorm q N v := by
        rw [← Real.rpow_natCast _ (2 ^ q), ← Real.rpow_mul hsum_nn]
        have hne : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_one_div_cancel hne, Real.rpow_one]

lemma gowersNorm_finset_sum_le {ι : Type*} (s : Finset ι) {q N : ℕ}
    (hq : 1 ≤ q) (hN : 1 ≤ N) (a : ι → ℤ → ℂ) :
    gowersNorm q N (fun n => ∑ i ∈ s, a i n) ≤ ∑ i ∈ s, gowersNorm q N (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : gowersPow q N (fun _ => (0 : ℂ)) = 0 := by
      unfold gowersPow gowersInner
      have hprod0 : ∀ (n : ℤ) (v : Fin q → ℤ),
          (∏ ω : Fin q → Bool,
            conjPow (bitWeight ω) (onInterval N (fun _ => (0 : ℂ)) (n + bitDot ω v))) = 0 := by
        intro n v
        refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
        unfold onInterval conjPow
        split_ifs <;> simp
      simp [hprod0]
    unfold gowersNorm
    simp only [Finset.sum_empty, h0, Complex.zero_re, max_self]
    exact le_of_eq (Real.zero_rpow (by positivity))
  | @insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (gowersNorm_add_le hq hN _ _).trans (add_le_add le_rfl ih)

end Helpers

/-! ## Section 3: Core separable half-space conditioning lemma & Schwartz–Zippel average -/

section SeparableConditioning

/-- **Core separable half-space conditioning lemma**:
If `d ∈ L^∞(ℱ_{m₀})` (`‖d‖_∞ ≤ 1`, `𝔼[d | ℱ_{m₀ - 1}] = 0`), `(g ξ)_{ξ ∈ {0,1}^ι}` lies in `H`,
`φ(g ξ) = ∑_{i ∈ ι} (if ξ i then lam i else 0)` with all `lam i ≠ 0`, then setting
`M^* := ∑_{i ∈ ι} (if decide (0 < lam i) then lam i else 0)`, we have
`𝔼[∏_ξ conjPow (par ξ) (d ∘ T_{g ξ}) | ℱ_{m₀ + M^* - 1}] = 0` `μ`-a.e., and hence its
expectation vanishes identically. -/
theorem condExp_separable_box_eq_zero
    {G : Type u} {X : Type v} {ι : Type*} [Group G] [MeasurableSpace X]
    [Fintype ι] [DecidableEq ι] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H)
    (fil : CovariantFiltration S H φ)
    (m₀ : ℤ) (d : X → ℂ) (hd_m : Measurable[fil.F m₀] d)
    (hd_b : ∀ x, ‖d x‖ ≤ 1) (hd0 : μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0)
    (g : (ι → Bool) → H) (par : (ι → Bool) → ℕ) (lam : ι → ℤ)
    (hlam : ∀ i : ι, lam i ≠ 0)
    (hsep : ∀ ξ : ι → Bool, evalInt φ (g ξ) = ∑ i : ι, if ξ i then lam i else 0) :
    let ξ_star : ι → Bool := fun i => decide (0 < lam i)
    let M_star : ℤ := ∑ i : ι, if ξ_star i then lam i else 0
    μ[fun w => ∏ ξ : ι → Bool, conjPow (par ξ) (d (S.act (g ξ).1 w)) |
      fil.F (m₀ + M_star - 1)] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := S.isProb
  intro ξ_star M_star
  have hd_amb : Measurable d := hd_m.mono (fil.le_ambient m₀) le_rfl
  have hd_int : Integrable d μ :=
    Integrable.of_bound hd_amb.aestronglyMeasurable 1 (Eventually.of_forall hd_b)
  let F_fac : (ι → Bool) → X → ℂ :=
    fun ξ w => conjPow (par ξ) (d (S.act (g ξ).1 w))
  have hF_norm : ∀ (ξ : ι → Bool) (w : X), ‖F_fac ξ w‖ ≤ 1 := fun ξ w => by
    dsimp [F_fac]
    rw [norm_conjPow]
    exact hd_b _
  have hF_amb : ∀ ξ : ι → Bool, Measurable (F_fac ξ) := fun ξ => by
    dsimp [F_fac]
    unfold conjPow
    split_ifs
    · exact hd_amb.comp (S.mp (g ξ).1).measurable
    · exact Complex.continuous_conj.measurable.comp (hd_amb.comp (S.mp (g ξ).1).measurable)
  have hstrict : ∀ ξ : ι → Bool, ξ ≠ ξ_star → evalInt φ (g ξ) ≤ M_star - 1 := by
    intro ξ hne
    have hex : ∃ i₀ : ι, ξ i₀ ≠ ξ_star i₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    rw [hsep ξ]
    dsimp [M_star]
    rw [← Finset.sum_erase_add Finset.univ (fun i => if ξ i = true then lam i else 0)
        (Finset.mem_univ i₀),
      ← Finset.sum_erase_add Finset.univ (fun i => if ξ_star i = true then lam i else 0)
        (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (if ξ i = true then lam i else 0) ≤
        ∑ i ∈ Finset.univ.erase i₀, (if ξ_star i = true then lam i else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [ξ_star]
      by_cases hpos : 0 < lam i
      · simp only [hpos, decide_true, ↓reduceIte]
        cases ξ i <;> simp [hpos.le]
      · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases ξ i <;> simp [not_lt.mp hpos]
    have hgap : (if ξ i₀ = true then lam i₀ else 0) ≤
        (if ξ_star i₀ = true then lam i₀ else 0) - 1 := by
      have hnz := hlam i₀
      dsimp [ξ_star] at hi₀ ⊢
      by_cases hpos : 0 < lam i₀
      · have hξ : ξ i₀ = false := by
          simp only [hpos, decide_true] at hi₀
          cases h : ξ i₀ <;> simp_all
        simp [hpos, hξ]; omega
      · have hξ : ξ i₀ = true := by
          simp only [hpos, decide_false] at hi₀
          cases h : ξ i₀ <;> simp_all
        simp [hpos, hξ]; omega
    linarith
  let U : X → ℂ := fun w => ∏ ξ ∈ Finset.univ.erase ξ_star, F_fac ξ w
  let V : X → ℂ := F_fac ξ_star
  have hprod_split : (fun w => ∏ ξ : ι → Bool, F_fac ξ w) = fun w => U w * V w := by
    ext w
    exact (Finset.prod_erase_mul Finset.univ (fun ξ => F_fac ξ w) (Finset.mem_univ ξ_star)).symm
  have hU_m : AEStronglyMeasurable[fil.F (m₀ + M_star - 1)] U μ := by
    refine aestronglyMeasurable_prod_sub (Finset.univ.erase ξ_star) fun ξ hξ => ?_
    have hne : ξ ≠ ξ_star := Finset.ne_of_mem_erase hξ
    have hm_le : m₀ + evalInt φ (g ξ) ≤ m₀ + M_star - 1 := by
      linarith [hstrict ξ hne]
    exact aestronglyMeasurable_conjPow_sub (par ξ)
      (CovariantFiltration.aestronglyMeasurable_act_complex fil (g ξ) hm_le hd_m)
  have hUV_int : Integrable (fun w => U w * V w) μ := by
    have hmeas : Measurable (fun w => U w * V w) :=
      (Finset.measurable_prod _ fun ξ _ => hF_amb ξ).mul (hF_amb ξ_star)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun w => ?_)
    rw [norm_mul]
    have hU_b : ‖U w‖ ≤ 1 := by
      dsimp [U]
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ξ _ => hF_norm ξ w)
    exact mul_le_one_of_le_one hU_b (norm_nonneg _) (hF_norm ξ_star w)
  have hV_int : Integrable V μ :=
    Integrable.of_bound (hF_amb ξ_star).aestronglyMeasurable 1
      (Eventually.of_forall fun w => hF_norm ξ_star w)
  have hpull : μ[fun w => U w * V w | fil.F (m₀ + M_star - 1)] =ᵐ[μ]
      fun w => U w * μ[V | fil.F (m₀ + M_star - 1)] w :=
    condExp_mul_of_aestronglyMeasurable_left_complex hU_m hUV_int hV_int
  have hV_cond : μ[V | fil.F (m₀ + M_star - 1)] =ᵐ[μ] 0 := by
    have hM_eq : M_star = evalInt φ (g ξ_star) := (hsep ξ_star).symm
    have hbase0 : μ[fun w => d (S.act (g ξ_star).1 w) | fil.F (m₀ + M_star - 1)] =ᵐ[μ] 0 := by
      rw [hM_eq]
      exact CovariantFiltration.condExp_act_eq_zero fil (g ξ_star) m₀ hd_int hd0
    dsimp [V, F_fac]
    unfold conjPow
    split_ifs
    · exact hbase0
    · let Lconj : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
      have hcomm : (fun w => Lconj (μ[fun y => d (S.act (g ξ_star).1 y) |
          fil.F (m₀ + M_star - 1)] w)) =ᵐ[μ]
          μ[fun y => Lconj (d (S.act (g ξ_star).1 y)) | fil.F (m₀ + M_star - 1)] :=
        Lconj.comp_condExp_comm ((S.mp (g ξ_star).1).integrable_comp_of_integrable hd_int)
      filter_upwards [hcomm.symm, hbase0] with w hw1 hw2
      simp only [Pi.zero_apply] at hw2
      change μ[fun y => Lconj (d (S.act (g ξ_star).1 y)) | fil.F (m₀ + M_star - 1)] w = 0
      rw [hw1, hw2, map_zero]
  rw [hprod_split]
  filter_upwards [hpull, hV_cond] with w hw1 hw2
  simp only [Pi.zero_apply] at hw2
  change μ[fun y => U y * V y | fil.F (m₀ + M_star - 1)] w = 0
  rw [hw1, hw2, mul_zero]

theorem separable_box_integral_zero
    {G : Type u} {X : Type v} {ι : Type*} [Group G] [MeasurableSpace X]
    [Fintype ι] [DecidableEq ι] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H)
    (fil : CovariantFiltration S H φ)
    (m₀ : ℤ) (d : X → ℂ) (hd_m : Measurable[fil.F m₀] d)
    (hd_b : ∀ x, ‖d x‖ ≤ 1) (hd0 : μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0)
    (g : (ι → Bool) → H) (par : (ι → Bool) → ℕ) (lam : ι → ℤ)
    (hlam : ∀ i : ι, lam i ≠ 0)
    (hsep : ∀ ξ : ι → Bool, evalInt φ (g ξ) = ∑ i : ι, if ξ i then lam i else 0) :
    ∫ w, (∏ ξ : ι → Bool, conjPow (par ξ) (d (S.act (g ξ).1 w))) ∂μ = 0 := by
  have : IsProbabilityMeasure μ := S.isProb
  let ξ_star : ι → Bool := fun i => decide (0 < lam i)
  let M_star : ℤ := ∑ i : ι, if ξ_star i then lam i else 0
  have hcond := condExp_separable_box_eq_zero S H φ fil m₀ d hd_m hd_b hd0 g par lam hlam hsep
  calc
    ∫ w, (∏ ξ : ι → Bool, conjPow (par ξ) (d (S.act (g ξ).1 w))) ∂μ
      = ∫ w, μ[fun y => ∏ ξ : ι → Bool, conjPow (par ξ) (d (S.act (g ξ).1 y)) |
          fil.F (m₀ + M_star - 1)] w ∂μ :=
        (integral_condExp (fil.le_ambient (m₀ + M_star - 1))).symm
    _ = ∫ _w, (0 : ℂ) ∂μ := integral_congr_ae hcond
    _ = 0 := integral_zero _ _

/-- Schwartz–Zippel wrapper converting `LemSmallValAType` into a uniform `avgSymBox` fraction bound. -/
lemma avgSymBox_zero_locus_le (h_smallval_a : LemSmallValAType)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (P : MvPolynomial (Fin m) ℚ) (hP : P ≠ 0) (hdeg : 1 ≤ P.totalDegree)
    (hint : ∀ x : Fin m → ℤ, ∃ z : ℤ, MvPolynomial.eval (fun i => (x i : ℚ)) P = (z : ℚ)) :
    avgSymBox N (fun x : Fin m → ℤ =>
      if MvPolynomial.eval (fun i => (x i : ℚ)) P = 0 then (1 : ℝ) else 0) ≤
      (P.totalDegree : ℝ) / (2 * (N : ℝ) - 1) := by
  have hcard_nat := h_smallval_a hN P hP hdeg hint
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
    have : 1 ≤ 2 * N := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hcard_real :
      (((Fintype.piFinset (fun _ : Fin m => symBox N)).filter
        (fun x => MvPolynomial.eval (fun i => (x i : ℚ)) P = 0)).card : ℝ) ≤
      (P.totalDegree : ℝ) * (2 * (N : ℝ) - 1) ^ (m - 1) := by
    have h1 : (((Fintype.piFinset (fun _ : Fin m => symBox N)).filter
        (fun x => MvPolynomial.eval (fun i => (x i : ℚ)) P = 0)).card : ℝ) ≤
        ((P.totalDegree * (2 * N - 1) ^ (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    simpa [hcast] using h1
  unfold avgSymBox
  rw [Finset.sum_boole]
  have hpow_split : (2 * (N : ℝ) - 1) ^ m =
      (2 * (N : ℝ) - 1) ^ (m - 1) * (2 * (N : ℝ) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  calc
    ((2 * (N : ℝ) - 1) ^ m)⁻¹ *
        (((Fintype.piFinset (fun _ : Fin m => symBox N)).filter
          (fun x => MvPolynomial.eval (fun i => (x i : ℚ)) P = 0)).card : ℝ)
      ≤ ((2 * (N : ℝ) - 1) ^ m)⁻¹ *
          ((P.totalDegree : ℝ) * (2 * (N : ℝ) - 1) ^ (m - 1)) := by
        gcongr
    _ = (P.totalDegree : ℝ) / (2 * (N : ℝ) - 1) := by
        rw [hpow_split]
        field_simp [h2N_pos.ne']

lemma avgSymBox_coord_zero_le (h_smallval_a : LemSmallValAType)
    {m N : ℕ} (hN : 1 ≤ N) (i : Fin m) :
    avgSymBox N (fun x : Fin m → ℤ => if x i = 0 then (1 : ℝ) else 0) ≤
      (1 : ℝ) / (2 * (N : ℝ) - 1) := by
  have hm : 1 ≤ m := by have := i.2; omega
  let P : MvPolynomial (Fin m) ℚ := MvPolynomial.X i
  have hP_ne : P ≠ 0 := MvPolynomial.X_ne_zero i
  have hP_deg : P.totalDegree = 1 := MvPolynomial.totalDegree_X i
  have h1 := avgSymBox_zero_locus_le h_smallval_a hm hN P hP_ne (by omega)
    (fun x => ⟨x i, by simp [P]⟩)
  have heq : (fun x : Fin m → ℤ =>
      if MvPolynomial.eval (fun j => (x j : ℚ)) P = 0 then (1 : ℝ) else 0) =
      (fun x : Fin m → ℤ => if x i = 0 then (1 : ℝ) else 0) := by
    ext x; simp [P]
  rw [heq, hP_deg, Nat.cast_one] at h1
  exact h1

lemma avgSymBox_card_eq {m N : ℕ} (hN : 1 ≤ N) :
    ((Fintype.piFinset (fun _ : Fin m => symBox N)).card : ℝ) = (2 * (N : ℝ) - 1) ^ m := by
  have hbox : (symBox N).card = 2 * N - 1 := by
    unfold symBox
    rw [Int.card_Ioo]
    omega
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbox]
  have h1 : 1 ≤ 2 * N := by omega
  push_cast [Nat.cast_sub h1]
  ring

lemma avgSymBox_const {m N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    avgSymBox N (fun _ : Fin m → ℤ => c) = c := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold avgSymBox
  rw [Finset.sum_const, nsmul_eq_mul, avgSymBox_card_eq hN,
    inv_mul_cancel_left₀ (pow_ne_zero m h2N_pos.ne')]

lemma avgSymBox_nonneg {m N : ℕ} {F : (Fin m → ℤ) → ℝ}
    (hN : 1 ≤ N) (hF : ∀ x, 0 ≤ F x) : 0 ≤ avgSymBox N F := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold avgSymBox
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hF x)

lemma avgSymBox_mono {m N : ℕ} {F₁ F₂ : (Fin m → ℤ) → ℝ}
    (hN : 1 ≤ N) (h : ∀ x, F₁ x ≤ F₂ x) : avgSymBox N F₁ ≤ avgSymBox N F₂ := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold avgSymBox
  gcongr with x _
  exact h x

lemma avgSymBox_add {m N : ℕ} (F₁ F₂ : (Fin m → ℤ) → ℝ) :
    avgSymBox N (fun x => F₁ x + F₂ x) = avgSymBox N F₁ + avgSymBox N F₂ := by
  unfold avgSymBox
  rw [Finset.sum_add_distrib, mul_add]

lemma avgSymBox_finset_sum {ι : Type*} (s : Finset ι) {m N : ℕ} (F : ι → (Fin m → ℤ) → ℝ) :
    avgSymBox N (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, avgSymBox N (F i) := by
  unfold avgSymBox
  rw [Finset.sum_comm, Finset.mul_sum]

end SeparableConditioning

/-! ## Section 4: Proof of Theorem 5(a), Case I and Case II -/

private lemma engelX_zero {G : Type*} [Group G] (U V : G) :
    ∀ j : ℕ, engelX U V j (fun _ => 0) = 1
  | 0 => by simp [engelX]
  | j + 1 => by simp [engelX]

private lemma terminalEngelShift_zero {G : Type*} [Group G] (c : ℕ) (U V : G) :
    terminalEngelShift c U V (fun _ => 0) = 1 := by
  classical
  unfold terminalEngelShift
  split_ifs with h1 h2
  · simp
  · exact engelX_zero U V _
  · rfl

set_option maxHeartbeats 400000 in
/-- **Theorem 5(a) (Case I, `c`-step pairs)** (`thm_halfspace_a_caseI_of`):
Quantitative Gowers `U^{s+1}` and uniformly weighted `L²` decay (eqs. (12)–(13)) for
`H_{U,V}`-covariant `φ`-martingale differences with `1`-transverse `φ`. -/
theorem thm_halfspace_a_caseI_of
    (h_engel_a : ThmEngelAType.{u, v})
    (h_engel_b : ThmEngelBType.{u, v})
    (h_smallval_a : LemSmallValAType)
    (h_malcev_b_engel : LemMalcevBEngelType.{u})
    {c : ℕ} {G : Type u} [Group G]
    (hG : IsNilpotentOfStep c G)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (φ : IntHom (subgroupH_UV c U V)) (hφ : IsTransverseCaseI c U V φ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (X : Type v) [MeasurableSpace X] (μ : Measure X)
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
            2 * ((C₀ + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ)))) := by
  let H := subgroupH_UV c U V
  let r := engelLength c U V
  have hU_mem : U ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hy_mem : ∀ h : Fin r → ℤ, terminalEngelShift c U V h ∈ H :=
    fun h => Subgroup.subset_closure (Or.inr ⟨h, rfl⟩)
  rcases h_malcev_b_engel hG U V φ with ⟨Q, hQ⟩
  rcases hφ with ⟨hφU, h₀, hφy₀⟩
  have hQ_zero : MvPolynomial.eval (fun _ : Fin r => (0 : ℚ)) Q = 0 := by
    have h0 := hQ (fun _ => 0)
    have hy0 : (⟨terminalEngelShift c U V (fun _ => 0), hy_mem (fun _ => 0)⟩ : H) = 1 := by
      ext; exact terminalEngelShift_zero c U V
    simpa [hy0, evalInt_one] using h0
  have hQ_h₀ : MvPolynomial.eval (fun i => (h₀ i : ℚ)) Q ≠ 0 := by
    rw [hQ h₀]
    exact_mod_cast hφy₀
  have hQ_ne : Q ≠ 0 := fun h => hQ_h₀ (by simp [h])
  have hQ_deg : 1 ≤ Q.totalDegree := by
    by_contra hlt
    have hdeg0 : Q.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    rw [hdeg0] at hQ_zero hQ_h₀
    simp at hQ_zero hQ_h₀
    exact hQ_h₀ hQ_zero
  have hr_pos : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    have heq : h₀ = (fun _ => 0) := by
      ext ⟨i, hi⟩; omega
    rw [heq] at hQ_h₀
    exact hQ_h₀ hQ_zero
  refine ⟨(Q.totalDegree : ℝ), by exact_mod_cast hQ_deg, ?_⟩
  intro X mX μ S fil m₀ d f₂ hd_m hf₂_m hd_b hf₂_b hd0
  have : IsProbabilityMeasure μ := S.isProb
  have hd_amb : Measurable d := hd_m.mono (fil.le_ambient m₀) le_rfl
  have hbox_norm_le : ∀ (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin r → ℤ),
      ‖engelBoxIntegral S c U V s d v h‖ ≤ 1 := by
    intro s v h
    unfold engelBoxIntegral
    calc
      ‖∫ w, (∏ ω : Fin (s + 1) → Bool, ∏ ε : Bool,
          conjPow (bitWeight ω + if ε then 1 else 0)
            (d (S.act (U ^ (bitDot ω v) *
              (if ε then terminalEngelShift c U V h else 1)) w))) ∂μ‖
        ≤ ∫ w, ‖∏ ω : Fin (s + 1) → Bool, ∏ ε : Bool,
            conjPow (bitWeight ω + if ε then 1 else 0)
              (d (S.act (U ^ (bitDot ω v) *
                (if ε then terminalEngelShift c U V h else 1)) w))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _w, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun w => ?_)
          dsimp only
          rw [norm_prod]
          refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
          rw [norm_prod]
          refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ε _ => ?_
          rw [norm_conjPow]
          exact hd_b _
      _ = 1 := by simp
  have hbox_good_zero : ∀ (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin r → ℤ),
      (∀ j : Fin (s + 1), v j ≠ 0) →
      MvPolynomial.eval (fun i => (h i : ℚ)) Q ≠ 0 →
      engelBoxIntegral S c U V s d v h = 0 := by
    intro s v h hv hQh
    have hφy : evalInt φ ⟨terminalEngelShift c U V h, hy_mem h⟩ ≠ 0 := by
      intro h0
      apply hQh
      rw [hQ h, h0, Int.cast_zero]
    let ι := Fin (s + 1) ⊕ Unit
    let g_shift : (ι → Bool) → H := fun ξ =>
      ⟨U ^ (bitDot (fun j => ξ (Sum.inl j)) v) *
        (if ξ (Sum.inr ()) then terminalEngelShift c U V h else 1),
        Subgroup.mul_mem H (Subgroup.zpow_mem H hU_mem _)
          (by split_ifs; exacts [hy_mem h, Subgroup.one_mem H])⟩
    let par : (ι → Bool) → ℕ := fun ξ =>
      bitWeight (fun j => ξ (Sum.inl j)) + if ξ (Sum.inr ()) then 1 else 0
    let lam : ι → ℤ := Sum.elim
      (fun j => v j * evalInt φ ⟨U, hU_mem⟩)
      (fun _ => evalInt φ ⟨terminalEngelShift c U V h, hy_mem h⟩)
    have hlam : ∀ i : ι, lam i ≠ 0 := by
      rintro (j | ⟨⟩)
      · exact mul_ne_zero (hv j) hφU
      · exact hφy
    have hsep : ∀ ξ : ι → Bool, evalInt φ (g_shift ξ) = ∑ i : ι, if ξ i then lam i else 0 := by
      intro ξ
      have hsplit_g : g_shift ξ =
          (⟨U, hU_mem⟩ : H) ^ (bitDot (fun j => ξ (Sum.inl j)) v) *
            (if ξ (Sum.inr ()) then ⟨terminalEngelShift c U V h, hy_mem h⟩ else 1) := by
        ext; dsimp [g_shift]
        congr 1; split_ifs <;> rfl
      rw [hsplit_g, evalInt_mul, evalInt_zpow, Fintype.sum_sum_type]
      congr 1
      · unfold bitDot
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [lam]
        split_ifs <;> simp
      · rw [Finset.univ_unique, Finset.sum_singleton]
        dsimp [lam]
        split_ifs <;> simp [evalInt_one]
    have hzero := separable_box_integral_zero S H φ fil m₀ d hd_m hd_b hd0
      g_shift par lam hlam hsep
    have heq : engelBoxIntegral S c U V s d v h =
        ∫ w, (∏ ξ : ι → Bool, conjPow (par ξ) (d (S.act (g_shift ξ).1 w))) ∂μ := by
      unfold engelBoxIntegral
      congr 1; ext w
      let F_p : ((Fin (s + 1) → Bool) × Bool) → ℂ := fun p =>
        conjPow (bitWeight p.1 + if p.2 then 1 else 0)
          (d (S.act (U ^ (bitDot p.1 v) *
            (if p.2 then terminalEngelShift c U V h else 1)) w))
      let G_ξ : (ι → Bool) → ℂ := fun ξ =>
        conjPow (par ξ) (d (S.act (g_shift ξ).1 w))
      let e : (ι → Bool) ≃ ((Fin (s + 1) → Bool) × Bool) :=
        { toFun := fun ξ => (fun j => ξ (Sum.inl j), ξ (Sum.inr ()))
          invFun := fun p => Sum.elim p.1 (fun _ => p.2)
          left_inv := fun ξ => by ext (j | ⟨⟩) <;> simp
          right_inv := fun ⟨_, _⟩ => by simp }
      have h1 : (∏ ω : Fin (s + 1) → Bool, ∏ ε : Bool, F_p (ω, ε)) =
          ∏ p : (Fin (s + 1) → Bool) × Bool, F_p p :=
        (Fintype.prod_prod_type F_p).symm
      have h2 : (∏ p : (Fin (s + 1) → Bool) × Bool, F_p p) = ∏ ξ : ι → Bool, G_ξ ξ :=
        Fintype.prod_equiv e.symm F_p G_ξ (fun _ => rfl)
      exact h1.trans h2
    rw [heq, hzero]
  have havg_bound : ∀ (s N : ℕ), 2 ≤ N →
      avgSymBox N (fun v : Fin (s + 1) → ℤ =>
        avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V s d v h‖)) ≤
      ((Q.totalDegree : ℝ) + (s : ℝ) + 1) / (2 * (N : ℝ) - 1) := by
    intro s N hN2
    have hN1 : 1 ≤ N := by omega
    have hboole_nn : ∀ (P_b : Prop) [Decidable P_b], (0 : ℝ) ≤ if P_b then 1 else 0 := by
      intro P_b _; split_ifs <;> norm_num
    have hpt : ∀ (v : Fin (s + 1) → ℤ) (h : Fin r → ℤ),
        ‖engelBoxIntegral S c U V s d v h‖ ≤
          (∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0) +
          (if MvPolynomial.eval (fun i => (h i : ℚ)) Q = 0 then (1 : ℝ) else 0) := by
      intro v h
      by_cases hgood : (∀ j : Fin (s + 1), v j ≠ 0) ∧
          MvPolynomial.eval (fun i => (h i : ℚ)) Q ≠ 0
      · rw [hbox_good_zero s v h hgood.1 hgood.2, norm_zero]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => hboole_nn _) (hboole_nn _)
      · refine (hbox_norm_le s v h).trans ?_
        by_cases hv : ∀ j : Fin (s + 1), v j ≠ 0
        · have hQ0 : MvPolynomial.eval (fun i => (h i : ℚ)) Q = 0 := by tauto
          simp only [hQ0, ↓reduceIte]
          linarith [Finset.sum_nonneg (s := Finset.univ)
            (f := fun j : Fin (s + 1) => if v j = 0 then (1 : ℝ) else 0)
            (fun _ _ => hboole_nn _)]
        · push Not at hv
          rcases hv with ⟨j₀, hj₀⟩
          have h1 : (1 : ℝ) ≤ ∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0 := by
            calc
              (1 : ℝ) = if v j₀ = 0 then (1 : ℝ) else 0 := by simp [hj₀]
              _ ≤ ∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0 :=
                Finset.single_le_sum
                  (f := fun j : Fin (s + 1) => if v j = 0 then (1 : ℝ) else 0)
                  (fun _ _ => hboole_nn _) (Finset.mem_univ j₀)
          have h2 : (0 : ℝ) ≤
              if MvPolynomial.eval (fun i => (h i : ℚ)) Q = 0 then (1 : ℝ) else 0 :=
            hboole_nn _
          linarith
    calc
      avgSymBox N (fun v : Fin (s + 1) → ℤ =>
          avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V s d v h‖))
        ≤ avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin r → ℤ =>
              (∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0) +
              (if MvPolynomial.eval (fun i => (h i : ℚ)) Q = 0 then (1 : ℝ) else 0))) :=
          avgSymBox_mono hN1 fun v => avgSymBox_mono hN1 fun h => hpt v h
      _ = (∑ j : Fin (s + 1), avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            if v j = 0 then (1 : ℝ) else 0)) +
          avgSymBox N (fun h : Fin r → ℤ =>
            if MvPolynomial.eval (fun i => (h i : ℚ)) Q = 0 then (1 : ℝ) else 0) := by
          simp_rw [avgSymBox_add, avgSymBox_const hN1]
          rw [avgSymBox_finset_sum]
      _ ≤ (∑ _j : Fin (s + 1), (1 : ℝ) / (2 * (N : ℝ) - 1)) +
            (Q.totalDegree : ℝ) / (2 * (N : ℝ) - 1) := by
          refine add_le_add (Finset.sum_le_sum fun j _ =>
            avgSymBox_coord_zero_le h_smallval_a hN1 j) ?_
          exact avgSymBox_zero_locus_le h_smallval_a hr_pos hN1 Q hQ_ne hQ_deg
            (fun h => ⟨_, hQ h⟩)
      _ = ((Q.totalDegree : ℝ) + (s : ℝ) + 1) / (2 * (N : ℝ) - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  refine ⟨?_, ?_⟩
  · intro s N hN2
    have hN1 : 1 ≤ N := by omega
    refine (h_engel_a hG S U V hU hUV d f₂ hd_amb hf₂_m hd_b hf₂_b s N hN1).trans ?_
    gcongr
    · exact avgSymBox_nonneg hN1 fun _ => avgSymBox_nonneg hN1 fun _ => norm_nonneg _
    · exact havg_bound s N hN2
  · intro w hw N hN2
    have hN1 : 1 ≤ N := by omega
    refine (h_engel_b hG S U V hU hUV d f₂ hd_amb hf₂_m hd_b hf₂_b w hw N hN1).trans ?_
    have hsq_le : ∀ (v₁ : Fin 1 → ℤ) (h : Fin r → ℤ),
        ‖engelBoxIntegral S c U V 0 d v₁ h‖ ^ 2 ≤ ‖engelBoxIntegral S c U V 0 d v₁ h‖ := by
      intro v₁ h
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (hbox_norm_le 0 v₁ h)
    have havg_sq : avgSymBox N (fun v₁ : Fin 1 → ℤ =>
        avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V 0 d v₁ h‖ ^ 2)) ≤
        ((Q.totalDegree : ℝ) + 1) / (2 * (N : ℝ) - 1) := by
      calc
        avgSymBox N (fun v₁ : Fin 1 → ℤ =>
            avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V 0 d v₁ h‖ ^ 2))
          ≤ avgSymBox N (fun v₁ : Fin 1 → ℤ =>
              avgSymBox N (fun h : Fin r → ℤ => ‖engelBoxIntegral S c U V 0 d v₁ h‖)) :=
            avgSymBox_mono hN1 fun v₁ => avgSymBox_mono hN1 fun h => hsq_le v₁ h
        _ ≤ ((Q.totalDegree : ℝ) + (0 : ℕ) + 1) / (2 * (N : ℝ) - 1) := havg_bound 0 N hN2
        _ = ((Q.totalDegree : ℝ) + 1) / (2 * (N : ℝ) - 1) := by norm_num
    gcongr
    exact avgSymBox_nonneg hN1 fun _ => avgSymBox_nonneg hN1 fun _ => sq_nonneg _

private lemma commutator_mem_center_of_step2 {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    (a b : G) : ⁅a, b⁆ ∈ Subgroup.center G := by
  have hbot : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2 = ⊥ := hG.2
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
    Subgroup.lowerCentralSeries_zero] at hbot
  have hab1 : ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup G), ⊤⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  rw [Subgroup.mem_center_iff]
  intro g
  have hc : ⁅⁅a, b⁆, g⁆ ∈ (⊥ : Subgroup G) := by
    rw [← hbot]
    exact Subgroup.commutator_mem_commutator hab1 (Subgroup.mem_top g)
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hc
  exact hc.eq.symm

private lemma evalInt_orderedBitProd {G : Type*} [Group G] {H : Subgroup G}
    (φ : IntHom H) : ∀ {n : ℕ} (u : Fin n → G) (hu : ∀ i, u i ∈ H) (τ : Fin n → Bool),
    ∃ hmem : orderedBitProd u τ ∈ H,
      evalInt φ ⟨orderedBitProd u τ, hmem⟩ =
        ∑ i : Fin n, if τ i then evalInt φ ⟨u i, hu i⟩ else 0
  | 0, _, _, _ =>
    ⟨Subgroup.one_mem H, by
      have hone : (⟨(1 : G), Subgroup.one_mem H⟩ : H) = 1 := rfl
      simp [orderedBitProd, hone, evalInt_one]⟩
  | n + 1, u, hu, τ => by
    rcases evalInt_orderedBitProd φ (fun i : Fin n => u i.castSucc)
      (fun i => hu i.castSucc) (fun i : Fin n => τ i.castSucc) with ⟨hm_pre, heq_pre⟩
    have hm_last : (if τ (Fin.last n) then u (Fin.last n) else 1) ∈ H := by
      split_ifs
      · exact hu _
      · exact Subgroup.one_mem H
    refine ⟨Subgroup.mul_mem H hm_pre hm_last, ?_⟩
    have hsplit : (⟨orderedBitProd u τ, Subgroup.mul_mem H hm_pre hm_last⟩ : H) =
        ⟨orderedBitProd (fun i : Fin n => u i.castSucc) (fun i : Fin n => τ i.castSucc), hm_pre⟩ *
        ⟨if τ (Fin.last n) then u (Fin.last n) else 1, hm_last⟩ := by
      ext; rfl
    rw [hsplit, evalInt_mul, heq_pre, Fin.sum_univ_castSucc]
    congr 1
    by_cases hτ : τ (Fin.last n) = true
    · simp [hτ]
    · have hτf : τ (Fin.last n) = false := by
        cases h : τ (Fin.last n) <;> simp_all
      simp only [hτf, Bool.false_eq_true, ↓reduceIte]
      have hone : (⟨(1 : G), Subgroup.one_mem H⟩ : H) = 1 := rfl
      exact evalInt_one φ

set_option maxHeartbeats 400000 in
/-- **Theorem 5(a) (Case II, `2`-step `k`-tuples)** (`thm_halfspace_a_caseII_of`):
Quantitative Gowers `U^{s+1}` and uniformly weighted `L²` decay (eqs. (12)–(13)) for
`H`-covariant `φ`-martingale differences. -/
theorem thm_halfspace_a_caseII_of
    (h_2step : Thm2StepType.{u, v})
    (h_smallval_a : LemSmallValAType)
    {G : Type u} [Group G]
    (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1)
    (H : Subgroup G) (hH : H = Subgroup.centralizer ({T l} : Set G) ∨
      ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧
        H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))))
    (φ : IntHom H) (hφ : IsTransverseCaseII T l H φ) :
    ∃ (r₀ : ℕ) (C₀ : ℝ), 1 ≤ r₀ ∧ 0 < C₀ ∧
      ∀ (X : Type v) [MeasurableSpace X] (μ : Measure X)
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
            2 * ((C₀ + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-((r₀ + 1 : ℕ) : ℤ)))) := by
  rcases h_2step hG hk T hT l hTl with
    ⟨M₁, t₀, L, R, p, ht₀, hp, d_map, z_map, b_map, hR1, hcases, hd_struct, hz_struct, hbounds⟩
  have hp_pos : 1 ≤ p := by omega
  have htL_pos : 1 ≤ t₀ + L := by
    by_cases hC : ∃ m : Fin k, m ≠ l ∧ Commute (T l) (T m)
    · by_cases hN : ∃ m : Fin k, m ≠ l ∧ ¬ Commute (T l) (T m)
      · have := hcases.2.1 ⟨hC, hN⟩; omega
      · have := hcases.2.2 hN; omega
    · have := hcases.1 hC; omega
  have hZ_le_H : Subgroup.center G ≤ H := by
    intro z hz
    rcases hH with rfl | ⟨_, rfl⟩
    · rw [Subgroup.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Subgroup.mem_center_iff.mp hz (T l)
    · exact Subgroup.subset_closure (Or.inr hz)
  rcases hφ with ⟨⟨hTl_H, hφ_Tl⟩, hφ_C, hφ_N⟩
  have hd_mem_H : ∀ (t : Fin t₀) (h : Fin p → ℤ), d_map t h ∈ H := by
    intro t h
    rcases hH with rfl | ⟨hnoC, _⟩
    · exact (hd_struct t).1 h
    · rcases (hd_struct t).2.2 with ⟨m_t, hne, hcomm, _⟩
      exact False.elim (hnoC m_t hne hcomm)
  have hb_mem_H : ∀ (j : Fin L) (u : Multiplicative (Fin (M₁ + 1) → ℤ)), b_map j u ∈ H :=
    fun j u => hZ_le_H ((hz_struct j).1 u)
  have hz_mem_H : ∀ (j : Fin L) (h : Fin p → ℤ), z_map j h ∈ H :=
    fun j h => hZ_le_H ((hz_struct j).2.2.1 h)
  have hQd_ex : ∀ t : Fin t₀, ∃ Qd : MvPolynomial (Fin p) ℚ,
      Qd ≠ 0 ∧ 1 ≤ Qd.totalDegree ∧ Qd.totalDegree ≤ 2 ∧
      ∀ h : Fin p → ℤ, MvPolynomial.eval (fun i => (h i : ℚ)) Qd =
        (evalInt φ ⟨d_map t h, hd_mem_H t h⟩ : ℚ) := by
    intro t
    let tIdx : Fin p := ⟨t.1, by omega⟩
    rcases (hd_struct t).2.2 with ⟨m_t, hmt_ne, hmt_comm, hdt_zero, hdt_single, hdt_cent, hpoly⟩
    rcases hφ_C m_t hmt_ne hmt_comm with ⟨hTmt_H, hφ_Tmt⟩
    rcases hpoly with ⟨m_c, idx₁, idx₂, P_c, val_c, hP_deg, hP_eval, hq_eq⟩
    have hcomm_H : ∀ r : Fin m_c, ⁅T (idx₁ r), T (idx₂ r)⁆ ∈ H :=
      fun r => hZ_le_H (commutator_mem_center_of_step2 hG _ _)
    let Qd : MvPolynomial (Fin p) ℚ :=
      (∑ r : Fin m_c,
        MvPolynomial.C (evalInt φ ⟨⁅T (idx₁ r), T (idx₂ r)⁆, hcomm_H r⟩ : ℚ) * P_c r) +
      MvPolynomial.C (evalInt φ ⟨T l * (T m_t)⁻¹, hTmt_H⟩ : ℚ) * MvPolynomial.X tIdx
    have hQd_eval : ∀ h : Fin p → ℤ, MvPolynomial.eval (fun i => (h i : ℚ)) Qd =
        (evalInt φ ⟨d_map t h, hd_mem_H t h⟩ : ℚ) := by
      intro h
      let qt := d_map t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹
      have hqt_H : qt ∈ H := hZ_le_H (hdt_cent h)
      have hdt_split : (⟨d_map t h, hd_mem_H t h⟩ : H) =
          ⟨qt, hqt_H⟩ * (⟨T l * (T m_t)⁻¹, hTmt_H⟩ : H) ^ (h tIdx) := by
        ext; dsimp [qt]; group
      rw [hdt_split, evalInt_mul, evalInt_zpow]
      rcases evalInt_orderedBitProd φ
        (fun r : Fin m_c => ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val_c r h))
        (fun r => Subgroup.zpow_mem H (hcomm_H r) _) (fun _ => true) with ⟨hprod_H, hprod_eval⟩
      have hqt_sub : (⟨qt, hqt_H⟩ : H) = ⟨_, hprod_H⟩ := by
        ext; exact hq_eq h
      rw [hqt_sub, hprod_eval]
      have hsum_zpow : (∑ r : Fin m_c,
          if true = true then
            evalInt φ ⟨⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val_c r h),
              Subgroup.zpow_mem H (hcomm_H r) _⟩
          else 0) =
          ∑ r : Fin m_c, (val_c r h) * evalInt φ ⟨⁅T (idx₁ r), T (idx₂ r)⁆, hcomm_H r⟩ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [↓reduceIte]
        have hzpow_sub : (⟨⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val_c r h),
            Subgroup.zpow_mem H (hcomm_H r) _⟩ : H) =
            (⟨⁅T (idx₁ r), T (idx₂ r)⁆, hcomm_H r⟩ : H) ^ (val_c r h) := by ext; rfl
        rw [hzpow_sub, evalInt_zpow]
      rw [hsum_zpow]
      dsimp [Qd]
      simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hP_eval]
      push_cast
      congr 1
      · refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      · exact mul_comm _ _
    have hQd_le2 : Qd.totalDegree ≤ 2 := by
      dsimp [Qd]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact hP_deg r
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
        norm_num
    have hQd_0 : MvPolynomial.eval (fun _ : Fin p => (0 : ℚ)) Qd = 0 := by
      have h := hQd_eval (fun _ => 0)
      have hd0_1 : (⟨d_map t (fun _ => 0), hd_mem_H t (fun _ => 0)⟩ : H) = 1 := by
        ext; exact hdt_zero (fun _ => 0) rfl
      simpa [hd0_1, evalInt_one] using h
    have hQd_1 : MvPolynomial.eval
        (fun i => (((Pi.single tIdx (1 : ℤ) : Fin p → ℤ) i : ℤ) : ℚ)) Qd ≠ 0 := by
      rw [hQd_eval (Pi.single tIdx 1)]
      have hd1 : (⟨d_map t (Pi.single tIdx 1), hd_mem_H t (Pi.single tIdx 1)⟩ : H) =
          ⟨T l * (T m_t)⁻¹, hTmt_H⟩ := by
        ext; simpa using hdt_single 1
      rw [hd1]
      exact_mod_cast hφ_Tmt
    have hQd_ne : Qd ≠ 0 := fun h => hQd_1 (by simp [h])
    have hQd_ge1 : 1 ≤ Qd.totalDegree := by
      by_contra hlt
      have h0 : Qd.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
      rw [h0] at hQd_0 hQd_1
      simp at hQd_0 hQd_1
      exact hQd_1 hQd_0
    exact ⟨Qd, hQd_ne, hQd_ge1, hQd_le2, hQd_eval⟩
  choose Qd hQd_ne hQd_ge1 hQd_le2 hQd_eval using hQd_ex
  have hQb_ex : ∀ j : Fin L, ∃ Qb : MvPolynomial (Fin p) ℚ,
      Qb ≠ 0 ∧ 1 ≤ Qb.totalDegree ∧ Qb.totalDegree ≤ 1 ∧
      ∀ h : Fin p → ℤ, MvPolynomial.eval (fun i => (h i : ℚ)) Qb =
        (evalInt φ ⟨b_map j (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) => h ⟨i.1, by omega⟩)),
          hb_mem_H j _⟩ : ℚ) := by
    intro j
    let proj : (Fin p → ℤ) → Fin (M₁ + 1) → ℤ := fun h i => h ⟨i.1, by omega⟩
    let bH : Multiplicative (Fin (M₁ + 1) → ℤ) →* H :=
      { toFun := fun u => ⟨b_map j u, hb_mem_H j u⟩
        map_one' := by ext; exact map_one (b_map j)
        map_mul' := fun x y => by ext; exact map_mul (b_map j) x y }
    let c_coeff : Fin (M₁ + 1) → ℤ := fun i =>
      evalInt φ (bH (Multiplicative.ofAdd (Pi.single i 1)))
    let Qb : MvPolynomial (Fin p) ℚ :=
      ∑ i : Fin (M₁ + 1), MvPolynomial.C (c_coeff i : ℚ) * MvPolynomial.X ⟨i.1, by omega⟩
    have hQb_eval : ∀ h : Fin p → ℤ, MvPolynomial.eval (fun i => (h i : ℚ)) Qb =
        (evalInt φ (bH (Multiplicative.ofAdd (proj h))) : ℚ) := by
      intro h
      have hvec : proj h = ∑ i : Fin (M₁ + 1), (proj h i) • Pi.single i (1 : ℤ) := by
        ext r
        simp [Finset.sum_apply, Pi.single_apply]
      have hhom : evalInt φ (bH (Multiplicative.ofAdd (proj h))) =
          ∑ i : Fin (M₁ + 1), (proj h i) * c_coeff i := by
        let ψ_add : (Fin (M₁ + 1) → ℤ) →+ ℤ :=
          { toFun := fun w => evalInt φ (bH (Multiplicative.ofAdd w))
            map_zero' := by simp [evalInt_one]
            map_add' := fun x y => by
              rw [ofAdd_add, map_mul, evalInt_mul] }
        change ψ_add (proj h) = _
        conv_lhs => rw [hvec]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        rfl
      rw [hhom]
      dsimp [Qb, proj]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      push_cast
      refine Finset.sum_congr rfl fun i _ => by ring
    have hQb_le1 : Qb.totalDegree ≤ 1 := by
      dsimp [Qb]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    have hQb_0 : MvPolynomial.eval (fun _ : Fin p => (0 : ℚ)) Qb = 0 := by
      dsimp [Qb]; simp
    have hQb_nz_pt : ∃ h₀ : Fin p → ℤ, MvPolynomial.eval (fun i => (h₀ i : ℚ)) Qb ≠ 0 := by
      rcases (hz_struct j).2.2.2 with
        ⟨m_star, hm_ne, hm_nc, hbj⟩ | ⟨r_idx, m_r, sgn, _, _, hsgn, hm_ne, hm_nc, hbj⟩
      · rcases hφ_N m_star hm_ne hm_nc with ⟨hcm_H, hφ_cm⟩
        let idxM : Fin p := ⟨M₁, by omega⟩
        refine ⟨Pi.single idxM 1, ?_⟩
        rw [hQb_eval (Pi.single idxM 1)]
        have hproj : proj (Pi.single idxM 1) = Pi.single ⟨M₁, Nat.lt_succ_self M₁⟩ 1 := by
          ext ⟨i, hi⟩
          dsimp [proj, idxM]
          by_cases him : i = M₁
          · subst him; simp
          · have h1 : (⟨i, by omega⟩ : Fin p) ≠ ⟨M₁, by omega⟩ :=
              fun h => him (congrArg Fin.val h)
            have h2 : (⟨i, hi⟩ : Fin (M₁ + 1)) ≠ ⟨M₁, Nat.lt_succ_self M₁⟩ :=
              fun h => him (congrArg Fin.val h)
            rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
        rw [hproj]
        have hb1 : bH (Multiplicative.ofAdd (Pi.single ⟨M₁, Nat.lt_succ_self M₁⟩ 1)) =
            (⟨⁅T l, T m_star⁆, hcm_H⟩ : H) ^ (-1 : ℤ) := by
          ext
          change b_map j (Multiplicative.ofAdd (Pi.single ⟨M₁, Nat.lt_succ_self M₁⟩ 1)) =
            ⁅T l, T m_star⁆ ^ (-1 : ℤ)
          exact hbj 1
        rw [hb1, evalInt_zpow]
        have : (-1 : ℤ) * evalInt φ ⟨⁅T l, T m_star⁆, hcm_H⟩ ≠ 0 := by
          intro h; apply hφ_cm; omega
        exact_mod_cast this
      · rcases hφ_N m_r hm_ne hm_nc with ⟨hcm_H, hφ_cm⟩
        let idxR : Fin p := ⟨r_idx.1, by omega⟩
        refine ⟨Pi.single idxR 1, ?_⟩
        rw [hQb_eval (Pi.single idxR 1)]
        have hproj : proj (Pi.single idxR 1) = Pi.single r_idx 1 := by
          ext ⟨i, hi⟩
          dsimp [proj, idxR]
          by_cases hir : i = r_idx.1
          · have heq1 : (⟨i, by omega⟩ : Fin p) = ⟨r_idx.1, by omega⟩ := Fin.ext hir
            have heq2 : (⟨i, hi⟩ : Fin (M₁ + 1)) = r_idx := Fin.ext hir
            rw [heq1, heq2]; simp
          · have h1 : (⟨i, by omega⟩ : Fin p) ≠ ⟨r_idx.1, by omega⟩ :=
              fun h => hir (congrArg Fin.val h)
            have h2 : (⟨i, hi⟩ : Fin (M₁ + 1)) ≠ r_idx :=
              fun h => hir (congrArg Fin.val h)
            rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
        rw [hproj]
        have hb1 : bH (Multiplicative.ofAdd (Pi.single r_idx 1)) =
            (⟨⁅T l, T m_r⁆, hcm_H⟩ : H) ^ sgn := by
          ext
          change b_map j (Multiplicative.ofAdd (Pi.single r_idx 1)) = ⁅T l, T m_r⁆ ^ sgn
          simpa only [mul_one] using hbj 1
        rw [hb1, evalInt_zpow]
        have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> omega
        exact_mod_cast (mul_ne_zero hsgn_ne hφ_cm)
    rcases hQb_nz_pt with ⟨h₀, hh₀⟩
    have hQb_ne : Qb ≠ 0 := fun h => hh₀ (by simp [h])
    have hQb_ge1 : 1 ≤ Qb.totalDegree := by
      by_contra hlt
      have h0 : Qb.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
      rw [h0] at hQb_0 hh₀
      simp at hQb_0 hh₀
      exact hh₀ hQb_0
    exact ⟨Qb, hQb_ne, hQb_ge1, hQb_le1, hQb_eval⟩
  choose Qb hQb_ne hQb_ge1 hQb_le1 hQb_eval using hQb_ex
  set C₀ : ℝ := 2 * (t₀ : ℝ) + 2 * (L : ℝ)
  have hC₀_pos : 0 < C₀ := by
    have : (1 : ℝ) ≤ (t₀ : ℝ) + (L : ℝ) := by exact_mod_cast htL_pos
    dsimp [C₀]; linarith
  refine ⟨R, C₀, hR1, hC₀_pos, ?_⟩
  intro X mX μ S fil m₀ d f hd_m hf_m hd_b hf_b hd0
  have : IsProbabilityMeasure μ := S.isProb
  intro fd
  have hfd_l : fd l = d := Function.update_self l d f
  have hd_amb : Measurable d := hd_m.mono (fil.le_ambient m₀) le_rfl
  have hfd_m : ∀ m, Measurable (fd m) := by
    intro m
    dsimp [fd]
    by_cases hml : m = l
    · subst hml; simpa using hd_amb
    · rw [Function.update_of_ne hml]; exact hf_m m
  have hfd_b : ∀ m x, ‖fd m x‖ ≤ 1 := by
    intro m x
    dsimp [fd]
    by_cases hml : m = l
    · subst hml; simpa using hd_b x
    · rw [Function.update_of_ne hml]; exact hf_b m x
  have hbox_norm_le : ∀ (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ),
      ‖twoStepBoxIntegral S (T l) d_map z_map d v h‖ ≤ 1 := by
    intro s v h
    unfold twoStepBoxIntegral
    calc
      ‖∫ w, (∏ ω : Fin (s + 1) → Bool, ∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool,
          conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
            (d (S.act (twoStepVertexShift (T l) d_map z_map v h ω τ ε) w))) ∂μ‖
        ≤ ∫ w, ‖∏ ω : Fin (s + 1) → Bool, ∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool,
            conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
              (d (S.act (twoStepVertexShift (T l) d_map z_map v h ω τ ε) w))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _w, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun w => ?_)
          dsimp only
          rw [norm_prod]
          refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
          rw [norm_prod]
          refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun τ _ => ?_
          rw [norm_prod]
          refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ε _ => ?_
          rw [norm_conjPow]
          exact hd_b _
      _ = 1 := by simp
  have hbox_good_zero : ∀ (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ),
      (∀ j : Fin (s + 1), v j ≠ 0) →
      (∀ t : Fin t₀, MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t) ≠ 0) →
      (∀ j : Fin L, h ⟨M₁ + 1 + j.1, by omega⟩ ≠ 0) →
      (∀ j : Fin L, MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j) ≠ 0) →
      twoStepBoxIntegral S (T l) d_map z_map d v h = 0 := by
    intro s v h hv hQd_nz hu_nz hQb_nz
    let ι := Fin (s + 1) ⊕ (Fin t₀ ⊕ Fin L)
    let ω_of : (ι → Bool) → Fin (s + 1) → Bool := fun ξ j => ξ (Sum.inl j)
    let τ_of : (ι → Bool) → Fin t₀ → Bool := fun ξ t => ξ (Sum.inr (Sum.inl t))
    let ε_of : (ι → Bool) → Fin L → Bool := fun ξ j => ξ (Sum.inr (Sum.inr j))
    have hshift_H : ∀ ξ : ι → Bool,
        twoStepVertexShift (T l) d_map z_map v h (ω_of ξ) (τ_of ξ) (ε_of ξ) ∈ H := by
      intro ξ
      unfold twoStepVertexShift
      rcases evalInt_orderedBitProd φ (fun t => d_map t h) (fun t => hd_mem_H t h) (τ_of ξ)
        with ⟨hm_d, _⟩
      rcases evalInt_orderedBitProd φ (fun j => z_map j h) (fun j => hz_mem_H j h) (ε_of ξ)
        with ⟨hm_z, _⟩
      exact Subgroup.mul_mem H (Subgroup.mul_mem H (Subgroup.zpow_mem H hTl_H _) hm_d) hm_z
    let g_shift : (ι → Bool) → H := fun ξ =>
      ⟨twoStepVertexShift (T l) d_map z_map v h (ω_of ξ) (τ_of ξ) (ε_of ξ), hshift_H ξ⟩
    let par : (ι → Bool) → ℕ := fun ξ =>
      bitWeight (ω_of ξ) + bitWeight (τ_of ξ) + bitWeight (ε_of ξ)
    let lam : ι → ℤ := Sum.elim
      (fun j => v j * evalInt φ ⟨T l, hTl_H⟩)
      (Sum.elim
        (fun t => evalInt φ ⟨d_map t h, hd_mem_H t h⟩)
        (fun j => h ⟨M₁ + 1 + j.1, by omega⟩ *
          evalInt φ ⟨b_map j (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) => h ⟨i.1, by omega⟩)),
            hb_mem_H j _⟩))
    have hlam : ∀ i : ι, lam i ≠ 0 := by
      rintro (j | (t | j))
      · dsimp [lam]; exact mul_ne_zero (hv j) hφ_Tl
      · dsimp [lam]
        intro h0
        apply hQd_nz t
        rw [hQd_eval t h, h0, Int.cast_zero]
      · dsimp [lam]
        refine mul_ne_zero (hu_nz j) fun h0 => ?_
        apply hQb_nz j
        rw [hQb_eval j h, h0, Int.cast_zero]
    have hsep : ∀ ξ : ι → Bool, evalInt φ (g_shift ξ) = ∑ i : ι, if ξ i then lam i else 0 := by
      intro ξ
      rcases evalInt_orderedBitProd φ (fun t => d_map t h) (fun t => hd_mem_H t h) (τ_of ξ)
        with ⟨hm_d, hev_d⟩
      rcases evalInt_orderedBitProd φ (fun j => z_map j h) (fun j => hz_mem_H j h) (ε_of ξ)
        with ⟨hm_z, hev_z⟩
      have hg_split : g_shift ξ =
          (⟨T l, hTl_H⟩ : H) ^ (bitDot (ω_of ξ) v) * ⟨_, hm_d⟩ * ⟨_, hm_z⟩ := by
        ext; rfl
      rw [hg_split, evalInt_mul, evalInt_mul, evalInt_zpow, hev_d, hev_z,
        Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
      congr 1
      · congr 1
        unfold bitDot
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [ω_of, lam]
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [ε_of, lam]
        split_ifs with hε
        · have hz_eq : (⟨z_map j h, hz_mem_H j h⟩ : H) =
              (⟨b_map j (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) => h ⟨i.1, by omega⟩)),
                hb_mem_H j _⟩ : H) ^ (h ⟨M₁ + 1 + j.1, by omega⟩) := by
            ext; exact (hz_struct j).2.1 h
          rw [hz_eq, evalInt_zpow]
        · rfl
    have hzero := separable_box_integral_zero S H φ fil m₀ d hd_m hd_b hd0
      g_shift par lam hlam hsep
    have heq : twoStepBoxIntegral S (T l) d_map z_map d v h =
        ∫ w, (∏ ξ : ι → Bool, conjPow (par ξ) (d (S.act (g_shift ξ).1 w))) ∂μ := by
      unfold twoStepBoxIntegral
      congr 1; ext w
      let F_p : ((Fin (s + 1) → Bool) × ((Fin t₀ → Bool) × (Fin L → Bool))) → ℂ := fun p =>
        conjPow (bitWeight p.1 + bitWeight p.2.1 + bitWeight p.2.2)
          (d (S.act (twoStepVertexShift (T l) d_map z_map v h p.1 p.2.1 p.2.2) w))
      let G_ξ : (ι → Bool) → ℂ := fun ξ =>
        conjPow (par ξ) (d (S.act (g_shift ξ).1 w))
      let e : (ι → Bool) ≃
          ((Fin (s + 1) → Bool) × ((Fin t₀ → Bool) × (Fin L → Bool))) :=
        { toFun := fun ξ => (ω_of ξ, (τ_of ξ, ε_of ξ))
          invFun := fun p => Sum.elim p.1 (Sum.elim p.2.1 p.2.2)
          left_inv := fun ξ => by ext (j | (t | j)) <;> simp [ω_of, τ_of, ε_of]
          right_inv := fun ⟨_, _, _⟩ => by simp [ω_of, τ_of, ε_of] }
      have h1 :
          (∏ ω : Fin (s + 1) → Bool, ∏ τ : Fin t₀ → Bool, ∏ ε : Fin L → Bool,
            F_p (ω, (τ, ε))) =
          ∏ ω : Fin (s + 1) → Bool, ∏ q_p : (Fin t₀ → Bool) × (Fin L → Bool),
            F_p (ω, q_p) :=
        Finset.prod_congr rfl fun ω _ =>
          (Fintype.prod_prod_type (fun q_p : (Fin t₀ → Bool) × (Fin L → Bool) => F_p (ω, q_p))).symm
      have h2 :
          (∏ ω : Fin (s + 1) → Bool, ∏ q_p : (Fin t₀ → Bool) × (Fin L → Bool), F_p (ω, q_p)) =
          ∏ p : (Fin (s + 1) → Bool) × ((Fin t₀ → Bool) × (Fin L → Bool)), F_p p :=
        (Fintype.prod_prod_type F_p).symm
      have h3 :
          (∏ p : (Fin (s + 1) → Bool) × ((Fin t₀ → Bool) × (Fin L → Bool)), F_p p) =
          ∏ ξ : ι → Bool, G_ξ ξ :=
        Fintype.prod_equiv e.symm F_p G_ξ (fun p => by
          have hω : ω_of (e.symm p) = p.1 := by ext j; rfl
          have hτ : τ_of (e.symm p) = p.2.1 := by ext t; rfl
          have hε : ε_of (e.symm p) = p.2.2 := by ext j; rfl
          dsimp only [F_p, G_ξ, par, g_shift]
          rw [hω, hτ, hε])
      exact (h1.trans h2).trans h3
    rw [heq, hzero]
  have havg_bound : ∀ (s N : ℕ), 2 ≤ N →
      avgSymBox N (fun v : Fin (s + 1) → ℤ =>
        avgSymBox N (fun h : Fin p → ℤ => ‖twoStepBoxIntegral S (T l) d_map z_map d v h‖)) ≤
      (C₀ + (s : ℝ) + 1) / (2 * (N : ℝ) - 1) := by
    intro s N hN2
    have hN1 : 1 ≤ N := by omega
    have hboole_nn : ∀ (P_b : Prop) [Decidable P_b], (0 : ℝ) ≤ if P_b then 1 else 0 := by
      intro P_b _; split_ifs <;> norm_num
    let bad_h : (Fin p → ℤ) → ℝ := fun h =>
      (∑ t : Fin t₀, if MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t) = 0 then (1 : ℝ) else 0) +
      (∑ j : Fin L, if h ⟨M₁ + 1 + j.1, by omega⟩ = 0 then (1 : ℝ) else 0) +
      (∑ j : Fin L, if MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j) = 0 then (1 : ℝ) else 0)
    have hbad_h_nn : ∀ h, 0 ≤ bad_h h := fun _ =>
      add_nonneg
        (add_nonneg (Finset.sum_nonneg fun _ _ => hboole_nn _)
          (Finset.sum_nonneg fun _ _ => hboole_nn _))
        (Finset.sum_nonneg fun _ _ => hboole_nn _)
    have hpt : ∀ (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ),
        ‖twoStepBoxIntegral S (T l) d_map z_map d v h‖ ≤
          (∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0) + bad_h h := by
      intro v h
      by_cases hv : ∀ j : Fin (s + 1), v j ≠ 0
      · by_cases hdt : ∀ t : Fin t₀, MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t) ≠ 0
        · by_cases huj : ∀ j : Fin L, h ⟨M₁ + 1 + j.1, by omega⟩ ≠ 0
          · by_cases hbj : ∀ j : Fin L, MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j) ≠ 0
            · rw [hbox_good_zero s v h hv hdt huj hbj, norm_zero]
              exact add_nonneg (Finset.sum_nonneg fun _ _ => hboole_nn _) (hbad_h_nn h)
            · push Not at hbj; rcases hbj with ⟨j₀, hj₀⟩
              refine (hbox_norm_le s v h).trans ?_
              have h1 : (1 : ℝ) ≤
                  ∑ j : Fin L,
                    if MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j) = 0 then (1 : ℝ) else 0 := by
                calc
                  (1 : ℝ) =
                      if MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j₀) = 0 then (1 : ℝ) else 0 := by
                    simp [hj₀]
                  _ ≤ _ := Finset.single_le_sum
                    (f := fun j : Fin L =>
                      if MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j) = 0 then (1 : ℝ) else 0)
                    (fun _ _ => hboole_nn _) (Finset.mem_univ j₀)
              have hsum_v : (0 : ℝ) ≤ ∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun _ _ => hboole_nn _
              have hs1 : (0 : ℝ) ≤ ∑ t : Fin t₀,
                  if MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t) = 0 then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun _ _ => hboole_nn _
              have hs2 : (0 : ℝ) ≤ ∑ j : Fin L,
                  if h ⟨M₁ + 1 + j.1, by omega⟩ = 0 then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun _ _ => hboole_nn _
              dsimp [bad_h]; linarith
          · push Not at huj; rcases huj with ⟨j₀, hj₀⟩
            refine (hbox_norm_le s v h).trans ?_
            have h1 : (1 : ℝ) ≤
                ∑ j : Fin L, if h ⟨M₁ + 1 + j.1, by omega⟩ = 0 then (1 : ℝ) else 0 := by
              calc
                (1 : ℝ) = if h ⟨M₁ + 1 + j₀.1, by omega⟩ = 0 then (1 : ℝ) else 0 := by simp [hj₀]
                _ ≤ _ := Finset.single_le_sum
                  (f := fun j : Fin L => if h ⟨M₁ + 1 + j.1, by omega⟩ = 0 then (1 : ℝ) else 0)
                  (fun _ _ => hboole_nn _) (Finset.mem_univ j₀)
            have hsum_v : (0 : ℝ) ≤ ∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => hboole_nn _
            have hs1 : (0 : ℝ) ≤ ∑ t : Fin t₀,
                if MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t) = 0 then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => hboole_nn _
            have hs3 : (0 : ℝ) ≤ ∑ j : Fin L,
                if MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j) = 0 then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => hboole_nn _
            dsimp [bad_h]; linarith
        · push Not at hdt; rcases hdt with ⟨t₀', ht₀'⟩
          refine (hbox_norm_le s v h).trans ?_
          have h1 : (1 : ℝ) ≤ ∑ t : Fin t₀,
              if MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t) = 0 then (1 : ℝ) else 0 := by
            calc
              (1 : ℝ) =
                  if MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t₀') = 0 then (1 : ℝ) else 0 := by
                simp [ht₀']
              _ ≤ _ := Finset.single_le_sum
                (f := fun t : Fin t₀ =>
                  if MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t) = 0 then (1 : ℝ) else 0)
                (fun _ _ => hboole_nn _) (Finset.mem_univ t₀')
          have hsum_v : (0 : ℝ) ≤ ∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => hboole_nn _
          have hs2 : (0 : ℝ) ≤ ∑ j : Fin L,
              if h ⟨M₁ + 1 + j.1, by omega⟩ = 0 then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => hboole_nn _
          have hs3 : (0 : ℝ) ≤ ∑ j : Fin L,
              if MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j) = 0 then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => hboole_nn _
          dsimp [bad_h]; linarith
      · push Not at hv; rcases hv with ⟨j₀, hj₀⟩
        refine (hbox_norm_le s v h).trans ?_
        have h1 : (1 : ℝ) ≤ ∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0 := by
          calc
            (1 : ℝ) = if v j₀ = 0 then (1 : ℝ) else 0 := by simp [hj₀]
            _ ≤ _ := Finset.single_le_sum
              (f := fun j : Fin (s + 1) => if v j = 0 then (1 : ℝ) else 0)
              (fun _ _ => hboole_nn _) (Finset.mem_univ j₀)
        linarith [hbad_h_nn h]
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hbad_avg : avgSymBox N bad_h ≤ C₀ / (2 * (N : ℝ) - 1) := by
      dsimp [bad_h]
      rw [avgSymBox_add, avgSymBox_add, avgSymBox_finset_sum, avgSymBox_finset_sum,
        avgSymBox_finset_sum]
      have h1 : (∑ t : Fin t₀, avgSymBox N (fun h : Fin p → ℤ =>
          if MvPolynomial.eval (fun i => (h i : ℚ)) (Qd t) = 0 then (1 : ℝ) else 0)) ≤
          ∑ _t : Fin t₀, (2 : ℝ) / (2 * (N : ℝ) - 1) := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine (avgSymBox_zero_locus_le h_smallval_a hp_pos hN1 (Qd t) (hQd_ne t)
          (hQd_ge1 t) (fun h => ⟨_, hQd_eval t h⟩)).trans ?_
        have hdeg2 : ((Qd t).totalDegree : ℝ) ≤ 2 := by exact_mod_cast hQd_le2 t
        exact div_le_div_of_nonneg_right hdeg2 h2N_pos.le
      have h2 : (∑ j : Fin L, avgSymBox N (fun h : Fin p → ℤ =>
          if h ⟨M₁ + 1 + j.1, by omega⟩ = 0 then (1 : ℝ) else 0)) ≤
          ∑ _j : Fin L, (1 : ℝ) / (2 * (N : ℝ) - 1) :=
        Finset.sum_le_sum fun j _ =>
          avgSymBox_coord_zero_le h_smallval_a hN1 ⟨M₁ + 1 + j.1, by omega⟩
      have h3 : (∑ j : Fin L, avgSymBox N (fun h : Fin p → ℤ =>
          if MvPolynomial.eval (fun i => (h i : ℚ)) (Qb j) = 0 then (1 : ℝ) else 0)) ≤
          ∑ _j : Fin L, (1 : ℝ) / (2 * (N : ℝ) - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (avgSymBox_zero_locus_le h_smallval_a hp_pos hN1 (Qb j) (hQb_ne j)
          (hQb_ge1 j) (fun h => ⟨_, hQb_eval j h⟩)).trans ?_
        have hdeg1 : ((Qb j).totalDegree : ℝ) ≤ 1 := by exact_mod_cast hQb_le1 j
        exact div_le_div_of_nonneg_right hdeg1 h2N_pos.le
      calc
        _ ≤ (∑ _t : Fin t₀, (2 : ℝ) / (2 * (N : ℝ) - 1)) +
              (∑ _j : Fin L, (1 : ℝ) / (2 * (N : ℝ) - 1)) +
              (∑ _j : Fin L, (1 : ℝ) / (2 * (N : ℝ) - 1)) :=
            add_le_add (add_le_add h1 h2) h3
        _ = C₀ / (2 * (N : ℝ) - 1) := by
            dsimp [C₀]
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    calc
      avgSymBox N (fun v : Fin (s + 1) → ℤ =>
          avgSymBox N (fun h : Fin p → ℤ => ‖twoStepBoxIntegral S (T l) d_map z_map d v h‖))
        ≤ avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            avgSymBox N (fun h : Fin p → ℤ =>
              (∑ j : Fin (s + 1), if v j = 0 then (1 : ℝ) else 0) + bad_h h)) :=
          avgSymBox_mono hN1 fun v => avgSymBox_mono hN1 fun h => hpt v h
      _ = (∑ j : Fin (s + 1), avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            if v j = 0 then (1 : ℝ) else 0)) + avgSymBox N bad_h := by
          simp_rw [avgSymBox_add, avgSymBox_const hN1]
          rw [avgSymBox_finset_sum]
      _ ≤ (∑ _j : Fin (s + 1), (1 : ℝ) / (2 * (N : ℝ) - 1)) + C₀ / (2 * (N : ℝ) - 1) :=
          add_le_add (Finset.sum_le_sum fun j _ => avgSymBox_coord_zero_le h_smallval_a hN1 j)
            hbad_avg
      _ = (C₀ + (s : ℝ) + 1) / (2 * (N : ℝ) - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  rcases hbounds X μ S fd hfd_m hfd_b with ⟨h_gow_bound, h_L2_bound⟩
  rw [hfd_l] at h_gow_bound h_L2_bound
  refine ⟨?_, ?_⟩
  · intro s N hN2
    have hN1 : 1 ≤ N := by omega
    refine (h_gow_bound s N hN1).trans ?_
    gcongr
    · exact avgSymBox_nonneg hN1 fun _ => avgSymBox_nonneg hN1 fun _ => norm_nonneg _
    · exact havg_bound s N hN2
  · intro w hw N hN2
    have hN1 : 1 ≤ N := by omega
    refine (h_L2_bound w hw N hN1).trans ?_
    have hsq_le : ∀ (v₁ : Fin 1 → ℤ) (h : Fin p → ℤ),
        ‖twoStepBoxIntegral S (T l) d_map z_map d v₁ h‖ ^ 2 ≤
          ‖twoStepBoxIntegral S (T l) d_map z_map d v₁ h‖ := by
      intro v₁ h
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (hbox_norm_le 0 v₁ h)
    have havg_sq : avgSymBox N (fun v₁ : Fin 1 → ℤ =>
        avgSymBox N (fun h : Fin p → ℤ =>
          ‖twoStepBoxIntegral S (T l) d_map z_map d v₁ h‖ ^ 2)) ≤
        (C₀ + 1) / (2 * (N : ℝ) - 1) := by
      calc
        avgSymBox N (fun v₁ : Fin 1 → ℤ =>
            avgSymBox N (fun h : Fin p → ℤ =>
              ‖twoStepBoxIntegral S (T l) d_map z_map d v₁ h‖ ^ 2))
          ≤ avgSymBox N (fun v₁ : Fin 1 → ℤ =>
              avgSymBox N (fun h : Fin p → ℤ =>
                ‖twoStepBoxIntegral S (T l) d_map z_map d v₁ h‖)) :=
            avgSymBox_mono hN1 fun v₁ => avgSymBox_mono hN1 fun h => hsq_le v₁ h
        _ ≤ (C₀ + (0 : ℕ) + 1) / (2 * (N : ℝ) - 1) := havg_bound 0 N hN2
        _ = (C₀ + 1) / (2 * (N : ℝ) - 1) := by norm_num
    gcongr
    exact avgSymBox_nonneg hN1 fun _ => avgSymBox_nonneg hN1 fun _ => sq_nonneg _

/-! ## Section 5: General `L¹` orbit-product transfer & Theorem 5(b) (Case I and Case II) -/

section PartB

/-- Every `d₀`-step nilsequence is uniformly bounded on `ℤ`. -/
lemma isNilsequence_bounded {d₀ : ℕ} {ψ : ℤ → ℂ} (hψ : IsNilsequence d₀ ψ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℤ, ‖ψ n‖ ≤ B := by
  rcases hψ 1 zero_lt_one with ⟨ψ₀, hbasic, hclose⟩
  have hbasic_bdd : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ n : ℤ, ‖ψ₀ n‖ ≤ B₀ := by
    unfold IsBasicNilsequence at hbasic
    split_ifs at hbasic with _hd0
    · rcases hbasic with ⟨c, hc⟩
      exact ⟨‖c‖, norm_nonneg c, fun n => by rw [hc n]⟩
    · rcases hbasic with ⟨N₀, _, _, _, Γ, _hcomp, _, g, x₀, F, _, hF⟩
      rcases (isCompact_univ.image F.continuous).isBounded.exists_pos_norm_le with ⟨C, hCpos, hC⟩
      refine ⟨C, hCpos.le, fun n => ?_⟩
      rw [hF n]
      exact hC _ ⟨_, Set.mem_univ _, rfl⟩
  rcases hbasic_bdd with ⟨B₀, hB₀, hψ₀⟩
  refine ⟨B₀ + 1, by linarith, fun n => ?_⟩
  calc
    ‖ψ n‖ = ‖(ψ n - ψ₀ n) + ψ₀ n‖ := by ring_nf
    _ ≤ ‖ψ n - ψ₀ n‖ + ‖ψ₀ n‖ := norm_add_le _ _
    _ ≤ 1 + B₀ := add_le_add (hclose n).le (hψ₀ n)
    _ = B₀ + 1 := by ring

/-- **General `L¹` orbit-product transfer theorem** (reused in both Theorem 5(b) Step 2 and
Corollary 6(a)): if `f_seq j` approximates `f l` in `L¹(X)` and each `Function.update f l (f_seq j)`
satisfies the three pointwise convergence conclusions of Theorem 5(b), then `f` itself satisfies
all three pointwise convergence conclusions. -/
theorem L1_approx_transfer_orbitProd
    (h_gowers_b : LemGowersBType)
    {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k : ℕ} (T : Fin k → G) (l : Fin k)
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (f_seq : ℕ → X → ℂ) (hf_seq_m : ∀ j, Measurable (f_seq j))
    (hf_seq_b : ∀ j, ∃ C : ℝ, ∀ x, ‖f_seq j x‖ ≤ C)
    (hL1 : Tendsto (fun j : ℕ => ∫ x, ‖f l x - f_seq j x‖ ∂μ) atTop (𝓝 0))
    (h_seq_gow : ∀ j : ℕ, ∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (orbitProd S T (Function.update f l (f_seq j)) x))
        atTop (𝓝 0))
    (h_seq_nil : HostKraNilsequenceCriterion → ∀ j : ℕ, ∀ᵐ x ∂μ,
      ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T (Function.update f l (f_seq j)) x))
          atTop (𝓝 0))
    (h_seq_wt : ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) → ∀ j : ℕ,
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
        (orbitProd S T (Function.update f l (f_seq j)) x)) atTop (𝓝 0)) :
    (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion →
      ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
    (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0)) := by
  have : IsProbabilityMeasure μ := S.isProb
  have hj_ex : ∀ r : ℕ, ∃ j : ℕ, ∫ x, ‖f l x - f_seq j x‖ ∂μ ≤ ((2 : ℝ)⁻¹) ^ r := by
    intro r
    have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ r := by positivity
    rcases eventually_atTop.mp ((Metric.tendsto_nhds.mp hL1) (((2 : ℝ)⁻¹) ^ r) hpos) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hdist := hN N (le_refl N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hdist
    exact hdist.le
  choose j_seq hj_rate using hj_ex
  let g_seq : ℕ → X → ℂ := fun r => f_seq (j_seq r)
  have hbirk := birkhoff_L1_transfer (S.mp (T l)) (hfm l) (hfb l)
    (fun r => hf_seq_m (j_seq r)) (fun r => hf_seq_b (j_seq r)) hj_rate
  choose C_f hC_f using hfb
  let B_m : Fin k → ℝ := fun m => max 1 (C_f m)
  let K_other : ℝ := ∏ m ∈ Finset.univ.erase l, B_m m
  let M_all : ℝ := ∏ m : Fin k, B_m m
  have hK_pos : 0 < K_other := Finset.prod_pos fun m _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_pos : 0 < M_all := Finset.prod_pos fun m _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have horbit_le : ∀ (x : X) (n : ℤ), ‖orbitProd S T f x n‖ ≤ M_all := by
    intro x n
    unfold orbitProd
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun m _ => (hC_f m _).trans (le_max_right _ _))
  have horbit_diff : ∀ (r : ℕ) (x : X) (n : ℤ),
      ‖orbitProd S T f x n - orbitProd S T (Function.update f l (g_seq r)) x n‖ ≤
        K_other * ‖f l (S.act ((T l) ^ n) x) - g_seq r (S.act ((T l) ^ n) x)‖ := by
    intro r x n
    unfold orbitProd
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l),
      ← Finset.prod_erase_mul _
        (fun m => Function.update f l (g_seq r) m (S.act ((T m) ^ n) x))
        (Finset.mem_univ l)]
    have herase_eq : (∏ m ∈ Finset.univ.erase l,
        Function.update f l (g_seq r) m (S.act ((T m) ^ n) x)) =
        ∏ m ∈ Finset.univ.erase l, f m (S.act ((T m) ^ n) x) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [herase_eq, Function.update_self, ← mul_sub, norm_mul]
    gcongr
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun m _ => (hC_f m _).trans (le_max_right _ _))
  have hweighted_transfer : ∀ {w : ℤ → ℂ} {Bw : ℝ} (_hBw : 0 < Bw) (_hw : ∀ n, ‖w n‖ ≤ Bw)
      {x : X} {c : ℕ → ℝ} (_hc0 : Tendsto c atTop (𝓝 0))
      (_hconv_err : ∀ r : ℕ, Tendsto
        (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖)
        atTop (𝓝 (c r)))
      (_hconv_r : ∀ r : ℕ, Tendsto
        (fun N : ℕ => weightedErgAvg N w (orbitProd S T (Function.update f l (g_seq r)) x))
        atTop (𝓝 0)),
      Tendsto (fun N : ℕ => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0) := by
    intro w Bw hBw hw x c hc0 hconv_err hconv_r
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcoeff_pos : 0 < Bw * K_other := mul_pos hBw hK_pos
    have hc_small : ∀ᶠ r in atTop, Bw * K_other * c r < ε / 3 := by
      have ht : Tendsto (fun r => Bw * K_other * c r) atTop (𝓝 0) := by
        simpa using hc0.const_mul (Bw * K_other)
      filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 3) (by positivity)] with r hr
      have : |Bw * K_other * c r| < ε / 3 := by simpa [Real.dist_eq] using hr
      linarith [(abs_lt.mp this).2]
    rcases hc_small.exists with ⟨r, hr⟩
    have herr_ev : ∀ᶠ (N : ℕ) in atTop,
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖ <
        c r + ε / (3 * (Bw * K_other)) := by
      filter_upwards [(Metric.tendsto_nhds.mp (hconv_err r))
        (ε / (3 * (Bw * K_other))) (by positivity)] with N hN
      have : |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖ - c r| <
          ε / (3 * (Bw * K_other)) := by simpa [Real.dist_eq] using hN
      linarith [(abs_lt.mp this).2]
    have hseq_ev : ∀ᶠ N in atTop,
        ‖weightedErgAvg N w (orbitProd S T (Function.update f l (g_seq r)) x)‖ < ε / 3 := by
      filter_upwards [(Metric.tendsto_nhds.mp (hconv_r r)) (ε / 3) (by positivity)] with N hN
      simpa [dist_eq_norm] using hN
    filter_upwards [eventually_ge_atTop 1, herr_ev, hseq_ev] with N _hN1 herrN hseqN
    rw [dist_eq_norm, sub_zero]
    have hdiff_avg :
        ‖weightedErgAvg N w (orbitProd S T f x) -
          weightedErgAvg N w (orbitProd S T (Function.update f l (g_seq r)) x)‖ ≤
        Bw * K_other *
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
            ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖) := by
      unfold weightedErgAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      simp_rw [← mul_sub]
      calc
        (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            w n * (orbitProd S T f x n -
              orbitProd S T (Function.update f l (g_seq r)) x n)‖
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖w n * (orbitProd S T f x n -
                orbitProd S T (Function.update f l (g_seq r)) x n)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              (Bw * (K_other *
                ‖f l (S.act ((T l) ^ n) x) - g_seq r (S.act ((T l) ^ n) x)‖)) := by
            gcongr with n _
            rw [norm_mul]
            exact mul_le_mul (hw n) (horbit_diff r x n) (norm_nonneg _) hBw.le
        _ = Bw * K_other *
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖f l (S.act ((T l) ^ n) x) - g_seq r (S.act ((T l) ^ n) x)‖) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ = Bw * K_other *
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
                ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖) := by
            congr 2
            exact sum_Icc_int_act_zpow S (T l)
              (fun y => ‖f l y - g_seq r y‖) N x
    have h1 : Bw * K_other *
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖) <
        Bw * K_other * (c r + ε / (3 * (Bw * K_other))) :=
      mul_lt_mul_of_pos_left herrN hcoeff_pos
    have h2 : Bw * K_other * (c r + ε / (3 * (Bw * K_other))) =
        Bw * K_other * c r + ε / 3 := by
      field_simp [hcoeff_pos.ne']
    calc
      ‖weightedErgAvg N w (orbitProd S T f x)‖
        = ‖(weightedErgAvg N w (orbitProd S T f x) -
            weightedErgAvg N w (orbitProd S T (Function.update f l (g_seq r)) x)) +
            weightedErgAvg N w (orbitProd S T (Function.update f l (g_seq r)) x)‖ := by
          ring_nf
      _ ≤ ‖weightedErgAvg N w (orbitProd S T f x) -
            weightedErgAvg N w (orbitProd S T (Function.update f l (g_seq r)) x)‖ +
          ‖weightedErgAvg N w (orbitProd S T (Function.update f l (g_seq r)) x)‖ :=
          norm_add_le _ _
      _ < (Bw * K_other * c r + ε / 3) + ε / 3 := by linarith
      _ < ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hbirk, ae_all_iff.mpr fun r => h_seq_gow (j_seq r)] with x hx hgow_r
    rcases hx with ⟨c, _hc_nn, hc0, hconv_err, _⟩
    intro q hq
    rw [Metric.tendsto_nhds]
    intro ε hε
    let P_exp : ℕ := 2 ^ q
    let C_top : ℝ := (2 : ℝ) ^ ((q : ℝ) / (P_exp : ℝ)) * M_all
    let C_err : ℝ := (P_exp : ℝ) * M_all ^ (P_exp - 1) * K_other
    have hC_top_pos : 0 < C_top := by dsimp [C_top]; positivity
    have hC_err_pos : 0 < C_err := by dsimp [C_err]; positivity
    have hc_small : ∀ᶠ r in atTop, C_err * c r < (ε ^ P_exp) / 3 := by
      have ht : Tendsto (fun r => C_err * c r) atTop (𝓝 0) := by
        simpa using hc0.const_mul C_err
      filter_upwards [(Metric.tendsto_nhds.mp ht) ((ε ^ P_exp) / 3) (by positivity)] with r hr
      have : |C_err * c r| < (ε ^ P_exp) / 3 := by simpa [Real.dist_eq] using hr
      linarith [(abs_lt.mp this).2]
    rcases hc_small.exists with ⟨r, hr⟩
    have herr_ev : ∀ᶠ (N : ℕ) in atTop,
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖ <
        c r + (ε ^ P_exp) / (3 * C_err) := by
      filter_upwards [(Metric.tendsto_nhds.mp (hconv_err r))
        ((ε ^ P_exp) / (3 * C_err)) (by positivity)] with N hN
      have : |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
          ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖ - c r| <
          (ε ^ P_exp) / (3 * C_err) := by simpa [Real.dist_eq] using hN
      linarith [(abs_lt.mp this).2]
    have hCtop_pow_pos : 0 < C_top ^ (P_exp - 1) := pow_pos hC_top_pos _
    have hgow_ev : ∀ᶠ N in atTop,
        gowersNorm q N (orbitProd S T (Function.update f l (g_seq r)) x) <
          (ε ^ P_exp) / (3 * C_top ^ (P_exp - 1)) := by
      filter_upwards [(Metric.tendsto_nhds.mp (hgow_r r q hq))
        ((ε ^ P_exp) / (3 * C_top ^ (P_exp - 1))) (by positivity)] with N hN
      have : |gowersNorm q N (orbitProd S T (Function.update f l (g_seq r)) x)| <
          (ε ^ P_exp) / (3 * C_top ^ (P_exp - 1)) := by simpa [Real.dist_eq] using hN
      linarith [(abs_lt.mp this).2]
    filter_upwards [eventually_ge_atTop 1, herr_ev, hgow_ev] with N hN1 herrN hgowN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg q N _)]
    rcases h_gowers_b hN1 hq hM_pos.le (orbitProd S T f x)
      (orbitProd S T (Function.update f l (g_seq r)) x)
      (fun n _ _ => horbit_le x n) with ⟨hub_a, hstab⟩
    have hpow_lt : (gowersNorm q N (orbitProd S T f x)) ^ P_exp < ε ^ P_exp := by
      have hterm1 :
          gowersNorm q N (orbitProd S T (Function.update f l (g_seq r)) x) *
            (gowersNorm q N (orbitProd S T f x)) ^ (P_exp - 1) ≤
          gowersNorm q N (orbitProd S T (Function.update f l (g_seq r)) x) *
            C_top ^ (P_exp - 1) := by
        gcongr
        · exact gowersNorm_nonneg _ _ _
        · exact gowersNorm_nonneg _ _ _
      have hterm1_lt :
          gowersNorm q N (orbitProd S T (Function.update f l (g_seq r)) x) *
            C_top ^ (P_exp - 1) < (ε ^ P_exp) / 3 := by
        calc
          _ < ((ε ^ P_exp) / (3 * C_top ^ (P_exp - 1))) * C_top ^ (P_exp - 1) :=
              mul_lt_mul_of_pos_right hgowN hCtop_pow_pos
          _ = (ε ^ P_exp) / 3 := by field_simp [hCtop_pow_pos.ne']
      have hterm2 :
          (P_exp : ℝ) * M_all ^ (P_exp - 1) *
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖orbitProd S T f x n -
                orbitProd S T (Function.update f l (g_seq r)) x n‖) ≤
          C_err *
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
              ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖) := by
        calc
          (P_exp : ℝ) * M_all ^ (P_exp - 1) *
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖orbitProd S T f x n -
                  orbitProd S T (Function.update f l (g_seq r)) x n‖)
            ≤ (P_exp : ℝ) * M_all ^ (P_exp - 1) *
                ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  (K_other * ‖f l (S.act ((T l) ^ n) x) -
                    g_seq r (S.act ((T l) ^ n) x)‖)) := by
              gcongr with n _
              exact horbit_diff r x n
          _ = C_err *
                ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ‖f l (S.act ((T l) ^ n) x) - g_seq r (S.act ((T l) ^ n) x)‖) := by
              dsimp [C_err]; rw [← Finset.mul_sum]; ring
          _ = C_err *
                ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
                  ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖) := by
              congr 2
              exact sum_Icc_int_act_zpow S (T l) (fun y => ‖f l y - g_seq r y‖) N x
      have hterm2_lt :
          C_err *
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
              ‖f l ((S.act (T l))^[n] x) - g_seq r ((S.act (T l))^[n] x)‖) <
          C_err * c r + (ε ^ P_exp) / 3 := by
        calc
          _ < C_err * (c r + (ε ^ P_exp) / (3 * C_err)) :=
              mul_lt_mul_of_pos_left herrN hC_err_pos
          _ = C_err * c r + (ε ^ P_exp) / 3 := by field_simp [hC_err_pos.ne']
      dsimp [P_exp] at hstab ⊢
      linarith
    exact lt_of_pow_lt_pow_left₀ P_exp hε.le hpow_lt
  · intro hHK
    filter_upwards [hbirk, ae_all_iff.mpr fun r => h_seq_nil hHK (j_seq r)] with x hx hnil_r
    rcases hx with ⟨c, _, hc0, hconv_err, _⟩
    intro d₀ ψ hψ
    rcases isNilsequence_bounded hψ with ⟨Bψ, hBψ_pos, hBψ⟩
    exact hweighted_transfer hBψ_pos hBψ hc0 hconv_err (fun r => hnil_r r d₀ ψ hψ)
  · intro w ⟨Bw0, hBw0⟩
    let Bw : ℝ := max 1 Bw0
    have hBw_pos : 0 < Bw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hw_b : ∀ n, ‖w n‖ ≤ Bw := fun n => (hBw0 n).trans (le_max_right _ _)
    filter_upwards [hbirk, ae_all_iff.mpr fun r => h_seq_wt w ⟨Bw0, hBw0⟩ (j_seq r)]
      with x hx hwt_r
    rcases hx with ⟨c, _, hc0, hconv_err, _⟩
    exact hweighted_transfer hBw_pos hw_b hc0 hconv_err hwt_r

/-- Lacunary interpolation for bounded Cesàro averages: if `‖u n‖ ≤ 1` for all `n` and
`(1 / ⌊ρ^j⌋) ∑_{n=1}^{⌊ρ^j⌋} u n → 0` for every rational `ρ ∈ (1, 2)`, then
`(1 / N) ∑_{n=1}^N u n → 0` as `N → ∞`. -/
private lemma tendsto_ergAvg_of_lacunary {u : ℤ → ℂ} (hu : ∀ n : ℤ, ‖u n‖ ≤ 1)
    (hlac : ∀ ρ : ℚ, 1 < ρ → ρ < 2 →
      Tendsto (fun j : ℕ => ((⌊(ρ : ℝ) ^ j⌋₊ : ℂ))⁻¹ *
        ∑ n ∈ Finset.Icc (1 : ℤ) (⌊(ρ : ℝ) ^ j⌋₊ : ℤ), u n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n)
      atTop (𝓝 0) := by
  have hinterp : ∀ {N M : ℕ}, 1 ≤ N → N ≤ M →
      ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n‖ ≤
        ((M : ℝ) / (N : ℝ)) *
          ‖((M : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), u n‖ +
        ((M - N : ℕ) : ℝ) / (N : ℝ) := by
    intro N M hN1 hNM
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (hN1.trans hNM)
    let SN : ℂ := ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n
    let SM : ℂ := ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), u n
    have hsub_set : Finset.Icc (1 : ℤ) (N : ℤ) ⊆ Finset.Icc (1 : ℤ) (M : ℤ) :=
      Finset.Icc_subset_Icc_right (by exact_mod_cast hNM)
    have hSM_split : SM = SN +
        ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ) \ Finset.Icc (1 : ℤ) (N : ℤ), u n := by
      dsimp [SM, SN]
      rw [← Finset.sum_sdiff hsub_set, add_comm]
    have hcard_sdiff : (Finset.Icc (1 : ℤ) (M : ℤ) \ Finset.Icc (1 : ℤ) (N : ℤ)).card =
        M - N := by
      rw [Finset.card_sdiff_of_subset hsub_set, Int.card_Icc, Int.card_Icc]
      omega
    have hSN_le : ‖SN‖ ≤ ‖SM‖ + ((M - N : ℕ) : ℝ) := by
      have hdiff : SN = SM -
          ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ) \ Finset.Icc (1 : ℤ) (N : ℤ), u n := by
        rw [hSM_split]; ring
      rw [hdiff]
      calc
        ‖SM - ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ) \ Finset.Icc (1 : ℤ) (N : ℤ), u n‖
          ≤ ‖SM‖ + ‖∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ) \ Finset.Icc (1 : ℤ) (N : ℤ), u n‖ :=
            norm_sub_le _ _
        _ ≤ ‖SM‖ + ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ) \ Finset.Icc (1 : ℤ) (N : ℤ), ‖u n‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ ‖SM‖ + ∑ _n ∈ Finset.Icc (1 : ℤ) (M : ℤ) \ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
            gcongr with n _; exact hu n
        _ = ‖SM‖ + ((M - N : ℕ) : ℝ) := by
            simp [Finset.sum_const, hcard_sdiff]
    change ‖((N : ℂ))⁻¹ * SN‖ ≤ ((M : ℝ) / (N : ℝ)) * ‖((M : ℂ))⁻¹ * SM‖ +
      ((M - N : ℕ) : ℝ) / (N : ℝ)
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    calc
      (N : ℝ)⁻¹ * ‖SN‖ ≤ (N : ℝ)⁻¹ * (‖SM‖ + ((M - N : ℕ) : ℝ)) := by gcongr
      _ = ((M : ℝ) / (N : ℝ)) * ((M : ℝ)⁻¹ * ‖SM‖) + ((M - N : ℕ) : ℝ) / (N : ℝ) := by
          field_simp [hNpos.ne', hMpos.ne']
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D : ℕ := Nat.ceil (4 / ε) + 2
  let ρ : ℚ := 1 + (1 : ℚ) / (D : ℚ)
  have hD_pos_q : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (by omega : 0 < D)
  have hρ_gt1 : (1 : ℚ) < ρ := by
    dsimp [ρ]
    linarith [div_pos (zero_lt_one' ℚ) hD_pos_q]
  have hρ_lt2 : ρ < 2 := by
    dsimp [ρ]
    have : (1 : ℚ) / (D : ℚ) < 1 := (div_lt_one hD_pos_q).mpr (by exact_mod_cast (by omega : 1 < D))
    linarith
  have hρ_sub : (ρ : ℝ) - 1 < ε / 4 := by
    have hD_gt : 4 / ε < (D : ℝ) := by
      have h1 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (4 / ε) : ℕ) : ℝ) < (D : ℝ) := by
        dsimp [D]; exact_mod_cast (by omega : Nat.ceil (4 / ε) < Nat.ceil (4 / ε) + 2)
      linarith
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h1 : (ρ : ℝ) - 1 = 1 / (D : ℝ) := by dsimp [ρ]; push_cast; ring
    rw [h1, div_lt_iff₀ hD_pos_r]
    have h2 : 4 < ε * (D : ℝ) := by
      have := (div_lt_iff₀ hε).mp hD_gt
      linarith
    linarith
  have hρ_gt1_r : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ_gt1
  have hρ_lt2_r : (ρ : ℝ) < 2 := by exact_mod_cast hρ_lt2
  have hpow_unbdd : Tendsto (fun j : ℕ => (ρ : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hρ_gt1_r
  rcases eventually_atTop.mp ((Metric.tendsto_nhds.mp (hlac ρ hρ_gt1 hρ_lt2))
    (ε / 12) (by positivity)) with ⟨J₀, hJ₀⟩
  have hN_thresh : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ (ρ : ℝ) ^ J₀ < (N : ℝ) ∧ (2 : ℝ) / (N : ℝ) < ε / 4 := by
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have h2 : ∀ᶠ N : ℕ in atTop, Nat.floor ((ρ : ℝ) ^ J₀) + 1 ≤ N :=
      eventually_ge_atTop _
    have h3 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) / (N : ℝ) < ε / 4 := by
      have ht : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_inv_mul] using
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 : ℝ))
      filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 4) (by positivity)] with N hN
      rw [Real.dist_eq, sub_zero] at hN
      linarith [(abs_lt.mp hN).2]
    filter_upwards [h1, h2, h3] with N hN1 hN2 hN3
    refine ⟨hN1, ?_, hN3⟩
    have : (ρ : ℝ) ^ J₀ < (Nat.floor ((ρ : ℝ) ^ J₀) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcast : ((Nat.floor ((ρ : ℝ) ^ J₀) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    push_cast at hcast
    linarith
  filter_upwards [hN_thresh] with N ⟨hN2, hNJ₀, h2N_eps⟩
  classical
  have hex_j : ∃ j : ℕ, N ≤ ⌊(ρ : ℝ) ^ j⌋₊ := by
    rcases (tendsto_atTop.mp hpow_unbdd ((N : ℝ) + 1)).exists with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have : (N : ℝ) ≤ (ρ : ℝ) ^ j := by linarith
    exact Nat.le_floor this
  let j := Nat.find hex_j
  have hj_spec : N ≤ ⌊(ρ : ℝ) ^ j⌋₊ := Nat.find_spec hex_j
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_spec
    simp at hj_spec
    omega
  have hj_prev : ⌊(ρ : ℝ) ^ (j - 1)⌋₊ < N := by
    by_contra hge
    push Not at hge
    exact Nat.find_min hex_j (Nat.sub_lt hj_pos zero_lt_one) hge
  have hj_ge_J₀ : J₀ ≤ j := by
    by_contra hlt
    have hle : (ρ : ℝ) ^ j ≤ (ρ : ℝ) ^ J₀ :=
      pow_le_pow_right₀ hρ_gt1_r.le (by omega)
    have hfl : (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) ≤ (ρ : ℝ) ^ j :=
      Nat.floor_le (by positivity)
    have hNle : (N : ℝ) ≤ (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) := by exact_mod_cast hj_spec
    linarith
  set M := ⌊(ρ : ℝ) ^ j⌋₊
  have hM_bound : (M : ℝ) < (ρ : ℝ) * ((N : ℝ) + 1) := by
    have h1 : (M : ℝ) ≤ (ρ : ℝ) ^ j := Nat.floor_le (by positivity)
    have h2 : (ρ : ℝ) ^ j = (ρ : ℝ) * (ρ : ℝ) ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj_pos, pow_succ, mul_comm]
    have h3 : (ρ : ℝ) ^ (j - 1) < (⌊(ρ : ℝ) ^ (j - 1)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h4 : (⌊(ρ : ℝ) ^ (j - 1)⌋₊ : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hj_prev
    have h5 : (ρ : ℝ) ^ (j - 1) < (N : ℝ) + 1 := by linarith
    nlinarith [hρ_gt1_r]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMN_ratio : (M : ℝ) / (N : ℝ) < 3 := by
    rw [div_lt_iff₀ hNpos]
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith [hM_bound, hρ_lt2_r]
  have hMN_diff : ((M - N : ℕ) : ℝ) / (N : ℝ) < ε / 2 := by
    rw [Nat.cast_sub hj_spec, div_lt_iff₀ hNpos]
    have h2N : (2 : ℝ) < (ε / 4) * (N : ℝ) := (div_lt_iff₀ hNpos).mp h2N_eps
    nlinarith [hM_bound, hρ_sub, hρ_lt2_r]
  have hM_small : ‖((M : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), u n‖ < ε / 12 := by
    simpa [M, dist_eq_norm] using hJ₀ j hj_ge_J₀
  rw [dist_eq_norm, sub_zero]
  have hN1 : 1 ≤ N := by omega
  calc
    ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), u n‖
      ≤ ((M : ℝ) / (N : ℝ)) *
          ‖((M : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), u n‖ +
        ((M - N : ℕ) : ℝ) / (N : ℝ) := hinterp hN1 hj_spec
    _ < 3 * (ε / 12) + ε / 2 := by
        have hmul : ((M : ℝ) / (N : ℝ)) *
            ‖((M : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), u n‖ ≤
            3 * (ε / 12) := by
          refine mul_le_mul hMN_ratio.le hM_small.le (norm_nonneg _) (by norm_num)
        linarith
    _ < ε := by linarith

/-- Summability along lacunary scales `N_j = ⌊ρ^j⌋` for `((C + 1) / (2 * N_j - 1)) ^ α` (`α > 0`, `ρ > 1`). -/
private lemma summable_lacunary_decay {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    {ρ : ℚ} (hρ1 : 1 < ρ) :
    Summable (fun j : ℕ =>
      if 2 ≤ ⌊(ρ : ℝ) ^ j⌋₊ then
        (C / (2 * (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) - 1)) ^ α
      else 0) := by
  have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hr_pos : 0 < (ρ : ℝ) ^ (-α) := Real.rpow_pos_of_pos hρ_pos (-α)
  have hr_lt1 : (ρ : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hρ_gt1 (neg_lt_zero.mpr hα)
  refine Summable.of_nonneg_of_le
    (fun j => by
      split_ifs with h2
      · have hfl : (2 : ℝ) ≤ (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) := by exact_mod_cast h2
        exact Real.rpow_nonneg (div_nonneg hC (by linarith)) α
      · exact le_rfl)
    (fun j => (?_ : _ ≤ C ^ α * ((ρ : ℝ) ^ (-α)) ^ j))
    ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (C ^ α))
  split_ifs with h2
  · have hfl_ge2 : (2 : ℝ) ≤ (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) := by exact_mod_cast h2
    have hpow_le : (ρ : ℝ) ^ j ≤ 2 * (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) - 1 := by
      have h1 : (ρ : ℝ) ^ j < (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hpow_pos : (0 : ℝ) < (ρ : ℝ) ^ j := pow_pos hρ_pos j
    have hden_pos : (0 : ℝ) < 2 * (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) - 1 := by linarith
    calc
      (C / (2 * (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) - 1)) ^ α
        ≤ (C / ((ρ : ℝ) ^ j)) ^ α := by
          refine Real.rpow_le_rpow (div_nonneg hC hden_pos.le) ?_ hα.le
          exact div_le_div_of_nonneg_left hC hpow_pos hpow_le
      _ = C ^ α * (((ρ : ℝ) ^ j)⁻¹) ^ α := by
          rw [div_eq_mul_inv, Real.mul_rpow hC (inv_nonneg.mpr hpow_pos.le)]
      _ = C ^ α * ((ρ : ℝ) ^ (-α)) ^ j := by
          congr 1
          rw [Real.inv_rpow hpow_pos.le, ← Real.rpow_neg hpow_pos.le,
            ← Real.rpow_natCast ((ρ : ℝ) ^ (-α)) j,
            ← Real.rpow_natCast (ρ : ℝ) j, ← Real.rpow_mul hρ_pos.le,
            ← Real.rpow_mul hρ_pos.le]
          congr 1; ring
  · exact mul_nonneg (Real.rpow_nonneg hC α) (pow_nonneg hr_pos.le j)

private lemma measurable_orbitProd {G : Type u} {X : Type v} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) {k : ℕ} (T : Fin k → G)
    {f : Fin k → X → ℂ} (hf : ∀ m, Measurable (f m)) (n : ℤ) :
    Measurable (fun x => orbitProd S T f x n) :=
  Finset.measurable_prod Finset.univ fun m _ => (hf m).comp (S.mp ((T m) ^ n)).measurable

private lemma measurable_weightedErgAvg_orbitProd {G : Type u} {X : Type v}
    [Group G] [MeasurableSpace X] {μ : Measure X} (S : MPSystem G X μ)
    {k : ℕ} (T : Fin k → G) {f : Fin k → X → ℂ} (hf : ∀ m, Measurable (f m))
    (w : ℤ → ℂ) (N : ℕ) :
    Measurable (fun x => weightedErgAvg N w (orbitProd S T f x)) :=
  measurable_const.mul (Finset.measurable_sum _ fun n _ =>
    measurable_const.mul (measurable_orbitProd S T hf n))

private lemma measurable_gowersNorm_orbitProd {G : Type u} {X : Type v}
    [Group G] [MeasurableSpace X] {μ : Measure X} (S : MPSystem G X μ)
    {k : ℕ} (T : Fin k → G) {f : Fin k → X → ℂ} (hf : ∀ m, Measurable (f m))
    (q N : ℕ) :
    Measurable (fun x => gowersNorm q N (orbitProd S T f x)) := by
  have hm_pow : Measurable (fun x => gowersPow q N (orbitProd S T f x)) := by
    unfold gowersPow gowersInner
    refine measurable_const.mul (Finset.measurable_sum _ fun n _ =>
      Finset.measurable_sum _ fun v _ => Finset.measurable_prod _ fun ω _ => ?_)
    unfold onInterval
    split_ifs
    · unfold conjPow
      split_ifs
      · exact measurable_orbitProd S T hf _
      · exact Complex.continuous_conj.measurable.comp (measurable_orbitProd S T hf _)
    · exact measurable_const
  unfold gowersNorm
  exact (measurable_const.max (Complex.continuous_re.measurable.comp hm_pow)).pow_const _

private lemma ae_tendsto_zero_of_summable_integral {X : Type v} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (u : ℕ → X → ℝ) (hu_m : ∀ j, Measurable (u j)) (hu_nn : ∀ j x, 0 ≤ u j x)
    (hu_int : ∀ j, Integrable (u j) μ)
    (hsum : Summable (fun j => ∫ x, u j x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 0) := by
  have htsum_m : Measurable (fun x => ∑' j : ℕ, ENNReal.ofReal (u j x)) := by
    have hsup : (fun x => ∑' j : ℕ, ENNReal.ofReal (u j x)) =
        fun x => ⨆ s : Finset ℕ, ∑ j ∈ s, ENNReal.ofReal (u j x) := by
      ext x; exact tsum_eq_iSup_sum
    rw [hsup]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun j _ => (hu_m j).ennreal_ofReal
  have hlint : ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (u j x)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun j => (hu_m j).ennreal_ofReal.aemeasurable]
    have hterm : ∀ j, ∫⁻ x, ENNReal.ofReal (u j x) ∂μ = ENNReal.ofReal (∫ x, u j x ∂μ) :=
      fun j => (ofReal_integral_eq_lintegral_ofReal (hu_int j)
        (Eventually.of_forall (hu_nn j))).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hu_nn j)) hsum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top htsum_m hlint.ne] with x hx
  have hsx : Summable (fun j => u j x) :=
    (ENNReal.summable_toReal hx.ne).congr fun j => ENNReal.toReal_ofReal (hu_nn j x)
  exact hsx.tendsto_atTop_zero

/-- Unified Part (b) engine for any `k`-tuple system whose `1`-bounded `φ`-martingale differences
at slot `l` satisfy quantitative Gowers `U^{s+1}` and uniformly weighted `L²` decay. -/
private theorem halfspace_part_b_general
    (h_gowers_b : LemGowersBType)
    (h_gowers_c : LemGowersCType)
    (h_gowers_d : LemGowersDType)
    {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ)
    {k : ℕ} (T : Fin k → G) (l : Fin k)
    (H : Subgroup G) (φ : IntHom H)
    (hTl_H : T l ∈ H) (hφ_Tl : evalInt φ ⟨T l, hTl_H⟩ ≠ 0)
    (fil : CovariantFiltration S H φ)
    (r₀ : ℕ) (C₀ : ℝ) (_hr₀ : 1 ≤ r₀) (hC₀ : 0 < C₀)
    (hpart_a : ∀ (m₀ : ℤ) (d : X → ℂ) (f' : Fin k → X → ℂ),
      Measurable[fil.F m₀] d → (∀ m, Measurable (f' m)) →
      (∀ x, ‖d x‖ ≤ 1) → (∀ m x, ‖f' m x‖ ≤ 1) →
      (μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) →
      let fd : Fin k → X → ℂ := Function.update f' l d
      (∀ (s N : ℕ), 2 ≤ N →
        ∫ x, (gowersNorm (s + 1) N (orbitProd S T fd x)) ^ (2 ^ (s + 1)) ∂μ ≤
          (2 : ℝ) ^ (s + 2) *
            ((C₀ + (s : ℝ) + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-(r₀ : ℤ)))) ∧
      (∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) → ∀ (N : ℕ), 2 ≤ N →
        ∫ x, ‖weightedErgAvg N w (orbitProd S T fd x)‖ ^ 2 ∂μ ≤
          2 * ((C₀ + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-((r₀ + 1 : ℕ) : ℤ)))))
    (f : Fin k → X → ℂ) (hflm : Measurable[fil.F_infty] (f l))
    (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl0 : μ[f l | fil.F_neg_infty] =ᵐ[μ] 0) :
    (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion →
      ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
    (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0)) := by
  have : IsProbabilityMeasure μ := S.isProb
  suffices hunit : ∀ (fu : Fin k → X → ℂ),
      Measurable[fil.F_infty] (fu l) → (∀ m, Measurable (fu m)) →
      (∀ m x, ‖fu m x‖ ≤ 1) → (μ[fu l | fil.F_neg_infty] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T fu x)) atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T fu x)) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T fu x)) atTop (𝓝 0)) by
    choose C_m hC_m using hfb
    let B_m : Fin k → ℝ := fun m => max 1 (C_m m)
    have hB_pos : ∀ m, 0 < B_m m := fun m => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let fu : Fin k → X → ℂ := fun m x => ((B_m m : ℂ))⁻¹ * f m x
    have hfu_l_m : Measurable[fil.F_infty] (fu l) := by
      let _ : MeasurableSpace X := fil.F_infty
      exact measurable_const.mul hflm
    have hfu_m : ∀ m, Measurable (fu m) := fun m => measurable_const.mul (hfm m)
    have hfu_b : ∀ m x, ‖fu m x‖ ≤ 1 := fun m x => by
      dsimp [fu]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB_pos m)]
      exact (inv_mul_le_one₀ (hB_pos m)).mpr ((hC_m m x).trans (le_max_right _ _))
    have hfu_0 : μ[fu l | fil.F_neg_infty] =ᵐ[μ] 0 := by
      have : fu l = ((B_m l : ℂ))⁻¹ • f l := rfl
      rw [this]
      refine (condExp_smul (((B_m l : ℂ))⁻¹) (f l) fil.F_neg_infty).trans ?_
      filter_upwards [hfl0] with x hx
      simp [hx]
    rcases hunit fu hfu_l_m hfu_m hfu_b hfu_0 with ⟨h1, h2, h3⟩
    let K : ℝ := ∏ m : Fin k, B_m m
    have hK_pos : 0 < K := Finset.prod_pos fun m _ => hB_pos m
    have hK_c : (K : ℂ) = ∏ m : Fin k, (B_m m : ℂ) := by
      dsimp [K]; push_cast; rfl
    have horbit_scale : ∀ x n, orbitProd S T f x n = (K : ℂ) * orbitProd S T fu x n := by
      intro x n
      unfold orbitProd
      dsimp [fu]
      rw [Finset.prod_mul_distrib, hK_c]
      have hprod_inv : (∏ m : Fin k, ((B_m m : ℂ))⁻¹) = ((∏ m : Fin k, (B_m m : ℂ)))⁻¹ := by
        rw [Finset.prod_inv_distrib]
      have hne : (∏ m : Fin k, (B_m m : ℂ)) ≠ 0 := by
        rw [← hK_c]
        exact Complex.ofReal_ne_zero.mpr hK_pos.ne'
      rw [hprod_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [h1] with x hx q hq
      have hfun : orbitProd S T f x = fun n => (K : ℂ) * orbitProd S T fu x n :=
        funext (horbit_scale x)
      simp_rw [hfun, gowersNorm_const_mul q _ hK_pos.le]
      simpa using (hx q hq).const_mul K
    · intro hHK
      filter_upwards [h2 hHK] with x hx d₀ ψ hψ
      have hw_scale : ∀ N, weightedErgAvg N ψ (orbitProd S T f x) =
          (K : ℂ) * weightedErgAvg N ψ (orbitProd S T fu x) := by
        intro N
        unfold weightedErgAvg
        simp_rw [horbit_scale x]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      simp_rw [hw_scale]
      simpa using (hx d₀ ψ hψ).const_mul (K : ℂ)
    · intro w hw
      filter_upwards [h3 w hw] with x hx
      have hw_scale : ∀ N, weightedErgAvg N w (orbitProd S T f x) =
          (K : ℂ) * weightedErgAvg N w (orbitProd S T fu x) := by
        intro N
        unfold weightedErgAvg
        simp_rw [horbit_scale x]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      simp_rw [hw_scale]
      simpa using hx.const_mul (K : ℂ)
  clear f hflm hfm hfb hfl0
  intro f hflm hfm hfb hfl0
  have hstep1_wt : ∀ (m₀ : ℤ) (d : X → ℂ) (f' : Fin k → X → ℂ),
      Measurable[fil.F m₀] d → (∀ m, Measurable (f' m)) →
      (∀ x, ‖d x‖ ≤ 1) → (∀ m x, ‖f' m x‖ ≤ 1) →
      (μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) →
      ∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) →
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
        (orbitProd S T (Function.update f' l d) x)) atTop (𝓝 0) := by
    intro m₀ d f' hd_m hf'_m hd_b hf'_b hd0 w hw
    let fd := Function.update f' l d
    have hfd_m : ∀ m, Measurable (fd m) := by
      intro m; dsimp [fd]
      by_cases hml : m = l
      · subst hml; simpa using hd_m.mono (fil.le_ambient m₀) le_rfl
      · rw [Function.update_of_ne hml]; exact hf'_m m
    have hfd_b : ∀ m x, ‖fd m x‖ ≤ 1 := by
      intro m x; dsimp [fd]
      by_cases hml : m = l
      · subst hml; simpa using hd_b x
      · rw [Function.update_of_ne hml]; exact hf'_b m x
    have h_L2 := (hpart_a m₀ d f' hd_m hf'_m hd_b hf'_b hd0).2 w hw
    have hlac_each : ∀ ρ : ℚ, 1 < ρ → ρ < 2 →
        ∀ᵐ x ∂μ, Tendsto (fun j : ℕ =>
          weightedErgAvg ⌊(ρ : ℝ) ^ j⌋₊ w (orbitProd S T fd x)) atTop (𝓝 0) := by
      intro ρ hρ1 _hρ2
      let u : ℕ → X → ℝ := fun j x =>
        if 2 ≤ ⌊(ρ : ℝ) ^ j⌋₊ then
          ‖weightedErgAvg ⌊(ρ : ℝ) ^ j⌋₊ w (orbitProd S T fd x)‖ ^ 2
        else 0
      have hu_m : ∀ j, Measurable (u j) := fun j => by
        dsimp [u]; split_ifs
        · exact (measurable_weightedErgAvg_orbitProd S T hfd_m w _).norm.pow_const 2
        · exact measurable_const
      have hu_nn : ∀ j x, 0 ≤ u j x := fun j x => by
        dsimp [u]; split_ifs <;> positivity
      have hu_b : ∀ j x, u j x ≤ 1 := fun j x => by
        dsimp [u]; split_ifs with h2
        · have hNpos : (0 : ℝ) < (⌊(ρ : ℝ) ^ j⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊(ρ : ℝ) ^ j⌋₊)
          have h1 : ‖weightedErgAvg ⌊(ρ : ℝ) ^ j⌋₊ w (orbitProd S T fd x)‖ ≤ 1 := by
            unfold weightedErgAvg
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            calc
              (⌊(ρ : ℝ) ^ j⌋₊ : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (⌊(ρ : ℝ) ^ j⌋₊ : ℤ),
                  w n * orbitProd S T fd x n‖
                ≤ (⌊(ρ : ℝ) ^ j⌋₊ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (⌊(ρ : ℝ) ^ j⌋₊ : ℤ),
                    ‖w n * orbitProd S T fd x n‖ := by
                  gcongr; exact norm_sum_le _ _
              _ ≤ (⌊(ρ : ℝ) ^ j⌋₊ : ℝ)⁻¹ *
                    ∑ _n ∈ Finset.Icc (1 : ℤ) (⌊(ρ : ℝ) ^ j⌋₊ : ℤ), (1 : ℝ) := by
                  gcongr with n _
                  rw [norm_mul]
                  refine mul_le_one_of_le_one (hw n) (norm_nonneg _) ?_
                  unfold orbitProd; rw [norm_prod]
                  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun m _ => hfd_b m _)
              _ = 1 := by
                  simp [Finset.sum_const, Int.card_Icc, hNpos.ne']
          nlinarith [norm_nonneg (weightedErgAvg ⌊(ρ : ℝ) ^ j⌋₊ w (orbitProd S T fd x))]
        · norm_num
      have hu_int : ∀ j, Integrable (u j) μ := fun j =>
        Integrable.of_bound (hu_m j).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn j x)]; exact hu_b j x)
      have hsum : Summable (fun j => ∫ x, u j x ∂μ) := by
        let α := (2 : ℝ) ^ (-((r₀ + 1 : ℕ) : ℤ))
        have hα : 0 < α := by positivity
        refine Summable.of_nonneg_of_le (fun j => integral_nonneg (hu_nn j))
          (fun j => ?_) ((summable_lacunary_decay (C := C₀ + 1) (by linarith) hα hρ1).mul_left 2)
        dsimp [u]
        split_ifs with h2
        · exact h_L2 ⌊(ρ : ℝ) ^ j⌋₊ h2
        · simp
      have hae0 := ae_tendsto_zero_of_summable_integral u hu_m hu_nn hu_int hsum
      have h2_ev : ∀ᶠ j : ℕ in atTop, 2 ≤ ⌊(ρ : ℝ) ^ j⌋₊ := by
        have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
        rcases (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hρ_gt1) 2).exists with ⟨J, hJ⟩
        filter_upwards [eventually_ge_atTop J] with j hj
        exact Nat.le_floor ((hJ.trans (pow_le_pow_right₀ hρ_gt1.le hj)))
      filter_upwards [hae0] with x hx
      have hsq0 : Tendsto (fun j =>
          ‖weightedErgAvg ⌊(ρ : ℝ) ^ j⌋₊ w (orbitProd S T fd x)‖ ^ 2) atTop (𝓝 0) := by
        refine hx.congr' ?_
        filter_upwards [h2_ev] with j hj
        simp only [u, hj, ↓reduceIte]
      have hnorm0 : Tendsto (fun j =>
          ‖weightedErgAvg ⌊(ρ : ℝ) ^ j⌋₊ w (orbitProd S T fd x)‖) atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun j => Real.sqrt_sq (norm_nonneg _)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hlac_all : ∀ᵐ x ∂μ, ∀ ρ : ℚ, 1 < ρ → ρ < 2 →
        Tendsto (fun j : ℕ =>
          weightedErgAvg ⌊(ρ : ℝ) ^ j⌋₊ w (orbitProd S T fd x)) atTop (𝓝 0) := by
      rw [ae_all_iff]
      intro ρ
      by_cases hρ : 1 < ρ ∧ ρ < 2
      · filter_upwards [hlac_each ρ hρ.1 hρ.2] with x hx _ _; exact hx
      · exact Eventually.of_forall fun _ h1 h2 => False.elim (hρ ⟨h1, h2⟩)
    filter_upwards [hlac_all] with x hx
    have h1_bdd : ∀ n : ℤ, ‖w n * orbitProd S T fd x n‖ ≤ 1 := fun n => by
      rw [norm_mul]
      refine mul_le_one_of_le_one (hw n) (norm_nonneg _) ?_
      unfold orbitProd; rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun m _ => hfd_b m _)
    exact tendsto_ergAvg_of_lacunary h1_bdd hx
  have hstep1_gow : ∀ (m₀ : ℤ) (d : X → ℂ),
      Measurable[fil.F m₀] d → (∀ x, ‖d x‖ ≤ 1) →
      (μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) →
      ∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T (Function.update f l d) x))
          atTop (𝓝 0) := by
    intro m₀ d hd_m hd_b hd0
    let fd := Function.update f l d
    have hfd_m : ∀ m, Measurable (fd m) := by
      intro m; dsimp [fd]
      by_cases hml : m = l
      · subst hml; simpa using hd_m.mono (fil.le_ambient m₀) le_rfl
      · rw [Function.update_of_ne hml]; exact hfm m
    have hfd_b : ∀ m x, ‖fd m x‖ ≤ 1 := by
      intro m x; dsimp [fd]
      by_cases hml : m = l
      · subst hml; simpa using hd_b x
      · rw [Function.update_of_ne hml]; exact hfb m x
    have h_gow_a := (hpart_a m₀ d f hd_m hfm hd_b hfb hd0).1
    have hq_each : ∀ q : ℕ, 1 ≤ q →
        ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm q N (orbitProd S T fd x)) atTop (𝓝 0) := by
      intro q hq
      let s := q - 1
      have hsq : s + 1 = q := Nat.sub_add_cancel hq
      have hlac_ρ : ∀ ρ : ℚ, 1 < ρ → ρ < 2 →
          ∀ᵐ x ∂μ, Tendsto (fun j : ℕ =>
            gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ (orbitProd S T fd x)) atTop (𝓝 0) := by
        intro ρ hρ1 _hρ2
        let u : ℕ → X → ℝ := fun j x =>
          if 2 ≤ ⌊(ρ : ℝ) ^ j⌋₊ then
            (gowersNorm (s + 1) ⌊(ρ : ℝ) ^ j⌋₊ (orbitProd S T fd x)) ^ (2 ^ (s + 1))
          else 0
        have hu_m : ∀ j, Measurable (u j) := fun j => by
          dsimp [u]; split_ifs
          · exact (measurable_gowersNorm_orbitProd S T hfd_m (s + 1) _).pow_const _
          · exact measurable_const
        have hu_nn : ∀ j x, 0 ≤ u j x := fun j x => by
          dsimp [u]; split_ifs
          · exact pow_nonneg (gowersNorm_nonneg _ _ _) _
          · norm_num
        have hu_b : ∀ j x, u j x ≤ (2 : ℝ) ^ (s + 1) := fun j x => by
          dsimp [u]; split_ifs with h2
          · have h1 : gowersNorm (s + 1) ⌊(ρ : ℝ) ^ j⌋₊ (orbitProd S T fd x) ≤
                (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) / ((2 ^ (s + 1) : ℕ) : ℝ)) * 1 := by
              refine (h_gowers_b (by omega) (by omega) zero_le_one _ (fun _ => 0) ?_).1
              intro n _ _
              unfold orbitProd; rw [norm_prod]
              exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun m _ => hfd_b m _)
            rw [mul_one] at h1
            calc
              (gowersNorm (s + 1) ⌊(ρ : ℝ) ^ j⌋₊ (orbitProd S T fd x)) ^ (2 ^ (s + 1))
                ≤ ((2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) / ((2 ^ (s + 1) : ℕ) : ℝ))) ^ (2 ^ (s + 1)) :=
                  pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) h1 _
              _ = (2 : ℝ) ^ (s + 1) := by
                  rw [← Real.rpow_natCast _ (2 ^ (s + 1)), ← Real.rpow_mul zero_le_two]
                  have hne : ((2 ^ (s + 1) : ℕ) : ℝ) ≠ 0 := by positivity
                  rw [div_mul_cancel₀ _ hne, Real.rpow_natCast]
          · positivity
        have hu_int : ∀ j, Integrable (u j) μ := fun j =>
          Integrable.of_bound (hu_m j).aestronglyMeasurable ((2 : ℝ) ^ (s + 1))
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn j x)]; exact hu_b j x)
        have hsum : Summable (fun j => ∫ x, u j x ∂μ) := by
          let α := (2 : ℝ) ^ (-(r₀ : ℤ))
          have hα : 0 < α := by positivity
          refine Summable.of_nonneg_of_le (fun j => integral_nonneg (hu_nn j))
            (fun j => ?_)
            ((summable_lacunary_decay (C := C₀ + (s : ℝ) + 1) (by positivity) hα hρ1).mul_left
              ((2 : ℝ) ^ (s + 2)))
          dsimp [u]
          split_ifs with h2
          · exact h_gow_a s ⌊(ρ : ℝ) ^ j⌋₊ h2
          · simp
        have hae0 := ae_tendsto_zero_of_summable_integral u hu_m hu_nn hu_int hsum
        have h2_ev : ∀ᶠ j : ℕ in atTop, 2 ≤ ⌊(ρ : ℝ) ^ j⌋₊ := by
          have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
          rcases (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hρ_gt1) 2).exists with ⟨J, hJ⟩
          filter_upwards [eventually_ge_atTop J] with j hj
          exact Nat.le_floor (hJ.trans (pow_le_pow_right₀ hρ_gt1.le hj))
        filter_upwards [hae0] with x hx
        have hpow0 : Tendsto (fun j =>
            (gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ (orbitProd S T fd x)) ^ (2 ^ q)) atTop (𝓝 0) := by
          rw [← hsq]
          refine hx.congr' ?_
          filter_upwards [h2_ev] with j hj
          simp only [u, hj, ↓reduceIte]
        have hroot := ((Real.continuous_rpow_const
          (q := (1 : ℝ) / ((2 ^ q : ℕ) : ℝ)) (by positivity)).tendsto 0).comp hpow0
        have h0_rpow : (0 : ℝ) ^ ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ)) = 0 :=
          Real.zero_rpow (by positivity)
        rw [h0_rpow] at hroot
        refine hroot.congr fun j => ?_
        dsimp [Function.comp]
        rw [← Real.rpow_natCast _ (2 ^ q), ← Real.rpow_mul (gowersNorm_nonneg _ _ _)]
        have hne : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_one_div_cancel hne, Real.rpow_one]
      have hlac_all : ∀ᵐ x ∂μ, ∀ ρ : ℚ, 1 < ρ → ρ < 2 →
          Tendsto (fun j : ℕ =>
            gowersNorm q ⌊(ρ : ℝ) ^ j⌋₊ (orbitProd S T fd x)) atTop (𝓝 0) := by
        rw [ae_all_iff]
        intro ρ
        by_cases hρ : 1 < ρ ∧ ρ < 2
        · filter_upwards [hlac_ρ ρ hρ.1 hρ.2] with x hx _ _; exact hx
        · exact Eventually.of_forall fun _ h1 h2 => False.elim (hρ ⟨h1, h2⟩)
      filter_upwards [hlac_all] with x hx
      have h1_bdd : ∀ n : ℤ, ‖orbitProd S T fd x n‖ ≤ 1 := fun n => by
        unfold orbitProd; rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun m _ => hfd_b m _)
      exact (h_gowers_c hq (orbitProd S T fd x) h1_bdd).2 hx
    rw [ae_all_iff]
    intro q
    by_cases hq : 1 ≤ q
    · filter_upwards [hq_each q hq] with x hx _; exact hx
    · exact Eventually.of_forall fun _ h => False.elim (hq h)
  have hstep1_nil : HostKraNilsequenceCriterion → ∀ (m₀ : ℤ) (d : X → ℂ),
      Measurable[fil.F m₀] d → (∀ x, ‖d x‖ ≤ 1) →
      (μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) →
      ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ
          (orbitProd S T (Function.update f l d) x)) atTop (𝓝 0) := by
    intro hHK m₀ d hd_m hd_b hd0
    let fd := Function.update f l d
    have hfd_m : ∀ m, Measurable (fd m) := by
      intro m; dsimp [fd]
      by_cases hml : m = l
      · subst hml; simpa using hd_m.mono (fil.le_ambient m₀) le_rfl
      · rw [Function.update_of_ne hml]; exact hfm m
    have hfd_b : ∀ m x, ‖fd m x‖ ≤ 1 := by
      intro m x; dsimp [fd]
      by_cases hml : m = l
      · subst hml; simpa using hd_b x
      · rw [Function.update_of_ne hml]; exact hfb m x
    have hcube_vanish : ∀ (q : ℕ), 1 ≤ q → ∀ (h : Fin q → ℕ), (∀ i, 1 ≤ h i) →
        ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
          ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ η : Fin q → Bool,
              conjPow (bitWeight η)
                (orbitProd S T fd x (n + bitDot η (fun i => (h i : ℤ)))))
          atTop (𝓝 0) := by
      intro q _hq h hh_pos
      let hZ : Fin q → ℤ := fun i => (h i : ℤ)
      let F_h : Fin k → X → ℂ := fun m y =>
        ∏ η : Fin q → Bool, conjPow (bitWeight η) (fd m (S.act ((T m) ^ (bitDot η hZ)) y))
      let D_h : X → ℂ := F_h l
      have hFh_m : ∀ m, Measurable (F_h m) := fun m =>
        Finset.measurable_prod _ fun η _ => by
          unfold conjPow; split_ifs
          · exact (hfd_m m).comp (S.mp _).measurable
          · exact Complex.continuous_conj.measurable.comp ((hfd_m m).comp (S.mp _).measurable)
      have hFh_b : ∀ m y, ‖F_h m y‖ ≤ 1 := fun m y => by
        dsimp [F_h]; rw [norm_prod]
        refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => ?_
        rw [norm_conjPow]; exact hfd_b m _
      let lam : Fin q → ℤ := fun i => (h i : ℤ) * evalInt φ ⟨T l, hTl_H⟩
      have hlam_nz : ∀ i : Fin q, lam i ≠ 0 := fun i =>
        mul_ne_zero (by exact_mod_cast (by have := hh_pos i; omega : h i ≠ 0)) hφ_Tl
      let η_star : Fin q → Bool := fun i => decide (0 < lam i)
      let M_h : ℤ := ∑ i : Fin q, if η_star i then lam i else 0
      let g_η : (Fin q → Bool) → H := fun η =>
        ⟨(T l) ^ (bitDot η hZ), Subgroup.zpow_mem H hTl_H _⟩
      have hsep_η : ∀ η : Fin q → Bool,
          evalInt φ (g_η η) = ∑ i : Fin q, if η i then lam i else 0 := by
        intro η
        have hsub : g_η η = (⟨T l, hTl_H⟩ : H) ^ (bitDot η hZ) := by ext; rfl
        rw [hsub, evalInt_zpow]
        unfold bitDot
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [lam, hZ]; split_ifs <;> simp
      have hDh_eq : D_h = fun y =>
          ∏ η : Fin q → Bool, conjPow (bitWeight η) (d (S.act (g_η η).1 y)) := by
        ext y; dsimp [D_h, F_h, fd]; simp [g_η]
      have hDh_ae_m : AEStronglyMeasurable[fil.F (m₀ + M_h)] D_h μ := by
        rw [hDh_eq]
        refine aestronglyMeasurable_prod_sub Finset.univ fun η _ => ?_
        have hle_M : evalInt φ (g_η η) ≤ M_h := by
          rw [hsep_η η]
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp [η_star]
          by_cases hpos : 0 < lam i
          · simp only [hpos, decide_true, ↓reduceIte]
            cases η i <;> simp [hpos.le]
          · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases η i <;> simp [not_lt.mp hpos]
        exact aestronglyMeasurable_conjPow_sub (bitWeight η)
          (CovariantFiltration.aestronglyMeasurable_act_complex fil (g_η η) (by linarith) hd_m)
      have hDh_cond0 : μ[D_h | fil.F (m₀ + M_h - 1)] =ᵐ[μ] 0 := by
        rw [hDh_eq]
        exact condExp_separable_box_eq_zero S H φ fil m₀ d hd_m hd_b hd0
          g_η bitWeight lam hlam_nz hsep_η
      rcases exists_measurable_le_one_ae_eq hDh_ae_m (hFh_b l) with
        ⟨Dh', hDh'_m, hDh'_b, hDh'_ae⟩
      have hDh'_cond0 : μ[Dh' | fil.F ((m₀ + M_h) - 1)] =ᵐ[μ] 0 :=
        (condExp_congr_ae hDh'_ae).trans hDh_cond0
      have hwt1 := hstep1_wt (m₀ + M_h) Dh' F_h hDh'_m hFh_m hDh'_b hFh_b hDh'_cond0
        (fun _ => 1) (fun _ => by simp)
      have horbit_ae : ∀ᵐ x ∂μ, ∀ n : ℤ,
          Dh' (S.act ((T l) ^ n) x) = D_h (S.act ((T l) ^ n) x) :=
        ae_all_iff.mpr fun n => (S.mp ((T l) ^ n)).quasiMeasurePreserving.ae_eq_comp hDh'_ae
      filter_upwards [hwt1, horbit_ae] with x hx hxeq
      refine hx.congr fun N => ?_
      unfold weightedErgAvg
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [one_mul]
      have hprod_eq : orbitProd S T (Function.update F_h l Dh') x n =
          orbitProd S T F_h x n := by
        unfold orbitProd
        refine Finset.prod_congr rfl fun m _ => ?_
        by_cases hml : m = l
        · subst hml; simpa [D_h] using hxeq n
        · rw [Function.update_of_ne hml]
      rw [hprod_eq]
      unfold orbitProd
      dsimp [F_h]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun η _ => ?_
      rw [conjPow_prod]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [add_comm n (bitDot η hZ), zpow_add, S.act_mul]
    have hcube_all : ∀ᵐ x ∂μ, ∀ (q : ℕ), 1 ≤ q → ∀ (h : Fin q → ℕ), (∀ i, 1 ≤ h i) →
        Tendsto (fun N : ℕ =>
          ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ η : Fin q → Bool,
              conjPow (bitWeight η)
                (orbitProd S T fd x (n + bitDot η (fun i => (h i : ℤ)))))
          atTop (𝓝 0) := by
      rw [ae_all_iff]; intro q
      by_cases hq : 1 ≤ q
      · have h1 : ∀ᵐ x ∂μ, ∀ (h : Fin q → ℕ), (∀ i, 1 ≤ h i) →
            Tendsto (fun N : ℕ =>
              ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ∏ η : Fin q → Bool,
                  conjPow (bitWeight η)
                    (orbitProd S T fd x (n + bitDot η (fun i => (h i : ℤ)))))
              atTop (𝓝 0) := by
          rw [ae_all_iff]; intro h
          by_cases hh : ∀ i, 1 ≤ h i
          · filter_upwards [hcube_vanish q hq h hh] with x hx _; exact hx
          · exact Eventually.of_forall fun _ h' => False.elim (hh h')
        filter_upwards [h1] with x hx _; exact hx
      · exact Eventually.of_forall fun _ h => False.elim (hq h)
    filter_upwards [hcube_all] with x hx d₀ ψ hψ
    have h1_bdd : ∀ n : ℤ, ‖orbitProd S T fd x n‖ ≤ 1 := fun n => by
      unfold orbitProd; rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun m _ => hfd_b m _)
    let q := d₀ + 1
    have hq1 : 1 ≤ q := Nat.le_add_left 1 d₀
    have hHK_cond : SatisfiesHKCondition q (orbitProd S T fd x) := by
      unfold SatisfiesHKCondition
      let a := orbitProd S T fd x
      let term : (Fin q → ℕ) → ℕ → ℝ := fun h N =>
        ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ η : Fin q → Bool,
            conjPow (bitWeight η) (a (n + bitDot η (fun i => (h i : ℤ))))‖
      have hterm_le1 : ∀ (h : Fin q → ℕ) (N : ℕ), 1 ≤ N → term h N ≤ 1 := by
        intro h N hN1
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        dsimp [term]
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc
          (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ η : Fin q → Bool,
                conjPow (bitWeight η) (a (n + bitDot η (fun i => (h i : ℤ))))‖
            ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖∏ η : Fin q → Bool,
                  conjPow (bitWeight η) (a (n + bitDot η (fun i => (h i : ℤ))))‖ := by
              gcongr; exact norm_sum_le _ _
          _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
              gcongr with n _
              rw [norm_prod]
              refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => ?_
              rw [norm_conjPow]; exact h1_bdd _
          _ = 1 := by simp [Finset.sum_const, Int.card_Icc, hNpos.ne']
      let seq_H : ℕ → ℝ := fun H_len =>
        limsup (fun N : ℕ => ((H_len : ℝ) ^ q)⁻¹ *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H_len), term h N) atTop
      have hseq_nn : ∀ H_len : ℕ, 1 ≤ H_len → 0 ≤ seq_H H_len := by
        intro H_len hH1
        dsimp [seq_H]
        refine le_limsup_of_frequently_le ?_ ?_
        · refine ((eventually_ge_atTop 1).frequently).mono fun N _ => ?_
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        · refine ⟨1, eventually_map.mpr ?_⟩
          filter_upwards [eventually_ge_atTop 1] with N hN1
          have hHpos : (0 : ℝ) < (H_len : ℝ) ^ q := by positivity
          calc
            ((H_len : ℝ) ^ q)⁻¹ *
                ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H_len), term h N
              ≤ ((H_len : ℝ) ^ q)⁻¹ *
                  ∑ _h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H_len), (1 : ℝ) := by
                gcongr with h _; exact hterm_le1 h N hN1
            _ = 1 := by
                simp [Finset.sum_const, Fintype.card_piFinset, hHpos.ne']
      have hseq_ub : ∀ H_len : ℕ, 1 ≤ H_len →
          seq_H H_len ≤ 1 - (1 - (H_len : ℝ)⁻¹) ^ q := by
        intro H_len hH1
        have hHpos : (0 : ℝ) < (H_len : ℝ) := by exact_mod_cast hH1
        have hHq_pos : (0 : ℝ) < (H_len : ℝ) ^ q := by positivity
        let AllBox := Fintype.piFinset (fun _ : Fin q => Finset.range H_len)
        let GoodBox := Fintype.piFinset (fun _ : Fin q => Finset.Ico 1 H_len)
        have hsub_box : GoodBox ⊆ AllBox := by
          intro h hh
          simp only [GoodBox, AllBox, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_range]
            at hh ⊢
          exact fun i => (hh i).2
        let BadBox := AllBox \ GoodBox
        have hbad_card : (BadBox.card : ℝ) / ((H_len : ℝ) ^ q) =
            1 - (1 - (H_len : ℝ)⁻¹) ^ q := by
          have hc1 : AllBox.card = H_len ^ q := by
            simp [AllBox, Fintype.card_piFinset]
          have hc2 : GoodBox.card = (H_len - 1) ^ q := by
            simp [GoodBox, Fintype.card_piFinset]
          have hle_c : GoodBox.card ≤ AllBox.card := Finset.card_le_card hsub_box
          have hc_diff : BadBox.card = H_len ^ q - (H_len - 1) ^ q := by
            dsimp [BadBox]
            rw [Finset.card_sdiff_of_subset hsub_box, hc1, hc2]
          rw [hc_diff, Nat.cast_sub (by rw [← hc1, ← hc2]; exact hle_c)]
          push_cast [Nat.cast_sub hH1]
          rw [sub_div, div_self hHq_pos.ne', ← div_pow]
          congr 2
          field_simp [hHpos.ne']
        have hgood_zero : Tendsto
            (fun N : ℕ => ((H_len : ℝ) ^ q)⁻¹ * ∑ h ∈ GoodBox, term h N)
            atTop (𝓝 0) := by
          have hsum0 : Tendsto (fun N : ℕ => ∑ h ∈ GoodBox, term h N) atTop (𝓝 0) := by
            refine tendsto_sum_finset GoodBox fun h hh => ?_
            have hh1 : ∀ i, 1 ≤ h i := fun i =>
              (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hh) i)).1
            exact tendsto_zero_iff_norm_tendsto_zero.mp (hx q hq1 h hh1)
          simpa using hsum0.const_mul (((H_len : ℝ) ^ q)⁻¹)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        dsimp [seq_H]
        have hcob : atTop.IsCoboundedUnder (· ≤ ·)
            (fun N : ℕ => ((H_len : ℝ) ^ q)⁻¹ * ∑ h ∈ AllBox, term h N) := by
          refine ⟨0, fun c hc => ?_⟩
          rcases (eventually_map.mp hc).exists with ⟨N, hN⟩
          exact le_trans (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hN
        refine limsup_le_of_le hcob ?_
        have hgood_ev : ∀ᶠ N in atTop, ((H_len : ℝ) ^ q)⁻¹ * ∑ h ∈ GoodBox, term h N < ε := by
          filter_upwards [(Metric.tendsto_nhds.mp hgood_zero) ε hε] with N hN
          have : |((H_len : ℝ) ^ q)⁻¹ * ∑ h ∈ GoodBox, term h N| < ε := by
            simpa [Real.dist_eq] using hN
          linarith [(abs_lt.mp this).2]
        filter_upwards [eventually_ge_atTop 1, hgood_ev] with N hN1 hgoodN
        have hsplit : ∑ h ∈ AllBox, term h N =
            (∑ h ∈ GoodBox, term h N) + ∑ h ∈ BadBox, term h N := by
          dsimp [BadBox]; rw [← Finset.sum_sdiff hsub_box, add_comm]
        rw [hsplit, mul_add]
        have hbad_le : ((H_len : ℝ) ^ q)⁻¹ * ∑ h ∈ BadBox, term h N ≤
            1 - (1 - (H_len : ℝ)⁻¹) ^ q := by
          calc
            ((H_len : ℝ) ^ q)⁻¹ * ∑ h ∈ BadBox, term h N
              ≤ ((H_len : ℝ) ^ q)⁻¹ * ∑ _h ∈ BadBox, (1 : ℝ) := by
                gcongr with h _; exact hterm_le1 h N hN1
            _ = (BadBox.card : ℝ) / ((H_len : ℝ) ^ q) := by
                simp [Finset.sum_const, div_eq_inv_mul]
            _ = 1 - (1 - (H_len : ℝ)⁻¹) ^ q := hbad_card
        linarith
      have hub_tendsto : Tendsto (fun H_len : ℕ => 1 - (1 - (H_len : ℝ)⁻¹) ^ q)
          atTop (𝓝 0) := by
        have hinv0 : Tendsto (fun H_len : ℕ => (H_len : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun H_len : ℕ => (1 - (H_len : ℝ)⁻¹) ^ q) atTop (𝓝 ((1 - 0) ^ q)) :=
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).pow q)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      exact squeeze_zero' (by filter_upwards [eventually_ge_atTop 1] with H_len h; exact hseq_nn H_len h)
        (by filter_upwards [eventually_ge_atTop 1] with H_len h; exact hseq_ub H_len h)
        hub_tendsto
    exact h_gowers_d hHK hq1 (orbitProd S T fd x) h1_bdd hHK_cond ψ (by simpa [q] using hψ)
  let g_cond : ℤ → X → ℂ := fun m x => clampUnitDisk (μ[f l | fil.F m] x)
  have hg_cond_m : ∀ m : ℤ, Measurable[fil.F m] (g_cond m) := fun m =>
    measurable_comp_clamp_sub (fil.F m)
      (measurable_of_stronglyMeasurable_complex_sub (fil.F m)
        (stronglyMeasurable_condExp (m := fil.F m) (μ := μ) (f := f l)))
  have hg_cond_b : ∀ (m : ℤ) (x : X), ‖g_cond m x‖ ≤ 1 :=
    fun _m _x => norm_clampUnitDisk_le_one _
  have hg_cond_ae : ∀ m : ℤ, g_cond m =ᵐ[μ] μ[f l | fil.F m] := by
    intro m
    have hae_le1 : ∀ᵐ x ∂μ, ‖μ[f l | fil.F m] x‖ ≤ 1 :=
      ae_bdd_norm_condExp_of_ae_bdd_norm (Eventually.of_forall (hfb l))
    filter_upwards [hae_le1] with x hx
    exact clampUnitDisk_eq_self hx
  let d_half : ℤ → X → ℂ := fun m x => (2 : ℂ)⁻¹ * (g_cond m x - g_cond (m - 1) x)
  have hd_half_m : ∀ m : ℤ, Measurable[fil.F m] (d_half m) := by
    intro m
    have hm1 : Measurable[fil.F m] (g_cond (m - 1)) :=
      (hg_cond_m (m - 1)).mono (fil.mono (by omega)) le_rfl
    let _ : MeasurableSpace X := fil.F m
    exact measurable_const.mul ((hg_cond_m m).sub hm1)
  have hd_half_b : ∀ (m : ℤ) (x : X), ‖d_half m x‖ ≤ 1 := fun m x => by
    dsimp [d_half]
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    have : ‖g_cond m x - g_cond (m - 1) x‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hg_cond_b m x, hg_cond_b (m - 1) x])
    linarith
  have hd_half_0 : ∀ m : ℤ, μ[d_half m | fil.F (m - 1)] =ᵐ[μ] 0 := by
    intro m
    have hae_eq : d_half m =ᵐ[μ]
        ((2 : ℂ)⁻¹) • (μ[f l | fil.F m] - μ[f l | fil.F (m - 1)]) := by
      filter_upwards [hg_cond_ae m, hg_cond_ae (m - 1)] with x hx1 hx2
      dsimp [d_half]; rw [hx1, hx2]
    refine (condExp_congr_ae hae_eq).trans ?_
    refine (condExp_smul ((2 : ℂ)⁻¹) _ (fil.F (m - 1))).trans ?_
    have hsub := condExp_sub
      (integrable_condExp (μ := μ) (m := fil.F m) (f := f l))
      (integrable_condExp (μ := μ) (m := fil.F (m - 1)) (f := f l)) (fil.F (m - 1))
    have htow : μ[μ[f l | fil.F m] | fil.F (m - 1)] =ᵐ[μ] μ[f l | fil.F (m - 1)] :=
      condExp_condExp_of_le (fil.mono (by omega)) (fil.le_ambient m)
    have hidem : μ[μ[f l | fil.F (m - 1)] | fil.F (m - 1)] = μ[f l | fil.F (m - 1)] :=
      condExp_of_stronglyMeasurable (fil.le_ambient (m - 1))
        (stronglyMeasurable_condExp (m := fil.F (m - 1)) (μ := μ) (f := f l))
        (integrable_condExp (μ := μ) (m := fil.F (m - 1)) (f := f l))
    filter_upwards [hsub, htow] with x hx1 hx2
    simp [hx1, hx2, hidem]
  let f_approx : ℕ → X → ℂ := fun M x => g_cond (M : ℤ) x - g_cond (-(M : ℤ)) x
  have hf_approx_m : ∀ M : ℕ, Measurable (f_approx M) := fun M =>
    ((hg_cond_m (M : ℤ)).mono (fil.le_ambient _) le_rfl).sub
      ((hg_cond_m (-(M : ℤ))).mono (fil.le_ambient _) le_rfl)
  have hf_approx_b : ∀ M : ℕ, ∃ C : ℝ, ∀ x, ‖f_approx M x‖ ≤ C := fun M =>
    ⟨2, fun x => (norm_sub_le _ _).trans
      (by linarith [hg_cond_b (M : ℤ) x, hg_cond_b (-(M : ℤ)) x])⟩
  have hf_approx_tele : ∀ (M : ℕ) (x : X),
      f_approx M x = ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), (2 : ℂ) * d_half m x := by
    intro M x
    have hterm : ∀ m : ℤ, (2 : ℂ) * d_half m x = g_cond m x - g_cond (m - 1) x := by
      intro m; dsimp [d_half]
      rw [← mul_assoc]; norm_num
    simp_rw [hterm]
    have hbij : ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), (g_cond m x - g_cond (m - 1) x) =
        ∑ r ∈ Finset.range (2 * M),
          (g_cond (-(M : ℤ) + ((r + 1 : ℕ) : ℤ)) x - g_cond (-(M : ℤ) + (r : ℤ)) x) := by
      refine Finset.sum_bij (fun m _ => (m + (M : ℤ) - 1).toNat) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb; omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨-(M : ℤ) + (r : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have h1 : -(M : ℤ) + (((m + (M : ℤ) - 1).toNat + 1 : ℕ) : ℤ) = m := by omega
        have h2 : -(M : ℤ) + (((m + (M : ℤ) - 1).toNat : ℕ) : ℤ) = m - 1 := by omega
        rw [h1, h2]
    rw [hbij, Finset.sum_range_sub (fun r : ℕ => g_cond (-(M : ℤ) + (r : ℤ)) x) (2 * M)]
    have htop : -(M : ℤ) + ((2 * M : ℕ) : ℤ) = (M : ℤ) := by push_cast; ring
    have hbot : -(M : ℤ) + ((0 : ℕ) : ℤ) = -(M : ℤ) := by simp
    rw [htop, hbot]
  have horbit_tele : ∀ (M : ℕ) (x : X) (n : ℤ),
      orbitProd S T (Function.update f l (f_approx M)) x n =
        ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ),
          (2 : ℂ) * orbitProd S T (Function.update f l (d_half m)) x n := by
    intro M x n
    unfold orbitProd
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), Function.update_self,
      hf_approx_tele M _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.prod_erase_mul _
      (fun idx => Function.update f l (d_half m) idx (S.act ((T idx) ^ n) x))
      (Finset.mem_univ l), Function.update_self]
    have herase : (∏ idx ∈ Finset.univ.erase l,
        Function.update f l (f_approx M) idx (S.act ((T idx) ^ n) x)) =
        ∏ idx ∈ Finset.univ.erase l,
          Function.update f l (d_half m) idx (S.act ((T idx) ^ n) x) := by
      refine Finset.prod_congr rfl fun idx hidx => ?_
      have hne := Finset.ne_of_mem_erase hidx
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    rw [herase]; ring
  have hL1_approx : Tendsto (fun M : ℕ => ∫ x, ‖f l x - f_approx M x‖ ∂μ) atTop (𝓝 0) := by
    have hup := tendsto_condExp_L1_upward (μ := μ) fil.F fil.le_ambient fil.mono hflm ⟨1, hfb l⟩
    have hdown := tendsto_condExp_L1_downward (μ := μ) fil.F fil.le_ambient fil.mono (hfm l) ⟨1, hfb l⟩
    refine squeeze_zero (fun M => integral_nonneg fun _ => norm_nonneg _) (fun M => ?_)
      (by simpa using hup.add hdown)
    have hbound : ∀ᵐ x ∂μ, ‖f l x - f_approx M x‖ ≤
        ‖μ[f l | fil.F (M : ℤ)] x - f l x‖ +
        ‖μ[f l | fil.F (-(M : ℤ))] x - μ[f l | ⨅ m : ℤ, fil.F m] x‖ := by
      filter_upwards [hg_cond_ae (M : ℤ), hg_cond_ae (-(M : ℤ)), hfl0] with x hx1 hx2 hx0
      dsimp [f_approx]
      rw [hx1, hx2]
      have h0 : μ[f l | ⨅ m : ℤ, fil.F m] x = 0 := hx0
      rw [h0, sub_zero]
      have hsplit : f l x - (μ[f l | fil.F (M : ℤ)] x - μ[f l | fil.F (-(M : ℤ))] x) =
          -(μ[f l | fil.F (M : ℤ)] x - f l x) + μ[f l | fil.F (-(M : ℤ))] x := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    have hfl_int : Integrable (f l) μ :=
      Integrable.of_bound (hfm l).aestronglyMeasurable 1 (Eventually.of_forall (hfb l))
    have hfapp_int : Integrable (f_approx M) μ :=
      Integrable.of_bound (hf_approx_m M).aestronglyMeasurable 2
        (Eventually.of_forall fun x => (norm_sub_le _ _).trans
          (by linarith [hg_cond_b (M : ℤ) x, hg_cond_b (-(M : ℤ)) x]))
    have hint1 : Integrable (fun x => ‖μ[f l | fil.F (M : ℤ)] x - f l x‖) μ :=
      ((integrable_condExp (μ := μ) (m := fil.F (M : ℤ)) (f := f l)).sub hfl_int).norm
    have hint2 : Integrable (fun x =>
        ‖μ[f l | fil.F (-(M : ℤ))] x - μ[f l | ⨅ m : ℤ, fil.F m] x‖) μ :=
      ((integrable_condExp (μ := μ) (m := fil.F (-(M : ℤ))) (f := f l)).sub
        (integrable_condExp (μ := μ) (m := ⨅ m : ℤ, fil.F m) (f := f l))).norm
    calc
      ∫ x, ‖f l x - f_approx M x‖ ∂μ
        ≤ ∫ x, (‖μ[f l | fil.F (M : ℤ)] x - f l x‖ +
            ‖μ[f l | fil.F (-(M : ℤ))] x - μ[f l | ⨅ m : ℤ, fil.F m] x‖) ∂μ :=
          integral_mono_ae (hfl_int.sub hfapp_int).norm (hint1.add hint2) hbound
      _ = (∫ x, ‖μ[f l | fil.F (M : ℤ)] x - f l x‖ ∂μ) +
            ∫ x, ‖μ[f l | fil.F (-(M : ℤ))] x - μ[f l | ⨅ m : ℤ, fil.F m] x‖ ∂μ :=
          integral_add hint1 hint2
  have h_approx_gow : ∀ M : ℕ, ∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N => gowersNorm q N (orbitProd S T (Function.update f l (f_approx M)) x))
        atTop (𝓝 0) := by
    intro M
    let I := Finset.Icc (-(M : ℤ) + 1) (M : ℤ)
    have hall : ∀ᵐ x ∂μ, ∀ m ∈ I, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T (Function.update f l (d_half m)) x))
          atTop (𝓝 0) := by
      rw [ae_all_iff]; intro m
      by_cases hmI : m ∈ I
      · filter_upwards [hstep1_gow m (d_half m) (hd_half_m m) (hd_half_b m) (hd_half_0 m)]
          with x hx _; exact hx
      · exact Eventually.of_forall fun _ h => False.elim (hmI h)
    filter_upwards [hall] with x hx q hq
    have hsum0 : Tendsto
        (fun N : ℕ => ∑ m ∈ I, 2 * gowersNorm q N (orbitProd S T (Function.update f l (d_half m)) x))
        atTop (𝓝 0) := by
      refine tendsto_sum_finset I fun m hm => ?_
      simpa using (hx m hm q hq).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonneg q N _) ?_ hsum0
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hfun : orbitProd S T (Function.update f l (f_approx M)) x =
        fun n => ∑ m ∈ I, (2 : ℂ) * orbitProd S T (Function.update f l (d_half m)) x n :=
      funext (horbit_tele M x)
    rw [hfun]
    calc
      gowersNorm q N (fun n => ∑ m ∈ I, (2 : ℂ) * orbitProd S T (Function.update f l (d_half m)) x n)
        ≤ ∑ m ∈ I, gowersNorm q N
            (fun n => ((2 : ℝ) : ℂ) * orbitProd S T (Function.update f l (d_half m)) x n) := by
          simpa using gowersNorm_finset_sum_le I hq hN1
            (fun m n => (2 : ℂ) * orbitProd S T (Function.update f l (d_half m)) x n)
      _ = ∑ m ∈ I, 2 * gowersNorm q N (orbitProd S T (Function.update f l (d_half m)) x) := by
          refine Finset.sum_congr rfl fun m _ => gowersNorm_const_mul q N zero_le_two _
  have h_approx_nil : HostKraNilsequenceCriterion → ∀ M : ℕ, ∀ᵐ x ∂μ,
      ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ
          (orbitProd S T (Function.update f l (f_approx M)) x)) atTop (𝓝 0) := by
    intro hHK M
    let I := Finset.Icc (-(M : ℤ) + 1) (M : ℤ)
    have hall : ∀ᵐ x ∂μ, ∀ m ∈ I, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ
          (orbitProd S T (Function.update f l (d_half m)) x)) atTop (𝓝 0) := by
      rw [ae_all_iff]; intro m
      by_cases hmI : m ∈ I
      · filter_upwards [hstep1_nil hHK m (d_half m) (hd_half_m m) (hd_half_b m) (hd_half_0 m)]
          with x hx _; exact hx
      · exact Eventually.of_forall fun _ h => False.elim (hmI h)
    filter_upwards [hall] with x hx d₀ ψ hψ
    have hlin : ∀ N : ℕ, weightedErgAvg N ψ
        (orbitProd S T (Function.update f l (f_approx M)) x) =
        ∑ m ∈ I, (2 : ℂ) * weightedErgAvg N ψ
          (orbitProd S T (Function.update f l (d_half m)) x) := by
      intro N
      unfold weightedErgAvg
      simp_rw [horbit_tele M x, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hlin]
    refine tendsto_sum_finset I fun m hm => ?_
    simpa using (hx m hm d₀ ψ hψ).const_mul (2 : ℂ)
  have h_approx_wt : ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) → ∀ M : ℕ,
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
        (orbitProd S T (Function.update f l (f_approx M)) x)) atTop (𝓝 0) := by
    intro w ⟨Bw0, hBw0⟩ M
    let Bw : ℝ := max 1 Bw0
    have hBw_pos : 0 < Bw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let wn : ℤ → ℂ := fun n => ((Bw : ℂ))⁻¹ * w n
    have hwn_b : ∀ n : ℤ, ‖wn n‖ ≤ 1 := fun n => by
      dsimp [wn]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBw_pos]
      exact (inv_mul_le_one₀ hBw_pos).mpr ((hBw0 n).trans (le_max_right _ _))
    let I := Finset.Icc (-(M : ℤ) + 1) (M : ℤ)
    have hall : ∀ᵐ x ∂μ, ∀ m ∈ I,
        Tendsto (fun N => weightedErgAvg N wn
          (orbitProd S T (Function.update f l (d_half m)) x)) atTop (𝓝 0) := by
      rw [ae_all_iff]; intro m
      by_cases hmI : m ∈ I
      · filter_upwards [hstep1_wt m (d_half m) f (hd_half_m m) hfm (hd_half_b m) hfb
          (hd_half_0 m) wn hwn_b] with x hx _; exact hx
      · exact Eventually.of_forall fun _ h => False.elim (hmI h)
    filter_upwards [hall] with x hx
    have hlin : ∀ N : ℕ, weightedErgAvg N w
        (orbitProd S T (Function.update f l (f_approx M)) x) =
        ∑ m ∈ I, (2 * (Bw : ℂ)) * weightedErgAvg N wn
          (orbitProd S T (Function.update f l (d_half m)) x) := by
      intro N
      unfold weightedErgAvg
      have hw_eq : ∀ n, w n = (Bw : ℂ) * wn n := fun n => by
        dsimp [wn]; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hBw_pos.ne'), one_mul]
      simp_rw [hw_eq, horbit_tele M x, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hlin]
    refine tendsto_sum_finset I fun m hm => ?_
    simpa using (hx m hm).const_mul (2 * (Bw : ℂ))
  exact L1_approx_transfer_orbitProd h_gowers_b S T l f hfm (fun m => ⟨1, hfb m⟩)
    f_approx hf_approx_m hf_approx_b hL1_approx h_approx_gow h_approx_nil h_approx_wt

/-- **Theorem 5(b) (Case I)** (`thm_halfspace_b_caseI_of`):
Pointwise Gowers uniformity for all `q ≥ 1`, simultaneous nilsequence vanishing (given `[HK]`),
and fixed-weight a.e. vanishing for `f₁ ∈ L^∞(ℱ_∞)` with `𝔼[f₁ | ℱ_{-∞}] = 0`. -/
theorem thm_halfspace_b_caseI_of
    (h_engel_a : ThmEngelAType.{u, v})
    (h_engel_b : ThmEngelBType.{u, v})
    (h_gowers_b : LemGowersBType)
    (h_gowers_c : LemGowersCType)
    (h_gowers_d : LemGowersDType)
    (h_smallval_a : LemSmallValAType)
    (h_malcev_b_engel : LemMalcevBEngelType.{u})
    {c : ℕ} {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X}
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
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) := by
  rcases thm_halfspace_a_caseI_of h_engel_a h_engel_b h_smallval_a h_malcev_b_engel
    hG U V hU hUV φ hφ with ⟨C₀, hC₀, hpart_a_I⟩
  have hr_pos : 1 ≤ engelLength c U V := by
    rcases hφ with ⟨_, h₀, hh₀⟩
    by_contra hlt
    have hr0 : engelLength c U V = 0 := by omega
    have heq : h₀ = (fun _ => 0) := by ext ⟨i, hi⟩; omega
    rw [heq] at hh₀
    have hy0 : (⟨terminalEngelShift c U V (fun _ => 0),
        Subgroup.subset_closure (Or.inr ⟨fun _ => 0, rfl⟩)⟩ : subgroupH_UV c U V) = 1 := by
      ext; exact terminalEngelShift_zero c U V
    rw [hy0, evalInt_one] at hh₀
    exact hh₀ rfl
  let T : Fin 2 → G := ![U, V]
  let f : Fin 2 → X → ℂ := ![f₁, f₂]
  have horbit_eq : ∀ (g₁ g₂ : X → ℂ) (x : X),
      orbitProd S T (![g₁, g₂]) x = fun n => g₁ (S.act (U ^ n) x) * g₂ (S.act (V ^ n) x) := by
    intro g₁ g₂ x
    ext n
    simp [orbitProd, Fin.prod_univ_two, T]
  have hf₁_amb : Measurable f₁ := hf₁m.mono (iSup_le fil.le_ambient) le_rfl
  have hgen := halfspace_part_b_general h_gowers_b h_gowers_c h_gowers_d S T 0
    (subgroupH_UV c U V) φ (Subgroup.subset_closure (Or.inl rfl)) hφ.1 fil
    (engelLength c U V) C₀ hr_pos hC₀
    (fun m₀ d f' hd_m hf'_m hd_b hf'_b hd0 => by
      have hupd : Function.update f' 0 d = ![d, f' 1] := by
        ext i; fin_cases i <;> simp
      rw [hupd]
      simp_rw [horbit_eq]
      exact hpart_a_I X μ S fil m₀ d (f' 1) hd_m (hf'_m 1) hd_b (hf'_b 1) hd0)
    f (by simpa [f] using hf₁m)
    (fun m => by
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
      · simpa [f] using hf₁_amb
      · simpa [f] using hf₂m)
    (fun m => by
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
      · simpa [f] using hf₁b
      · simpa [f] using hf₂b)
    (by simpa [f] using hf₁0)
  simpa only [f, horbit_eq] using hgen

/-- **Theorem 5(b) (Case II)** (`thm_halfspace_b_caseII_of`):
Pointwise Gowers uniformity, simultaneous nilsequence vanishing (given `[HK]`), and fixed-weight
a.e. vanishing for `2`-step `k`-tuples. -/
theorem thm_halfspace_b_caseII_of
    (h_2step : Thm2StepType.{u, v})
    (h_gowers_b : LemGowersBType)
    (h_gowers_c : LemGowersCType)
    (h_gowers_d : LemGowersDType)
    (h_smallval_a : LemSmallValAType)
    {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] {μ : Measure X}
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
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0)) := by
  rcases thm_halfspace_a_caseII_of h_2step h_smallval_a hG hk T hT l hTl H hH φ hφ with
    ⟨r₀, C₀, hr₀, hC₀, hpart_a_II⟩
  rcases hφ.1 with ⟨hTl_H, hφ_Tl⟩
  exact halfspace_part_b_general h_gowers_b h_gowers_c h_gowers_d S T l H φ hTl_H hφ_Tl
    fil r₀ C₀ hr₀ hC₀ (hpart_a_II X μ S fil) f hflm hfm hfb hfl0

end PartB

end NilpotentGowers.Proofs.HalfSpace
