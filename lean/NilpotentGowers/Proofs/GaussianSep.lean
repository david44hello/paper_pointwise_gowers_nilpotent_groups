-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs
public import NilpotentGowers.Witnesses
public import NilpotentGowers.Proofs.Solenoid
public import NilpotentGowers.Proofs.GaussianSepRiesz
public import NilpotentGowers.Proofs.GaussianSepSzego

@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open NilpotentGowers.Proofs.Solenoid
open NilpotentGowers.Proofs.GaussianSepRiesz
open NilpotentGowers.Proofs.GaussianSepSzego
open scoped BigOperators ENNReal NNReal

namespace NilpotentGowers.Proofs.GaussianSep

/-! ## Section 1: Shannon entropy subadditivity and `Z`-box entropy of coordinate-grid partitions -/

/-- `H(P | Q) ≤ H(P)` for finite measurable partitions `P, Q`. -/
private lemma discCondEntropy_le_shannonEntropy {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsProbabilityMeasure μ]
    (P : X → α) (Q : X → β)
    (hP : ∀ a : α, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b : β, MeasurableSet (Q ⁻¹' {b})) :
    discCondEntropy μ P Q ≤ shannonEntropy μ P := by
  have h1 := Solenoid.discCondEntropy_prod_right_le μ P Q (fun _ : X => ()) hP hQ
    (fun _ => by simp)
  have hlhs : discCondEntropy μ P (fun x => (Q x, ())) = discCondEntropy μ P Q := by
    unfold discCondEntropy
    rw [shannonEntropy_eq_of_equiv μ (fun x => (P x, (Q x, ()))) (fun x => (P x, Q x))
          (measurableSet_prod_singleton hP (measurableSet_prod_singleton hQ (fun _ => by simp)))
          (measurableSet_prod_singleton hP hQ)
          ((Equiv.refl α).prodCongr (Equiv.prodPUnit β)) (fun _ => rfl),
        shannonEntropy_eq_of_equiv μ (fun x => (Q x, ())) Q
          (measurableSet_prod_singleton hQ (fun _ => by simp)) hQ
          (Equiv.prodPUnit β) (fun _ => rfl)]
  have hrhs : discCondEntropy μ P (fun _ : X => ()) = shannonEntropy μ P := by
    unfold discCondEntropy
    have hunit : shannonEntropy μ (fun _ : X => ()) = 0 := by
      unfold shannonEntropy
      have : ∀ u : Unit, ((fun _ : X => ()) ⁻¹' {u}) = Set.univ := fun u => by ext x; simp
      simp [this, Real.negMulLog_one]
    rw [shannonEntropy_eq_of_equiv μ (fun x => (P x, ())) P
          (measurableSet_prod_singleton hP (fun _ => by simp)) hP
          (Equiv.prodPUnit α) (fun _ => rfl),
        hunit, sub_zero]
  linarith

/-- Pair subadditivity `H(P, Q) ≤ H(P) + H(Q)`. -/
private lemma shannonEntropy_pair_le {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsProbabilityMeasure μ]
    (P : X → α) (Q : X → β)
    (hP : ∀ a : α, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b : β, MeasurableSet (Q ⁻¹' {b})) :
    shannonEntropy μ (fun x => (P x, Q x)) ≤ shannonEntropy μ P + shannonEntropy μ Q := by
  have h := discCondEntropy_le_shannonEntropy μ P Q hP hQ
  unfold discCondEntropy at h
  linarith

/-- Finite dependent-product subadditivity `H(x ↦ (u ↦ P u x)) ≤ ∑ u ∈ F, H(P u)`. -/
private lemma shannonEntropy_pi_le {X α : Type*} [MeasurableSpace X] [DecidableEq α]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Finset α) (ι : α → Type*) [∀ a, Fintype (ι a)]
    (P : (a : α) → X → ι a) (hP : ∀ a (v : ι a), MeasurableSet ((P a) ⁻¹' {v})) :
    shannonEntropy μ (fun x (u : F) => P u.1 x) ≤ ∑ u : F, shannonEntropy μ (P u.1) := by
  induction F using Finset.induction_on with
  | empty =>
    have h0 : shannonEntropy μ (fun x (u : (∅ : Finset α)) => P u.1 x) = 0 := by
      unfold shannonEntropy
      have h1 : ∀ f : ((u : ↥(∅ : Finset α)) → ι u.1),
          ((fun x (u : (∅ : Finset α)) => P u.1 x) ⁻¹' {f}) = Set.univ := fun f => by
        ext x; simp [Subsingleton.elim _ f]
      simp [h1, Real.negMulLog_one]
    rw [h0]; simp
  | @insert a s has ih =>
    let ev : ((u : ↥(insert a s)) → ι u.1) ≃ ι a × ((u : ↥s) → ι u.1) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun u => f ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
        invFun := fun pr u =>
          if h : u.1 = a then Eq.mp (congrArg ι h.symm) pr.1
          else pr.2 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
        left_inv := fun f => by
          funext ⟨u, hu⟩; dsimp only
          by_cases hua : u = a
          · subst hua; simp
          · simp [hua]
        right_inv := fun ⟨v, g⟩ => by
          ext
          · simp
          · rename_i u
            have hne : u.1 ≠ a := fun h => has (h ▸ u.2)
            simp [hne] }
    have hm_pi : ∀ (t : Finset α) (f : (u : t) → ι u.1),
        MeasurableSet ((fun x (u : t) => P u.1 x) ⁻¹' {f}) := fun t f => by
      have hset : (fun x (u : t) => P u.1 x) ⁻¹' {f} = ⋂ u : t, (P u.1) ⁻¹' {f u} := by
        ext x; simp [funext_iff]
      rw [hset]; exact MeasurableSet.iInter fun u => hP u.1 (f u)
    have heq := shannonEntropy_eq_of_equiv μ
      (fun x (u : ↥(insert a s)) => P u.1 x)
      (fun x => (P a x, fun u : ↥s => P u.1 x))
      (hm_pi (insert a s))
      (measurableSet_prod_singleton (hP a) (hm_pi s))
      ev (fun _ => rfl)
    rw [heq]
    have hpair := shannonEntropy_pair_le μ (P a) (fun x (u : ↥s) => P u.1 x) (hP a) (hm_pi s)
    have hsum_ins : (∑ u : ↥(insert a s), shannonEntropy μ (P u.1)) =
        shannonEntropy μ (P a) + ∑ u : ↥s, shannonEntropy μ (P u.1) := by
      rw [Finset.sum_coe_sort (insert a s) (fun u => shannonEntropy μ (P u)),
        Finset.sum_insert has, Finset.sum_coe_sort s (fun u => shannonEntropy μ (P u))]
    rw [hsum_ins]
    linarith [ih]

/-- Standard `Z`-interval `{Z^0, Z^1, ..., Z^{L-1}}` in `Heisenberg3`. -/
def Zbox (L : ℕ) : Finset Heisenberg3 :=
  (Finset.range L).image (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ))

theorem Zbox_card (L : ℕ) : (Zbox L).card = L := by
  have hinj : Function.Injective (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ)) := by
    intro c₁ c₂ h
    dsimp only at h
    rw [Solenoid.heisenberg3_Z_zpow, Solenoid.heisenberg3_Z_zpow] at h
    have hc : (c₁ : ℤ) = (c₂ : ℤ) := congrArg Heisenberg3.c h
    exact_mod_cast hc
  unfold Zbox
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma shannonEntropy_nonneg' {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X → ι) :
    0 ≤ shannonEntropy μ p := by
  unfold shannonEntropy
  refine Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
  have hle : μ (p ⁻¹' {a}) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hle).trans_eq ENNReal.toReal_one

set_option maxHeartbeats 600000 in
/-- For any finite coordinate-grid interval partition `gridPart`, its `Z`-entropy rate tends to `0`. -/
theorem tendsto_Zbox_gridPart_zero
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))))
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (F : Finset Heisenberg3) (n : F → ℕ) (q : (u : F) → ℝ → Fin (n u))
    (hq : ∀ u : F, Measurable (q u) ∧ ∀ i : Fin (n u), ((q u) ⁻¹' {i}).OrdConnected) :
    Tendsto (fun L : ℕ => ((Zbox L).card : ℝ)⁻¹ *
      shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y (u : F) => q u (y u.1))))
      atTop (𝓝 0) := by
  have := GS.isProb
  -- Single-coordinate `Tendsto ... atTop (𝓝 0)` from `folnerPartitionEntropy = 0`.
  have hcoord : ∀ u : F, Tendsto (fun L : ℕ => ((Zbox L).card : ℝ)⁻¹ *
      shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1))))
      atTop (𝓝 0) := by
    intro u
    have h0 := folnerPartitionEntropy_Z_coord_interval_eq_zero hsing hsym hreal GS u.1 (q u)
      (hq u).1 (hq u).2
    have hnn : ∀ L : ℕ, 0 ≤ ((Zbox L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1))) := fun L =>
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (shannonEntropy_nonneg' μ_φ _)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim_eq : limsup (fun L : ℕ => ((Zbox L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1)))) atTop = 0 := by
      have h0' : folnerPartitionEntropy GS.toMPSystem Zbox (fun y => q u (y u.1)) = 0 := h0
      unfold folnerPartitionEntropy at h0'
      refine (limsup_congr (Eventually.of_forall fun L => ?_)).trans h0'
      exact congrArg (((Zbox L).card : ℝ)⁻¹ * ·) (Solenoid.shannonEntropy_fintype_congr _ _ _ _)
    have hlim_lt : limsup (fun L : ℕ => ((Zbox L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1)))) atTop < ε := by
      linarith
    have hbd : IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => ((Zbox L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1)))) := by
      have hn_pos : 0 < n u := by
        by_contra h0n
        have hn0 : n u = 0 := by omega
        have : IsEmpty (Heisenberg3 → ℝ) := ⟨fun y => Fin.elim0 (hn0 ▸ q u (y u.1))⟩
        have h1 : μ_φ Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr this, measure_empty]
        exact zero_ne_one (h1.symm.trans measure_univ)
      have : Nonempty (Fin (n u)) := ⟨⟨0, hn_pos⟩⟩
      refine ⟨Real.log (n u), eventually_atTop.mpr ⟨1, fun L hL => ?_⟩⟩
      change ((Zbox L).card : ℝ)⁻¹ * shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1))) ≤ Real.log (n u)
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hlog := Solenoid.shannonEntropy_le_log_card μ_φ
        (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1)))
        (fun a => (measurable_joinOver GS.toMPSystem (Zbox L) ((hq u).1.comp (measurable_pi_apply u.1)))
          (measurableSet_singleton a))
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Zbox_card L, Nat.cast_pow, Real.log_pow] at hlog
      rw [Zbox_card L]
      calc ((L : ℝ))⁻¹ * _ ≤ ((L : ℝ))⁻¹ * ((L : ℝ) * Real.log (n u)) :=
            mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hL_pos.le)
        _ = Real.log (n u) := inv_mul_cancel_left₀ hL_pos.ne' _
    have hev := eventually_lt_of_limsup_lt hlim_lt hbd
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev
    refine ⟨L₀, fun L hL => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn L)]
    exact hL₀ L hL
  -- Subadditivity across `u ∈ F`
  have hsub : ∀ L : ℕ,
      ((Zbox L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y (u : F) => q u (y u.1))) ≤
      ∑ u : F, ((Zbox L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1))) := by
    intro L
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    let swap : (↥(Zbox L) → (u : F) → Fin (n u)) ≃ ((u : F) → ↥(Zbox L) → Fin (n u)) :=
      { toFun := fun f u g => f g u
        invFun := fun f g u => f u g
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hm_grid : Measurable (fun y : Heisenberg3 → ℝ => fun u : F => q u (y u.1)) :=
      measurable_pi_iff.mpr fun u => (hq u).1.comp (measurable_pi_apply u.1)
    have hsw : shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y (u : F) => q u (y u.1))) =
        shannonEntropy μ_φ (fun y (u : F) => joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1)) y) :=
      shannonEntropy_eq_of_equiv μ_φ _ _
        (fun a => (measurable_joinOver GS.toMPSystem (Zbox L) hm_grid) (measurableSet_singleton a))
        (fun b => (measurable_pi_iff.mpr fun u =>
          measurable_joinOver GS.toMPSystem (Zbox L) ((hq u).1.comp (measurable_pi_apply u.1)))
          (measurableSet_singleton b))
        swap (fun _ => rfl)
    rw [hsw]
    -- Extend `n` by `1` outside `F` so `Fin (n_ext g)` has automatic `Fintype`!
    let n_ext : Heisenberg3 → ℕ := fun g => if h : g ∈ F then n ⟨g, h⟩ else 1
    let P_ext : (g : Heisenberg3) → (Heisenberg3 → ℝ) → (↥(Zbox L) → Fin (n_ext g)) := fun g y z =>
      if h : g ∈ F then
        Fin.cast (by simp [n_ext, h]) (joinOver GS.toMPSystem (Zbox L) (fun w => q ⟨g, h⟩ (w g)) y z)
      else Fin.cast (by simp [n_ext, h]) (0 : Fin 1)
    have hP_ext_meas : ∀ g (v : ↥(Zbox L) → Fin (n_ext g)), MeasurableSet ((P_ext g) ⁻¹' {v}) := fun g v => by
      by_cases hg : g ∈ F
      · have hfn : Measurable (P_ext g) := by
          refine measurable_pi_iff.mpr fun z => ?_
          have h1 : (fun y => P_ext g y z) =
              fun y => Fin.cast (by simp [n_ext, hg]) (q ⟨g, hg⟩ (GS.toMPSystem.act z.1 y g)) :=
            funext fun y => by dsimp only [P_ext, joinOver]; rw [dite_eq_left hg]
          rw [h1]
          exact (@measurable_of_finite (Fin (n ⟨g, hg⟩)) (Fin (n_ext g)) _ _ _ _
            (Fin.cast (by simp [n_ext, hg]))).comp
            ((hq ⟨g, hg⟩).1.comp ((measurable_pi_apply g).comp (GS.mp z.1).measurable))
        exact hfn (measurableSet_singleton v)
      · have hconst : P_ext g = fun _ _ => Fin.cast (by simp [n_ext, hg]) (0 : Fin 1) :=
          funext fun y => funext fun z => by dsimp only [P_ext]; rw [dite_eq_right hg]
        rw [hconst]
        exact measurable_const (measurableSet_singleton v)
    let ev_u : (u : F) → (↥(Zbox L) → Fin (n u)) ≃ (↥(Zbox L) → Fin (n_ext u.1)) := fun u =>
      Equiv.piCongrRight fun _ => finCongr (by simp [n_ext, u.2])
    have heq_ext : shannonEntropy μ_φ (fun y (u : F) => joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1)) y) =
        shannonEntropy μ_φ (fun y (u : F) => P_ext u.1 y) := by
      refine shannonEntropy_eq_of_equiv μ_φ _ _
        (fun a => (measurable_pi_iff.mpr fun u =>
          measurable_joinOver GS.toMPSystem (Zbox L) ((hq u).1.comp (measurable_pi_apply u.1)))
          (measurableSet_singleton a))
        (fun b => by
          have hset : (fun y (u : F) => P_ext u.1 y) ⁻¹' {b} = ⋂ u : F, (P_ext u.1) ⁻¹' {b u} := by
            ext y; simp [funext_iff]
          rw [hset]; exact MeasurableSet.iInter fun u => hP_ext_meas u.1 (b u))
        (Equiv.piCongrRight ev_u) fun y => by
          funext u z
          dsimp only [P_ext, ev_u, Equiv.piCongrRight_apply, finCongr]
          rw [dite_eq_left u.2]; rfl
    rw [heq_ext]
    calc shannonEntropy μ_φ (fun y (u : F) => P_ext u.1 y)
        ≤ ∑ u : F, shannonEntropy μ_φ (P_ext u.1) :=
          shannonEntropy_pi_le μ_φ F (fun g => ↥(Zbox L) → Fin (n_ext g)) P_ext hP_ext_meas
      _ = ∑ u : F, shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1))) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          symm
          refine shannonEntropy_eq_of_equiv μ_φ _ _
            (fun a => (measurable_joinOver GS.toMPSystem (Zbox L) ((hq u).1.comp (measurable_pi_apply u.1)))
              (measurableSet_singleton a))
            (hP_ext_meas u.1) (ev_u u) fun y => by
              funext z; dsimp only [P_ext, ev_u, Equiv.piCongrRight_apply, finCongr]
              rw [dite_eq_left u.2]; rfl
  have hsum_tend : Tendsto (fun L : ℕ => ∑ u : F, ((Zbox L).card : ℝ)⁻¹ *
      shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1)))) atTop (𝓝 0) := by
    have haux : ∀ s : Finset F, Tendsto (fun L : ℕ => ∑ u ∈ s, ((Zbox L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) (fun y => q u (y u.1)))) atTop (𝓝 0) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hcoord a).add ih
    exact haux Finset.univ
  exact squeeze_zero (fun L => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (shannonEntropy_nonneg' μ_φ _))
    hsub hsum_tend

/-! ## Section 2: Fiberwise `Z`-decomposition, dyadic grid density, and Part (i) -/

/-- Unified fiberwise `Z`-decomposition lemma: if `Fseq N` is covered by `(Bseq N).card` cosets
`b * Zbox (Lseq N)` and `(Bseq N).card * Lseq N ≤ (Fseq N).card` with `Lseq N → ∞`, then any
partition `P` with zero `Z`-entropy rate has zero `Fseq`-entropy rate. -/
private lemma tendsto_box_zero_of_Z_fibers
    {μ : Measure (Heisenberg3 → ℝ)} (S : MPSystem Heisenberg3 (Heisenberg3 → ℝ) μ)
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (P : (Heisenberg3 → ℝ) → ι) (hP : Measurable P)
    (hZ0 : Tendsto (fun L : ℕ => ((Zbox L).card : ℝ)⁻¹ *
      shannonEntropy μ (joinOver S (Zbox L) P)) atTop (𝓝 0))
    (Fseq Bseq : ℕ → Finset Heisenberg3) (Lseq : ℕ → ℕ)
    (hL_top : Tendsto Lseq atTop atTop)
    (hcov : ∀ N : ℕ, 1 ≤ N →
      ∀ g ∈ Fseq N, ∃ b ∈ Bseq N, ∃ z ∈ Zbox (Lseq N), g = b * z)
    (hcard_lb : ∀ N : ℕ, 1 ≤ N → (Bseq N).card * Lseq N ≤ (Fseq N).card)
    (hcard_pos : ∀ N : ℕ, 1 ≤ N → 0 < (Bseq N).card ∧ 0 < Lseq N) :
    Tendsto (fun N : ℕ => ((Fseq N).card : ℝ)⁻¹ *
      shannonEntropy μ (joinOver S (Fseq N) P)) atTop (𝓝 0) := by
  have := S.isProb
  have hcomp_tend : Tendsto (fun N : ℕ => ((Zbox (Lseq N)).card : ℝ)⁻¹ *
      shannonEntropy μ (joinOver S (Zbox (Lseq N)) P)) atTop (𝓝 0) :=
    hZ0.comp hL_top
  refine squeeze_zero'
    (Eventually.of_forall fun N => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (shannonEntropy_nonneg' μ _))
    (eventually_ge_atTop 1 |>.mono fun N hN => ?_)
    hcomp_tend
  -- Factor `joinOver S (Fseq N) P` through `fun y (b : Bseq N) => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)`
  have hchoose : ∀ g : ↥(Fseq N), ∃ p : ↥(Bseq N) × ↥(Zbox (Lseq N)), g.1 = p.1.1 * p.2.1 := fun g => by
    obtain ⟨b, hb, z, hz, hbz⟩ := hcov N hN g.1 g.2
    exact ⟨(⟨b, hb⟩, ⟨z, hz⟩), hbz⟩
  choose ch hch using hchoose
  let π : (↥(Bseq N) → ↥(Zbox (Lseq N)) → ι) → (↥(Fseq N) → ι) :=
    fun f g => f (ch g).1 (ch g).2
  have hfact : ∀ y, joinOver S (Fseq N) P y =
      π (fun b => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)) := fun y => by
    funext g
    dsimp only [joinOver, π]
    have hcomm : (ch g).1.1 * (ch g).2.1 = (ch g).2.1 * (ch g).1.1 := by
      rcases Finset.mem_image.mp (ch g).2.2 with ⟨c, _, hc⟩
      rw [← hc]
      exact (heisenberg3_Z_zpow_comm (c : ℤ) (ch g).1.1).symm
    rw [hch g, hcomm, S.act_mul]
  have hm_rhs_fn : Measurable (fun y (b : ↥(Bseq N)) => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)) :=
    measurable_pi_iff.mpr fun b => (measurable_joinOver S (Zbox (Lseq N)) hP).comp (S.mp b.1).measurable
  have hm_rhs : ∀ a : ↥(Bseq N) → ↥(Zbox (Lseq N)) → ι,
      MeasurableSet ((fun y (b : ↥(Bseq N)) => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)) ⁻¹' {a}) :=
    fun a => hm_rhs_fn (measurableSet_singleton a)
  have hle1 : shannonEntropy μ (joinOver S (Fseq N) P) ≤
      shannonEntropy μ (fun y (b : ↥(Bseq N)) => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)) :=
    shannonEntropy_le_of_factors μ _ _ hm_rhs π hfact
  have hle2 : shannonEntropy μ (fun y (b : ↥(Bseq N)) => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)) ≤
      ∑ b : ↥(Bseq N), shannonEntropy μ (fun y => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)) :=
    shannonEntropy_pi_le μ (Bseq N) (fun _ => ↥(Zbox (Lseq N)) → ι)
      (fun b y => joinOver S (Zbox (Lseq N)) P (S.act b y))
      (fun b a => ((measurable_joinOver S (Zbox (Lseq N)) hP).comp (S.mp b).measurable)
        (measurableSet_singleton a))
  have hinv : ∀ b : ↥(Bseq N),
      shannonEntropy μ (fun y => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)) =
        shannonEntropy μ (joinOver S (Zbox (Lseq N)) P) := fun b => by
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun a _ => ?_
    have hm : MeasurableSet ((joinOver S (Zbox (Lseq N)) P) ⁻¹' {a}) :=
      (measurable_joinOver S (Zbox (Lseq N)) hP) (measurableSet_singleton a)
    have hpre : (fun y => joinOver S (Zbox (Lseq N)) P (S.act b.1 y)) ⁻¹' {a} =
        (S.act b.1) ⁻¹' ((joinOver S (Zbox (Lseq N)) P) ⁻¹' {a}) := rfl
    rw [hpre, (S.mp b.1).measure_preimage hm.nullMeasurableSet]
  simp_rw [hinv] at hle2
  have hsum_eq : (∑ _b : ↥(Bseq N), shannonEntropy μ (joinOver S (Zbox (Lseq N)) P)) =
      ((Bseq N).card : ℝ) * shannonEntropy μ (joinOver S (Zbox (Lseq N)) P) := by
    simp
  rw [hsum_eq] at hle2
  have hH_le : shannonEntropy μ (joinOver S (Fseq N) P) ≤
      ((Bseq N).card : ℝ) * shannonEntropy μ (joinOver S (Zbox (Lseq N)) P) := hle1.trans hle2
  have hBpos : (0 : ℝ) < ((Bseq N).card : ℝ) := by exact_mod_cast (hcard_pos N hN).1
  have hLpos : (0 : ℝ) < (Lseq N : ℝ) := by exact_mod_cast (hcard_pos N hN).2
  have hF_ge : ((Bseq N).card : ℝ) * (Lseq N : ℝ) ≤ ((Fseq N).card : ℝ) := by
    exact_mod_cast hcard_lb N hN
  have hFpos : (0 : ℝ) < ((Fseq N).card : ℝ) := lt_of_lt_of_le (mul_pos hBpos hLpos) hF_ge
  rw [Zbox_card (Lseq N)]
  calc ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ (joinOver S (Fseq N) P)
      ≤ ((Fseq N).card : ℝ)⁻¹ * (((Bseq N).card : ℝ) * shannonEntropy μ (joinOver S (Zbox (Lseq N)) P)) :=
        mul_le_mul_of_nonneg_left hH_le (inv_nonneg.mpr hFpos.le)
    _ ≤ (((Bseq N).card : ℝ) * (Lseq N : ℝ))⁻¹ *
          (((Bseq N).card : ℝ) * shannonEntropy μ (joinOver S (Zbox (Lseq N)) P)) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hBpos hLpos) hF_ge)
          (mul_nonneg hBpos.le (shannonEntropy_nonneg' μ _))
    _ = (Lseq N : ℝ)⁻¹ * shannonEntropy μ (joinOver S (Zbox (Lseq N)) P) := by
        field_simp [hBpos.ne', hLpos.ne']

/-- Dyadic interval partition `dyadicBin M r : ℝ → Fin (2 * M * 2^r + 2)`. -/
def dyadicBin (M r : ℕ) (x : ℝ) : Fin (2 * M * 2 ^ r + 2) :=
  if h1 : x < -(M : ℝ) then ⟨0, by omega⟩
  else if h2 : (M : ℝ) ≤ x then ⟨2 * M * 2 ^ r + 1, by omega⟩
  else
    ⟨⌊(x + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ + 1, by
      have hlt : ⌊(x + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ < 2 * M * 2 ^ r := by
        rw [Nat.floor_lt (mul_nonneg (by linarith) (by positivity))]
        push_cast
        have hxM : x < (M : ℝ) := not_le.mp h2
        have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        nlinarith
      omega⟩

theorem measurable_dyadicBin (M r : ℕ) : Measurable (dyadicBin M r) := by
  intro s _
  have h1 : Measurable (fun x : ℝ =>
      if x < -(M : ℝ) then (0 : ℕ)
      else if (M : ℝ) ≤ x then 2 * M * 2 ^ r + 1
      else ⌊(x + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ + 1) := by
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const ?_
    exact (((measurable_id.add measurable_const).mul measurable_const).nat_floor).add measurable_const
  have hset : (dyadicBin M r) ⁻¹' s =
      (fun x : ℝ => if x < -(M : ℝ) then (0 : ℕ)
        else if (M : ℝ) ≤ x then 2 * M * 2 ^ r + 1
        else ⌊(x + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ + 1) ⁻¹' (Fin.val '' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      refine ⟨dyadicBin M r x, hx, ?_⟩
      unfold dyadicBin; split_ifs <;> rfl
    · rintro ⟨i, hi, hval⟩
      have heq : dyadicBin M r x = i := by
        apply Fin.ext
        unfold dyadicBin; split_ifs at hval ⊢ <;> exact hval.symm
      rwa [heq]
  rw [hset]
  exact h1 trivial

theorem ordConnected_dyadicBin (M r : ℕ) (i : Fin (2 * M * 2 ^ r + 2)) :
    ((dyadicBin M r) ⁻¹' {i}).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  change dyadicBin M r x = i at hx
  change dyadicBin M r y = i at hy
  change dyadicBin M r z = i
  have hxz : x ≤ z := hz.1
  have hzy : z ≤ y := hz.2
  by_cases h1x : x < -(M : ℝ)
  · have hi0 : i.1 = 0 := by
      have := congrArg Fin.val hx; unfold dyadicBin at this; simp [h1x] at this; exact this.symm
    have h1y : y < -(M : ℝ) := by
      by_contra hny
      have hval := congrArg Fin.val hy
      unfold dyadicBin at hval
      simp only [hny, ↓reduceDIte] at hval
      by_cases h2y : (M : ℝ) ≤ y
      · simp only [h2y, ↓reduceDIte] at hval; omega
      · simp only [h2y, ↓reduceDIte] at hval; omega
    have h1z : z < -(M : ℝ) := lt_of_le_of_lt hzy h1y
    apply Fin.ext; unfold dyadicBin; simp [h1z, hi0]
  · by_cases h2x : (M : ℝ) ≤ x
    · have hil : i.1 = 2 * M * 2 ^ r + 1 := by
        have := congrArg Fin.val hx; unfold dyadicBin at this
        simp only [h1x, h2x, ↓reduceDIte] at this
        exact this.symm
      have h1z : ¬ z < -(M : ℝ) := by linarith [not_lt.mp h1x]
      have h2z : (M : ℝ) ≤ z := le_trans h2x hxz
      apply Fin.ext; unfold dyadicBin
      simp only [h1z, h2z, ↓reduceDIte]
      exact hil.symm
    · have hx_val : i.1 = ⌊(x + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ + 1 := by
        have := congrArg Fin.val hx; unfold dyadicBin at this
        simp only [h1x, h2x, ↓reduceDIte] at this
        exact this.symm
      have h1y : ¬ y < -(M : ℝ) := by linarith [not_lt.mp h1x]
      have h2y : ¬ (M : ℝ) ≤ y := by
        intro h2y
        have hval := congrArg Fin.val hy; unfold dyadicBin at hval
        simp only [h1y, h2y, ↓reduceDIte] at hval
        have hlt : ⌊(x + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ < 2 * M * 2 ^ r := by
          rw [Nat.floor_lt (mul_nonneg (by linarith [not_lt.mp h1x]) (by positivity))]
          push_cast
          have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
          nlinarith [not_le.mp h2x]
        have heq : 2 * M * 2 ^ r + 1 = ⌊(x + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ + 1 := hval.trans hx_val
        omega
      have hy_val : i.1 = ⌊(y + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ + 1 := by
        have := congrArg Fin.val hy; unfold dyadicBin at this; rw [dite_eq_right h1y, dite_eq_right h2y] at this
        exact this.symm
      have h1z : ¬ z < -(M : ℝ) := by linarith [not_lt.mp h1x]
      have h2z : ¬ (M : ℝ) ≤ z := by linarith [not_le.mp h2y]
      have hfl1 : ⌊(x + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ ≤ ⌊(z + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hfl2 : ⌊(z + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ ≤ ⌊(y + (M : ℝ)) * (2 : ℝ) ^ r⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      apply Fin.ext; unfold dyadicBin; rw [dite_eq_right h1z, dite_eq_right h2z]; dsimp only; omega

theorem dyadicBin_factors {M₁ r₁ M₂ r₂ : ℕ} (hM : M₁ ≤ M₂) (hr : r₁ ≤ r₂) :
    ∃ π : Fin (2 * M₂ * 2 ^ r₂ + 2) → Fin (2 * M₁ * 2 ^ r₁ + 2),
      ∀ x : ℝ, dyadicBin M₁ r₁ x = π (dyadicBin M₂ r₂ x) := by
  let shift : ℕ := (M₂ - M₁) * 2 ^ r₁
  let step : ℕ := 2 ^ (r₂ - r₁)
  refine ⟨fun i =>
    if i.1 = 0 then ⟨0, by omega⟩
    else if i.1 = 2 * M₂ * 2 ^ r₂ + 1 then ⟨2 * M₁ * 2 ^ r₁ + 1, by omega⟩
    else
      let q := (i.1 - 1) / step
      if q < shift then ⟨0, by omega⟩
      else if hge : 2 * M₁ * 2 ^ r₁ ≤ q - shift then ⟨2 * M₁ * 2 ^ r₁ + 1, by omega⟩
      else ⟨q - shift + 1, by omega⟩, fun x => ?_⟩
  have hstep_pos : 0 < step := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hstep_r : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep_pos
  have hpow : (2 : ℝ) ^ r₂ = (2 : ℝ) ^ r₁ * (step : ℝ) := by
    dsimp [step]; push_cast; rw [← pow_add, Nat.add_sub_of_le hr]
  by_cases h1₂ : x < -(M₂ : ℝ)
  · have h1₁ : x < -(M₁ : ℝ) := by
      have : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM; linarith
    apply Fin.ext; unfold dyadicBin; simp [h1₁, h1₂]
  · by_cases h2₂ : (M₂ : ℝ) ≤ x
    · have h2₁ : (M₁ : ℝ) ≤ x := by
        have : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM; linarith
      have h1₁ : ¬ x < -(M₁ : ℝ) := by linarith
      apply Fin.ext; unfold dyadicBin
      rw [dite_eq_right h1₁, dite_eq_left h2₁, dite_eq_right h1₂, dite_eq_left h2₂]
      simp
    · -- `-(M₂ : ℝ) ≤ x < (M₂ : ℝ)`
      have hnn₂ : 0 ≤ (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₂ :=
        mul_nonneg (by linarith [not_lt.mp h1₂]) (by positivity)
      set ℓ : ℕ := ⌊(x + (M₂ : ℝ)) * (2 : ℝ) ^ r₂⌋₊
      have hℓ_lt_max : ℓ < 2 * M₂ * 2 ^ r₂ := by
        rw [Nat.floor_lt hnn₂]; push_cast
        have hpow2 : (0 : ℝ) < (2 : ℝ) ^ r₂ := by positivity
        nlinarith [not_le.mp h2₂]
      have hq_eq : ℓ / step = ⌊(x + (M₂ : ℝ)) * (2 : ℝ) ^ r₁⌋₊ := by
        have hℓ_le : (ℓ : ℝ) ≤ (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₂ := Nat.floor_le hnn₂
        have hℓ_lt : (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₂ < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
        let Q := ℓ / step
        have hdiv : step * Q + ℓ % step = ℓ := Nat.div_add_mod ℓ step
        have hmod : ℓ % step < step := Nat.mod_lt ℓ hstep_pos
        have hQ_le : (Q : ℝ) * (step : ℝ) ≤ (ℓ : ℝ) := by
          have : Q * step ≤ ℓ := by rw [mul_comm]; omega
          exact_mod_cast this
        have hQ_gt : (ℓ : ℝ) + 1 ≤ ((Q : ℝ) + 1) * (step : ℝ) := by
          have : ℓ + 1 ≤ (Q + 1) * step := by rw [add_mul, one_mul, mul_comm Q step]; omega
          exact_mod_cast this
        have h1 : (Q : ℝ) ≤ (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₁ := by
          apply le_of_mul_le_mul_right _ hstep_r
          calc (Q : ℝ) * (step : ℝ) ≤ (ℓ : ℝ) := hQ_le
            _ ≤ (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₂ := hℓ_le
            _ = (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₁ * (step : ℝ) := by rw [hpow]; ring
        have h2 : (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₁ < (Q : ℝ) + 1 := by
          apply lt_of_mul_lt_mul_right _ hstep_r.le
          calc (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₁ * (step : ℝ) = (x + (M₂ : ℝ)) * (2 : ℝ) ^ r₂ := by rw [hpow]; ring
            _ < (ℓ : ℝ) + 1 := hℓ_lt
            _ ≤ ((Q : ℝ) + 1) * (step : ℝ) := hQ_gt
        exact ((Nat.floor_eq_iff (mul_nonneg (by linarith [not_lt.mp h1₂]) (by positivity))).mpr ⟨h1, h2⟩).symm
      have hshift_r : ((x + (M₂ : ℝ)) * (2 : ℝ) ^ r₁) = (x + (M₁ : ℝ)) * (2 : ℝ) ^ r₁ + (shift : ℝ) := by
        dsimp [shift]; rw [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_pow, Nat.cast_ofNat]; ring
      have hq_lt_shift_iff : ℓ / step < shift ↔ x < -(M₁ : ℝ) := by
        rw [hq_eq, Nat.floor_lt (mul_nonneg (by linarith [not_lt.mp h1₂]) (by positivity)), hshift_r]
        have hpow1 : (0 : ℝ) < (2 : ℝ) ^ r₁ := by positivity
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      have hq_ge_iff : (¬ ℓ / step < shift) → (2 * M₁ * 2 ^ r₁ ≤ ℓ / step - shift ↔ (M₁ : ℝ) ≤ x) := by
        intro hnot
        have hge_s : shift ≤ ℓ / step := not_lt.mp hnot
        have hx_ge : -(M₁ : ℝ) ≤ x := not_lt.mp (fun h => hnot (hq_lt_shift_iff.mpr h))
        have hfl_sub : ℓ / step - shift = ⌊(x + (M₁ : ℝ)) * (2 : ℝ) ^ r₁⌋₊ := by
          rw [hq_eq, hshift_r, Nat.floor_add_natCast (mul_nonneg (by linarith) (by positivity)),
            Nat.add_sub_cancel]
        rw [hfl_sub, Nat.le_floor_iff (mul_nonneg (by linarith) (by positivity))]
        push_cast
        have hpow1 : (0 : ℝ) < (2 : ℝ) ^ r₁ := by positivity
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      have hne0 : ℓ + 1 ≠ 0 := by omega
      have hnel : ℓ + 1 ≠ 2 * M₂ * 2 ^ r₂ + 1 := by omega
      have h2_eq : dyadicBin M₂ r₂ x = ⟨ℓ + 1, by omega⟩ := by
        apply Fin.ext; unfold dyadicBin; simp only [h1₂, h2₂, ↓reduceDIte]; rfl
      rw [h2_eq]
      apply Fin.ext
      dsimp only
      simp only [hne0, hnel, ↓reduceIte]
      by_cases hqs : (ℓ + 1 - 1) / step < shift
      · simp only [hqs, ↓reduceIte]
        rw [Nat.add_sub_cancel] at hqs
        have h1₁ : x < -(M₁ : ℝ) := hq_lt_shift_iff.mp hqs
        unfold dyadicBin; simp [h1₁]
      · simp only [hqs, ↓reduceIte]
        by_cases hq2 : 2 * M₁ * 2 ^ r₁ ≤ (ℓ + 1 - 1) / step - shift
        · simp only [hq2, ↓reduceDIte]
          rw [Nat.add_sub_cancel] at hqs hq2
          have h1₁ : ¬ x < -(M₁ : ℝ) := fun h => hqs (hq_lt_shift_iff.mpr h)
          have h2₁ : (M₁ : ℝ) ≤ x := (hq_ge_iff hqs).mp hq2
          unfold dyadicBin; simp only [h1₁, h2₁, ↓reduceDIte]
        · simp only [hq2, ↓reduceDIte]
          rw [Nat.add_sub_cancel] at hqs hq2 ⊢
          have h1₁ : ¬ x < -(M₁ : ℝ) := fun h => hqs (hq_lt_shift_iff.mpr h)
          have h2₁ : ¬ (M₁ : ℝ) ≤ x := fun h => hq2 ((hq_ge_iff hqs).mpr h)
          unfold dyadicBin; simp only [h1₁, h2₁, ↓reduceDIte]
          have hfl_sub : ℓ / step - shift = ⌊(x + (M₁ : ℝ)) * (2 : ℝ) ^ r₁⌋₊ := by
            rw [hq_eq, hshift_r, Nat.floor_add_natCast (mul_nonneg (by linarith [not_lt.mp h1₁]) (by positivity)),
              Nat.add_sub_cancel]
          rw [hfl_sub]

/-- Dyadic coordinate-grid partition on `F : Finset Heisenberg3`. -/
def dyadicGrid (F : Finset Heisenberg3) (M r : ℕ) (y : Heisenberg3 → ℝ) :
    F → Fin (2 * M * 2 ^ r + 2) :=
  fun u => dyadicBin M r (y u.1)

private lemma measurable_dyadicGrid (F : Finset Heisenberg3) (M r : ℕ) :
    Measurable (dyadicGrid F M r) :=
  measurable_pi_iff.mpr fun u => (measurable_dyadicBin M r).comp (measurable_pi_apply u.1)

private def IsDyadicCylSet (C : Set (Heisenberg3 → ℝ)) : Prop :=
  ∃ (F : Finset Heisenberg3) (M r : ℕ) (S : Set (F → Fin (2 * M * 2 ^ r + 2))),
    C = (dyadicGrid F M r) ⁻¹' S

private lemma isDyadicCylSet_empty : IsDyadicCylSet ∅ := ⟨∅, 0, 0, ∅, rfl⟩

private lemma IsDyadicCylSet.compl {C : Set (Heisenberg3 → ℝ)} (hC : IsDyadicCylSet C) :
    IsDyadicCylSet Cᶜ := by
  rcases hC with ⟨F, M, r, S, rfl⟩; exact ⟨F, M, r, Sᶜ, rfl⟩

private lemma IsDyadicCylSet.measurableSet {C : Set (Heisenberg3 → ℝ)} (hC : IsDyadicCylSet C) :
    MeasurableSet C := by
  rcases hC with ⟨F, M, r, S, rfl⟩
  exact (measurable_dyadicGrid F M r) (Set.toFinite S).measurableSet

private lemma dyadicGrid_factors {F₁ F₂ : Finset Heisenberg3} {M₁ r₁ M₂ r₂ : ℕ}
    (hF : F₁ ⊆ F₂) (hM : M₁ ≤ M₂) (hr : r₁ ≤ r₂) :
    ∃ π : (F₂ → Fin (2 * M₂ * 2 ^ r₂ + 2)) → (F₁ → Fin (2 * M₁ * 2 ^ r₁ + 2)),
      ∀ y, dyadicGrid F₁ M₁ r₁ y = π (dyadicGrid F₂ M₂ r₂ y) := by
  obtain ⟨π₀, hπ₀⟩ := dyadicBin_factors hM hr
  refine ⟨fun w u => π₀ (w ⟨u.1, hF u.2⟩), fun y => ?_⟩
  funext u; exact hπ₀ (y u.1)

private lemma IsDyadicCylSet.union {C₁ C₂ : Set (Heisenberg3 → ℝ)}
    (h₁ : IsDyadicCylSet C₁) (h₂ : IsDyadicCylSet C₂) : IsDyadicCylSet (C₁ ∪ C₂) := by
  rcases h₁ with ⟨F₁, M₁, r₁, S₁, rfl⟩
  rcases h₂ with ⟨F₂, M₂, r₂, S₂, rfl⟩
  let F := F₁ ∪ F₂
  let M := max M₁ M₂
  let r := max r₁ r₂
  obtain ⟨π₁, hπ₁⟩ := dyadicGrid_factors (F₂ := F) (M₂ := M) (r₂ := r)
    Finset.subset_union_left (le_max_left _ _) (le_max_left _ _)
  obtain ⟨π₂, hπ₂⟩ := dyadicGrid_factors (F₂ := F) (M₂ := M) (r₂ := r)
    Finset.subset_union_right (le_max_right _ _) (le_max_right _ _)
  refine ⟨F, M, r, (π₁ ⁻¹' S₁) ∪ (π₂ ⁻¹' S₂), ?_⟩
  ext y; simp [hπ₁ y, hπ₂ y]

private lemma dyadicApprox_finset_biUnion (μ : Measure (Heisenberg3 → ℝ)) [IsProbabilityMeasure μ]
    {f : ℕ → Set (Heisenberg3 → ℝ)}
    (hf : ∀ i, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C, IsDyadicCylSet C ∧ μ (symmDiff (f i) C) < ε) :
    ∀ (K : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
      ∃ C, IsDyadicCylSet C ∧ μ (symmDiff (⋃ i ∈ Finset.range K, f i) C) < ε
  | 0, ε, hε => ⟨∅, isDyadicCylSet_empty, by simp [pos_iff_ne_zero.mpr hε]⟩
  | K + 1, ε, hε => by
    have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε, by norm_num⟩
    obtain ⟨C₁, hC₁, hm₁⟩ := dyadicApprox_finset_biUnion μ hf K (ε / 2) hε2
    obtain ⟨C₂, hC₂, hm₂⟩ := hf K (ε / 2) hε2
    refine ⟨C₁ ∪ C₂, hC₁.union hC₂, ?_⟩
    have hu : (⋃ i ∈ Finset.range (K + 1), f i) = (⋃ i ∈ Finset.range K, f i) ∪ f K := by
      ext y; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, hy⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact Or.inl ⟨i, h, hy⟩
        · exact Or.inr hy
      · rintro (⟨i, hi, hy⟩ | hy)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hy⟩
        · exact ⟨K, Nat.lt_succ_self K, hy⟩
    rw [hu]
    calc μ (symmDiff ((⋃ i ∈ Finset.range K, f i) ∪ f K) (C₁ ∪ C₂))
        ≤ μ (symmDiff (⋃ i ∈ Finset.range K, f i) C₁ ∪ symmDiff (f K) C₂) :=
          measure_mono (symmDiff_union_subset _ _ _ _)
      _ ≤ μ (symmDiff (⋃ i ∈ Finset.range K, f i) C₁) + μ (symmDiff (f K) C₂) := measure_union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hm₁ hm₂
      _ = ε := ENNReal.add_halves ε

private def dyadicApproxMeasurableSpace (μ : Measure (Heisenberg3 → ℝ)) [IsProbabilityMeasure μ] :
    MeasurableSpace (Heisenberg3 → ℝ) where
  MeasurableSet' E :=
    MeasurableSet E ∧ ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C, IsDyadicCylSet C ∧ μ (symmDiff E C) < ε
  measurableSet_empty :=
    ⟨MeasurableSet.empty, fun ε hε => ⟨∅, isDyadicCylSet_empty, by simp [pos_iff_ne_zero.mpr hε]⟩⟩
  measurableSet_compl E hE :=
    ⟨hE.1.compl, fun ε hε => by
      obtain ⟨C, hC, hm⟩ := hE.2 ε hε
      refine ⟨Cᶜ, hC.compl, ?_⟩
      have hsym : symmDiff Eᶜ Cᶜ = symmDiff E C := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
      rwa [hsym]⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun i => (hf i).1, fun ε hε => ?_⟩
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · refine ⟨∅, isDyadicCylSet_empty, ?_⟩
      exact lt_of_le_of_lt ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ENNReal.one_lt_top
    have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε, by norm_num⟩
    let U : Set (Heisenberg3 → ℝ) := ⋃ i, f i
    let UK : ℕ → Set (Heisenberg3 → ℝ) := fun K => ⋃ i ∈ Finset.range K, f i
    have hUK_meas : ∀ K, MeasurableSet (UK K) :=
      fun K => Finset.measurableSet_biUnion _ fun i _ => (hf i).1
    have hUK_mono : Monotone UK := fun K₁ K₂ hle x hx => by
      simp only [UK, Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨i, hi, hxi⟩
      exact ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hle), hxi⟩
    have hUK_union : (⋃ K, UK K) = U := by
      ext x; simp only [UK, U, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨_, i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
    have htend : Tendsto (fun K => μ (UK K)) atTop (𝓝 (μ U)) := by
      rw [← hUK_union]; exact tendsto_measure_iUnion_atTop hUK_mono
    have hdiff_tend : Tendsto (fun K => μ (U \ UK K)) atTop (𝓝 0) := by
      have hsub_eq : ∀ K, μ (U \ UK K) = μ U - μ (UK K) := fun K =>
        measure_sdiff (fun x hx => hUK_union ▸ Set.mem_iUnion.mpr ⟨K, hx⟩)
          (hUK_meas K).nullMeasurableSet (measure_ne_top μ _)
      simp_rw [hsub_eq]; rw [← tsub_self (μ U)]
      exact ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl (measure_ne_top μ U))
    obtain ⟨K, hK⟩ := (hdiff_tend.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hε2))).exists
    obtain ⟨C, hC, hmC⟩ := dyadicApprox_finset_biUnion μ (fun i => (hf i).2) K (ε / 2) hε2
    refine ⟨C, hC, ?_⟩
    have hsym_sub : symmDiff U (UK K) = U \ UK K :=
      symmDiff_of_ge fun x hx => hUK_union ▸ Set.mem_iUnion.mpr ⟨K, hx⟩
    calc μ (symmDiff U C)
        ≤ μ (symmDiff U (UK K) ∪ symmDiff (UK K) C) := measure_mono (symmDiff_trans_subset U (UK K) C)
      _ ≤ μ (symmDiff U (UK K)) + μ (symmDiff (UK K) C) := measure_union_le _ _
      _ = μ (U \ UK K) + μ (symmDiff (UK K) C) := by rw [hsym_sub]
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hK hmC
      _ = ε := ENNReal.add_halves ε

/-- Every dyadic half-line `{y | y u < k / 2^r}` is an exact `IsDyadicCylSet`. -/
private lemma isDyadicCylSet_Iio_dyadic (u : Heisenberg3) (k : ℤ) (r : ℕ) :
    IsDyadicCylSet {y : Heisenberg3 → ℝ | y u < (k : ℝ) / (2 : ℝ) ^ r} := by
  let M : ℕ := k.natAbs + 1
  have hM_gt : |(k : ℝ)| < (M : ℝ) * (2 : ℝ) ^ r := by
    have hk_le : |(k : ℝ)| ≤ (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    dsimp [M]; push_cast; nlinarith
  have hk_bound : 0 ≤ k + (M : ℤ) * (2 : ℤ) ^ r := by
    have hk_r : -(M : ℝ) * (2 : ℝ) ^ r < (k : ℝ) := by linarith [(abs_lt.mp hM_gt).1]
    have : (0 : ℝ) < (k : ℝ) + (M : ℝ) * (2 : ℝ) ^ r := by linarith
    have : (0 : ℤ) < k + (M : ℤ) * (2 : ℤ) ^ r := by exact_mod_cast this
    omega
  let j₀ : ℕ := (k + (M : ℤ) * (2 : ℤ) ^ r).toNat
  have hj₀_eq : (j₀ : ℝ) = (k : ℝ) + (M : ℝ) * (2 : ℝ) ^ r := by
    have : (j₀ : ℤ) = k + (M : ℤ) * (2 : ℤ) ^ r := Int.toNat_of_nonneg hk_bound
    exact_mod_cast this
  have hj₀_lt : j₀ < 2 * M * 2 ^ r := by
    have : (j₀ : ℝ) < ((2 * M * 2 ^ r : ℕ) : ℝ) := by
      rw [hj₀_eq]; push_cast; linarith [(abs_lt.mp hM_gt).2]
    exact_mod_cast this
  refine ⟨{u}, M, r, {w | (w ⟨u, Finset.mem_singleton_self u⟩).1 < j₀ + 1}, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, dyadicGrid]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  unfold dyadicBin
  by_cases h1 : y u < -(M : ℝ)
  · rw [dite_eq_left h1]; dsimp only
    have hlt_k : -(M : ℝ) < (k : ℝ) / (2 : ℝ) ^ r := by
      rw [lt_div_iff₀ hpow_pos]; linarith [(abs_lt.mp hM_gt).1]
    exact ⟨fun _ => Nat.zero_lt_succ j₀, fun _ => lt_trans h1 hlt_k⟩
  · rw [dite_eq_right h1]
    by_cases h2 : (M : ℝ) ≤ y u
    · rw [dite_eq_left h2]; dsimp only
      have hk_ltM : (k : ℝ) / (2 : ℝ) ^ r < (M : ℝ) := by
        rw [div_lt_iff₀ hpow_pos]; linarith [(abs_lt.mp hM_gt).2]
      constructor
      · intro hlt; exfalso; linarith
      · intro hlt; exfalso; omega
    · rw [dite_eq_right h2]; dsimp only
      rw [Nat.add_lt_add_iff_right, Nat.floor_lt (mul_nonneg (by linarith [not_lt.mp h1]) hpow_pos.le),
        hj₀_eq]
      rw [lt_div_iff₀ hpow_pos]
      constructor <;> intro h <;> linarith

/-- Every Borel set of `Heisenberg3 → ℝ` is in `dyadicApproxMeasurableSpace μ`. -/
private lemma le_dyadicApproxMeasurableSpace (μ : Measure (Heisenberg3 → ℝ)) [IsProbabilityMeasure μ] :
    (inferInstance : MeasurableSpace (Heisenberg3 → ℝ)) ≤ dyadicApproxMeasurableSpace μ := by
  change MeasurableSpace.pi ≤ dyadicApproxMeasurableSpace μ
  refine iSup_le fun u => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  have hborel : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range Set.Iio) := by
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio]
  change (inferInstance : MeasurableSpace ℝ) ≤ _
  rw [hborel, MeasurableSpace.generateFrom_le_iff]
  rintro _ ⟨a, rfl⟩
  change (dyadicApproxMeasurableSpace μ).MeasurableSet' {y : Heisenberg3 → ℝ | y u < a}
  have hunion : {y : Heisenberg3 → ℝ | y u < a} =
      ⋃ n : ℕ, {y : Heisenberg3 → ℝ | y u < (⌊a * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      have hdiff : 0 < a - y u := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt ((a - y u)⁻¹)
      have h2n : (a - y u)⁻¹ < (2 : ℝ) ^ n :=
        lt_of_lt_of_le hn (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      have h1 : 1 < (a - y u) * (2 : ℝ) ^ n := by
        have := mul_lt_mul_of_pos_left h2n hdiff
        rwa [mul_inv_cancel₀ hdiff.ne'] at this
      have hfl := Int.sub_one_lt_floor (a * (2 : ℝ) ^ n)
      refine ⟨n, ?_⟩
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      linarith
    · rintro ⟨n, hn⟩
      have hfl : (⌊a * (2 : ℝ) ^ n⌋ : ℝ) ≤ a * (2 : ℝ) ^ n := Int.floor_le _
      have hle : (⌊a * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n ≤ a :=
        (div_le_iff₀ (by positivity)).mpr hfl
      exact lt_of_lt_of_le hn hle
  rw [hunion]
  refine (dyadicApproxMeasurableSpace μ).measurableSet_iUnion _ fun n => ?_
  have hcyl := isDyadicCylSet_Iio_dyadic u ⌊a * (2 : ℝ) ^ n⌋ n
  exact ⟨hcyl.measurableSet, fun ε hε => ⟨_, hcyl, by rw [symmDiff_self]; simp [pos_iff_ne_zero.mpr hε]⟩⟩

/-- Approximate any finite measurable partition `p : (Heisenberg3 → ℝ) → Fin n` within `δ` in
measure by a deterministic function of a dyadic coordinate-grid partition `dyadicGrid F M r`. -/
private lemma approx_partition_by_dyadicGrid (μ : Measure (Heisenberg3 → ℝ)) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (p : (Heisenberg3 → ℝ) → Fin n) (hp : Measurable p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset Heisenberg3) (M r : ℕ)
      (ψ : (F → Fin (2 * M * 2 ^ r + 2)) → Fin n),
      (μ {y | p y ≠ ψ (dyadicGrid F M r y)}).toReal < δ := by
  let ε₀ : ℝ≥0∞ := ENNReal.ofReal (δ / (2 * (n : ℝ)))
  have hε₀_pos : 0 < ε₀ := ENNReal.ofReal_pos.mpr (div_pos hδ (by positivity))
  have happrox_i : ∀ i : Fin n, ∃ C : Set (Heisenberg3 → ℝ),
      IsDyadicCylSet C ∧ μ (symmDiff (p ⁻¹' {i}) C) < ε₀ := fun i =>
    (le_dyadicApproxMeasurableSpace μ _ (hp (measurableSet_singleton i))).2 ε₀ hε₀_pos.ne'
  choose C hC_cyl hC_close using happrox_i
  choose F_i M_i r_i S_i hC_eq using hC_cyl
  let F : Finset Heisenberg3 := Finset.univ.biUnion F_i
  let M : ℕ := Finset.univ.sup M_i
  let r : ℕ := Finset.univ.sup r_i
  have hfact_i : ∀ i : Fin n, ∃ S' : Set (F → Fin (2 * M * 2 ^ r + 2)),
      C i = (dyadicGrid F M r) ⁻¹' S' := fun i => by
    obtain ⟨π, hπ⟩ := dyadicGrid_factors (F₂ := F) (M₂ := M) (r₂ := r)
      (Finset.subset_biUnion_of_mem F_i (Finset.mem_univ i))
      (Finset.le_sup (f := M_i) (Finset.mem_univ i))
      (Finset.le_sup (f := r_i) (Finset.mem_univ i))
    refine ⟨π ⁻¹' S_i i, ?_⟩
    rw [hC_eq i]; ext y; simp [hπ y]
  choose S' hS' using hfact_i
  classical
  let ψ : (F → Fin (2 * M * 2 ^ r + 2)) → Fin n := fun w =>
    if h : ∃ i : Fin n, w ∈ S' i then Classical.choose h else ⟨0, hn⟩
  refine ⟨F, M, r, ψ, ?_⟩
  have hsub : {y | p y ≠ ψ (dyadicGrid F M r y)} ⊆ ⋃ i : Fin n, symmDiff (p ⁻¹' {i}) (C i) := by
    intro y hy
    change p y ≠ ψ (dyadicGrid F M r y) at hy
    by_cases hyC : y ∈ C (p y)
    · have hyS : dyadicGrid F M r y ∈ S' (p y) := by
        have h1 : y ∈ (dyadicGrid F M r) ⁻¹' S' (p y) := by rwa [← hS' (p y)]
        exact h1
      have hex : ∃ i : Fin n, dyadicGrid F M r y ∈ S' i := ⟨p y, hyS⟩
      let j := Classical.choose hex
      have hj_mem : dyadicGrid F M r y ∈ S' j := Classical.choose_spec hex
      have hψ_eq : ψ (dyadicGrid F M r y) = j := by simp [ψ, hex, j]
      have hne : p y ≠ j := by rwa [← hψ_eq]
      refine Set.mem_iUnion.mpr ⟨j, Or.inr ⟨?_, ?_⟩⟩
      · rwa [hS' j]
      · intro hpy; exact hne hpy
    · exact Set.mem_iUnion.mpr ⟨p y, Or.inl ⟨rfl, hyC⟩⟩
  have hclose_real : ∀ i : Fin n, (μ (symmDiff (p ⁻¹' {i}) (C i))).toReal < δ / (2 * (n : ℝ)) := fun i => by
    have hto := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr (hC_close i)
    rwa [ENNReal.toReal_ofReal (div_nonneg hδ.le (by positivity))] at hto
  have hle_sum : μ {y | p y ≠ ψ (dyadicGrid F M r y)} ≤ ∑ i : Fin n, μ (symmDiff (p ⁻¹' {i}) (C i)) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
  have hto_le : (μ {y | p y ≠ ψ (dyadicGrid F M r y)}).toReal ≤
      ∑ i : Fin n, (μ (symmDiff (p ⁻¹' {i}) (C i))).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _)
      (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top μ _).ne).mpr hle_sum
  have hsum_lt : ∑ i : Fin n, (μ (symmDiff (p ⁻¹' {i}) (C i))).toReal < δ := by
    have h1 : ∑ i : Fin n, (μ (symmDiff (p ⁻¹' {i}) (C i))).toReal <
        ∑ _i : Fin n, (δ / (2 * (n : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i _ => hclose_real i
    have h2 : ∑ _i : Fin n, (δ / (2 * (n : ℝ))) = δ / 2 := by
      have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_r.ne']
    linarith
  exact lt_of_le_of_lt hto_le hsum_lt

/-- Unified zero system Følner entropy theorem for any Følner sequence satisfying `Z`-fiber covering. -/
private theorem systemFolnerEntropy_eq_zero_of_Z_fibers
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))))
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (Fseq Bseq : ℕ → Finset Heisenberg3) (Lseq : ℕ → ℕ)
    (hL_top : Tendsto Lseq atTop atTop)
    (hcov : ∀ N : ℕ, 1 ≤ N →
      ∀ g ∈ Fseq N, ∃ b ∈ Bseq N, ∃ z ∈ Zbox (Lseq N), g = b * z)
    (hcard_lb : ∀ N : ℕ, 1 ≤ N → (Bseq N).card * Lseq N ≤ (Fseq N).card)
    (hcard_pos : ∀ N : ℕ, 1 ≤ N → 0 < (Bseq N).card ∧ 0 < Lseq N) :
    systemFolnerEntropy GS.toMPSystem Fseq = 0 := by
  have := GS.isProb
  unfold systemFolnerEntropy
  refine le_antisymm (iSup_le fun n => iSup_le fun p => iSup_le fun hp => ?_) zero_le
  have h0 : folnerPartitionEntropy GS.toMPSystem Fseq p = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso; exact Fin.elim0 (p (fun _ => 0))
    have htend : Tendsto (fun N : ℕ => ((Fseq N).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) p)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδpos, hδ⟩ := Solenoid.exists_delta_discCondEntropy_lt n (half_pos hε)
      obtain ⟨F, M, r, ψ, hψ_close⟩ := approx_partition_by_dyadicGrid μ_φ hn p hp hδpos
      let q_approx : (Heisenberg3 → ℝ) → Fin n := fun y => ψ (dyadicGrid F M r y)
      have hq_meas : Measurable q_approx := measurable_of_finite ψ |>.comp (measurable_dyadicGrid F M r)
      have hcond_lt : discCondEntropy μ_φ p q_approx < ε / 2 := hδ μ_φ p q_approx hp hq_meas hψ_close
      have hZ_grid := tendsto_Zbox_gridPart_zero hsing hsym hreal GS F
        (fun _ => 2 * M * 2 ^ r + 2) (fun _ => dyadicBin M r)
        (fun _ => ⟨measurable_dyadicBin M r, ordConnected_dyadicBin M r⟩)
      have hF_grid := tendsto_box_zero_of_Z_fibers GS.toMPSystem (dyadicGrid F M r)
        (measurable_dyadicGrid F M r) hZ_grid Fseq Bseq Lseq hL_top hcov hcard_lb hcard_pos
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hF_grid) (ε / 2) (half_pos hε)
      refine ⟨max 1 N₀, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
      have hNN₀ : N₀ ≤ N := le_trans (le_max_right 1 N₀) hN
      have hFpos : (0 : ℝ) < ((Fseq N).card : ℝ) := by
        have h1 : 0 < (Bseq N).card * Lseq N := Nat.mul_pos (hcard_pos N hN1).1 (hcard_pos N hN1).2
        exact_mod_cast (lt_of_lt_of_le h1 (hcard_lb N hN1))
      have hnn : 0 ≤ ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) p) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (shannonEntropy_nonneg' μ_φ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      have hstep1 := Solenoid.shannonEntropy_le_add_discCondEntropy μ_φ
        (joinOver GS.toMPSystem (Fseq N) p) (joinOver GS.toMPSystem (Fseq N) q_approx)
        (fun a => (measurable_joinOver GS.toMPSystem (Fseq N) hp) (measurableSet_singleton a))
        (fun b => (measurable_joinOver GS.toMPSystem (Fseq N) hq_meas) (measurableSet_singleton b))
      have hstep2' : discCondEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) p)
          (joinOver GS.toMPSystem (Fseq N) q_approx) ≤ ((Fseq N).card : ℝ) * discCondEntropy μ_φ p q_approx := by
        have h2 := Solenoid.discCondEntropy_joinOver_le GS.toMPSystem p q_approx hp hq_meas (Fseq N)
        unfold discCondEntropy at h2 ⊢
        have hEq1 := Solenoid.shannonEntropy_fintype_congr
          (@instFintypeProd (↥(Fseq N) → Fin n) (↥(Fseq N) → Fin n)
            (@Pi.instFintype (↥(Fseq N)) (fun _ => Fin n)
              (@Subtype.instDecidableEq Heisenberg3 (· ∈ Fseq N) instDecidableEqHeisenberg3) _ _)
            (@Pi.instFintype (↥(Fseq N)) (fun _ => Fin n)
              (@Subtype.instDecidableEq Heisenberg3 (· ∈ Fseq N) instDecidableEqHeisenberg3) _ _))
          (@instFintypeProd (↥(Fseq N) → Fin n) (↥(Fseq N) → Fin n)
            (@Pi.instFintype (↥(Fseq N)) (fun _ => Fin n)
              (@Subtype.instDecidableEq Heisenberg3 (· ∈ Fseq N) (fun a b => Classical.propDecidable (a = b))) _ _)
            (@Pi.instFintype (↥(Fseq N)) (fun _ => Fin n)
              (@Subtype.instDecidableEq Heisenberg3 (· ∈ Fseq N) (fun a b => Classical.propDecidable (a = b))) _ _))
          μ_φ (fun x => (joinOver GS.toMPSystem (Fseq N) p x, joinOver GS.toMPSystem (Fseq N) q_approx x))
        have hEq2 := Solenoid.shannonEntropy_fintype_congr
          (@Pi.instFintype (↥(Fseq N)) (fun _ => Fin n)
            (@Subtype.instDecidableEq Heisenberg3 (· ∈ Fseq N) instDecidableEqHeisenberg3) _ _)
          (@Pi.instFintype (↥(Fseq N)) (fun _ => Fin n)
            (@Subtype.instDecidableEq Heisenberg3 (· ∈ Fseq N) (fun a b => Classical.propDecidable (a = b))) _ _)
          μ_φ (joinOver GS.toMPSystem (Fseq N) q_approx)
        linarith
      have hstep3 : shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) q_approx) ≤
          shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) (dyadicGrid F M r)) :=
        Solenoid.shannonEntropy_le_of_factors μ_φ _ _
          (fun a => (measurable_joinOver GS.toMPSystem (Fseq N) (measurable_dyadicGrid F M r))
            (measurableSet_singleton a))
          (fun w g => ψ (w g)) (fun _ => rfl)
      have hdiv : ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) p) ≤
          ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) (dyadicGrid F M r)) +
          discCondEntropy μ_φ p q_approx := by
        have hsum : shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) p) ≤
            shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) (dyadicGrid F M r)) +
            ((Fseq N).card : ℝ) * discCondEntropy μ_φ p q_approx := by linarith [hstep1, hstep2', hstep3]
        have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hFpos.le)
        rw [mul_add, inv_mul_cancel_left₀ hFpos.ne'] at hmul
        exact hmul
      have hgrid_lt : ((Fseq N).card : ℝ)⁻¹ *
          shannonEntropy μ_φ (joinOver GS.toMPSystem (Fseq N) (dyadicGrid F M r)) < ε / 2 := by
        have h1 := hN₀ N hNN₀
        rw [Real.dist_eq, sub_zero] at h1
        exact (le_abs_self _).trans_lt h1
      linarith
    unfold folnerPartitionEntropy
    refine Tendsto.limsup_eq (htend.congr fun N => ?_)
    exact congrArg (((Fseq N).card : ℝ)⁻¹ * ·) (Solenoid.shannonEntropy_fintype_congr _ _ _ _)
  rw [h0]; simp

/-- Theorem 8(c), Part (i): Zero system Følner entropies on `H_3(ℤ)`, `⟨U, Z⟩`, and `⟨V, Z⟩`. -/
theorem thm_gaussian_c_part_i
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))))
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ) :
    systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBox = 0 ∧
    systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBoxUZ = 0 ∧
    systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBoxVZ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `Heisenberg3.folnerBox`
    let Bseq : ℕ → Finset Heisenberg3 := fun N =>
      (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).image
        (fun p => Heisenberg3.V ^ p.2 * Heisenberg3.U ^ p.1 * Heisenberg3.Z ^ (-((N : ℤ) ^ 2)))
    let Lseq : ℕ → ℕ := fun N => 2 * N ^ 2 + 1
    have hL_top : Tendsto Lseq atTop atTop :=
      tendsto_atTop_mono (fun N => by dsimp [Lseq]; nlinarith : ∀ N, N ≤ Lseq N) tendsto_id
    have hB_inj : ∀ N : ℕ, Function.Injective
        (fun p : ℤ × ℤ => Heisenberg3.V ^ p.2 * Heisenberg3.U ^ p.1 * Heisenberg3.Z ^ (-((N : ℤ) ^ 2))) := by
      intro N ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      dsimp only at h
      rw [Solenoid.heisenberg3_VUZ_eq, Solenoid.heisenberg3_VUZ_eq] at h
      exact Prod.ext (congrArg Heisenberg3.a h) (congrArg Heisenberg3.b h)
    have hB_card : ∀ N : ℕ, (Bseq N).card = (2 * N + 1) ^ 2 := fun N => by
      dsimp only [Bseq]
      rw [Finset.card_image_of_injective _ (hB_inj N), Finset.card_product, Int.card_Icc]
      have h1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [h1, sq]
    refine systemFolnerEntropy_eq_zero_of_Z_fibers hsing hsym hreal GS
      Heisenberg3.folnerBox Bseq Lseq hL_top ?_ ?_ ?_
    · intro N _ g hg
      rcases Finset.mem_image.mp hg with ⟨⟨⟨a, b⟩, c⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hab, hc⟩
      rcases Finset.mem_Icc.mp hc with ⟨hc1, hc2⟩
      let k : ℕ := (c + (N : ℤ) ^ 2).toNat
      have hk_lt : k < Lseq N := by
        dsimp [k, Lseq]
        set S : ℕ := N ^ 2
        have hS : (S : ℤ) = (N : ℤ) ^ 2 := by push_cast [S]; rfl
        rw [← hS] at hc1 hc2 ⊢
        omega
      have hk_eq : (k : ℤ) = c + (N : ℤ) ^ 2 := Int.toNat_of_nonneg (by omega)
      refine ⟨Heisenberg3.V ^ b * Heisenberg3.U ^ a * Heisenberg3.Z ^ (-((N : ℤ) ^ 2)),
        Finset.mem_image_of_mem _ hab, Heisenberg3.Z ^ (k : ℤ),
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk_lt), ?_⟩
      change Heisenberg3.V ^ b * Heisenberg3.U ^ a * Heisenberg3.Z ^ c =
        Heisenberg3.V ^ b * Heisenberg3.U ^ a * Heisenberg3.Z ^ (-((N : ℤ) ^ 2)) * Heisenberg3.Z ^ (k : ℤ)
      rw [mul_assoc (Heisenberg3.V ^ b * Heisenberg3.U ^ a), ← zpow_add, hk_eq]
      congr 2; ring
    · intro N _
      rw [hB_card N, Solenoid.folnerBox_card N]
      dsimp [Lseq]; ring_nf; exact le_rfl
    · intro N _
      rw [hB_card N]; dsimp [Lseq]; exact ⟨by positivity, by omega⟩
  · -- (2) `Heisenberg3.folnerBoxUZ`
    let Bseq : ℕ → Finset Heisenberg3 := fun N =>
      (Finset.range N).image (fun a : ℕ => Heisenberg3.U ^ (a : ℤ))
    have hU_inj : Function.Injective (fun a : ℕ => Heisenberg3.U ^ (a : ℤ)) := fun a₁ a₂ h => by
      dsimp only at h
      rw [Solenoid.heisenberg3_U_zpow, Solenoid.heisenberg3_U_zpow] at h
      have ha : (a₁ : ℤ) = (a₂ : ℤ) := congrArg Heisenberg3.a h
      exact_mod_cast ha
    have hUZ_inj : Function.Injective (fun p : ℕ × ℕ => Heisenberg3.U ^ (p.1 : ℤ) * Heisenberg3.Z ^ (p.2 : ℤ)) := by
      rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
      dsimp only at h
      rw [Solenoid.heisenberg3_U_zpow, Solenoid.heisenberg3_Z_zpow,
        Solenoid.heisenberg3_U_zpow, Solenoid.heisenberg3_Z_zpow] at h
      have ha : (a₁ : ℤ) = (a₂ : ℤ) := by
        have := congrArg Heisenberg3.a h; change (a₁ : ℤ) + 0 = (a₂ : ℤ) + 0 at this; linarith
      have hc : (c₁ : ℤ) = (c₂ : ℤ) := by
        have := congrArg Heisenberg3.c h; change 0 + (c₁ : ℤ) - 0 * 0 = 0 + (c₂ : ℤ) - 0 * 0 at this; linarith
      exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hc)
    refine systemFolnerEntropy_eq_zero_of_Z_fibers hsing hsym hreal GS
      Heisenberg3.folnerBoxUZ Bseq id tendsto_id ?_ ?_ ?_
    · intro N _ g hg
      rcases Finset.mem_image.mp hg with ⟨⟨a, c⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨ha, hc⟩
      exact ⟨Heisenberg3.U ^ (a : ℤ), Finset.mem_image_of_mem _ ha,
        Heisenberg3.Z ^ (c : ℤ), Finset.mem_image_of_mem _ hc, rfl⟩
    · intro N _
      dsimp only [Bseq, Heisenberg3.folnerBoxUZ, id]
      rw [Finset.card_image_of_injective _ hU_inj, Finset.card_image_of_injective _ hUZ_inj,
        Finset.card_product, Finset.card_range]
    · intro N hN
      dsimp only [Bseq, id]
      rw [Finset.card_image_of_injective _ hU_inj, Finset.card_range]
      exact ⟨by omega, by omega⟩
  · -- (3) `Heisenberg3.folnerBoxVZ`
    let Bseq : ℕ → Finset Heisenberg3 := fun N =>
      (Finset.range N).image (fun b : ℕ => Heisenberg3.V ^ (b : ℤ))
    have hV_inj : Function.Injective (fun b : ℕ => Heisenberg3.V ^ (b : ℤ)) := fun b₁ b₂ h => by
      dsimp only at h
      rw [Solenoid.heisenberg3_V_zpow, Solenoid.heisenberg3_V_zpow] at h
      have hb : (b₁ : ℤ) = (b₂ : ℤ) := congrArg Heisenberg3.b h
      exact_mod_cast hb
    have hVZ_inj : Function.Injective (fun p : ℕ × ℕ => Heisenberg3.V ^ (p.1 : ℤ) * Heisenberg3.Z ^ (p.2 : ℤ)) := by
      rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
      dsimp only at h
      rw [Solenoid.heisenberg3_V_zpow, Solenoid.heisenberg3_Z_zpow,
        Solenoid.heisenberg3_V_zpow, Solenoid.heisenberg3_Z_zpow] at h
      have hb : (b₁ : ℤ) = (b₂ : ℤ) := by
        have := congrArg Heisenberg3.b h; change (b₁ : ℤ) + 0 = (b₂ : ℤ) + 0 at this; linarith
      have hc : (c₁ : ℤ) = (c₂ : ℤ) := by
        have := congrArg Heisenberg3.c h; change 0 + (c₁ : ℤ) - (b₁ : ℤ) * 0 = 0 + (c₂ : ℤ) - (b₂ : ℤ) * 0 at this; linarith
      exact Prod.ext (by exact_mod_cast hb) (by exact_mod_cast hc)
    refine systemFolnerEntropy_eq_zero_of_Z_fibers hsing hsym hreal GS
      Heisenberg3.folnerBoxVZ Bseq id tendsto_id ?_ ?_ ?_
    · intro N _ g hg
      rcases Finset.mem_image.mp hg with ⟨⟨b, c⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hb, hc⟩
      exact ⟨Heisenberg3.V ^ (b : ℤ), Finset.mem_image_of_mem _ hb,
        Heisenberg3.Z ^ (c : ℤ), Finset.mem_image_of_mem _ hc, rfl⟩
    · intro N _
      dsimp only [Bseq, Heisenberg3.folnerBoxVZ, id]
      rw [Finset.card_image_of_injective _ hV_inj, Finset.card_image_of_injective _ hVZ_inj,
        Finset.card_product, Finset.card_range]
    · intro N hN
      dsimp only [Bseq, id]
      rw [Finset.card_image_of_injective _ hV_inj, Finset.card_range]
      exact ⟨by omega, by omega⟩

/-! ## Section 3: Zero `Z`-entropy implies full half-space tail (Part (ii-a)) -/

/-- `SigmaAlgebraLeAE` is closed under arbitrary suprema on the left! -/
private lemma sigmaAlgebraLeAE_iSup_left {X ι : Type*} {m : ι → MeasurableSpace X}
    {m₂ : MeasurableSpace X} [mX : MeasurableSpace X]
    {μ : Measure X}
    (h : ∀ i : ι, SigmaAlgebraLeAE μ (m i) m₂) :
    SigmaAlgebraLeAE μ (⨆ i : ι, m i) m₂ := by
  let mAE : MeasurableSpace X :=
    { MeasurableSet' := fun s => ∃ t : Set X, m₂.MeasurableSet' t ∧ μ (symmDiff s t) = 0
      measurableSet_empty := ⟨∅, m₂.measurableSet_empty, by simp⟩
      measurableSet_compl := by
        rintro s ⟨t, ht, h0⟩
        refine ⟨tᶜ, m₂.measurableSet_compl t ht, ?_⟩
        have : symmDiff sᶜ tᶜ = symmDiff s t := by ext x; simp [Set.mem_symmDiff]
        rwa [this]
      measurableSet_iUnion := by
        intro f hf
        choose t ht h0 using hf
        refine ⟨⋃ n, t n, m₂.measurableSet_iUnion t ht, ?_⟩
        have hsub : symmDiff (⋃ n, f n) (⋃ n, t n) ⊆ ⋃ n, symmDiff (f n) (t n) := by
          intro x hx
          simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
          rcases hx with ⟨⟨n, hfn⟩, hnot⟩ | ⟨⟨n, htn⟩, hnot⟩
          · exact ⟨n, Or.inl ⟨hfn, fun h => hnot ⟨n, h⟩⟩⟩
          · exact ⟨n, Or.inr ⟨htn, fun h => hnot ⟨n, h⟩⟩⟩
        exact measure_mono_null hsub (measure_iUnion_null h0) }
  have hle : (⨆ i : ι, m i) ≤ mAE := iSup_le fun i => h i
  exact fun s hs => hle s hs

/-- Transitivity of `SigmaAlgebraLeAE`. -/
private lemma sigmaAlgebraLeAE_trans {X : Type*} {m₁ m₂ m₃ : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X}
    (h12 : SigmaAlgebraLeAE μ m₁ m₂) (h23 : SigmaAlgebraLeAE μ m₂ m₃) :
    SigmaAlgebraLeAE μ m₁ m₃ := fun s hs => by
  rcases h12 s hs with ⟨t, ht, hst⟩
  rcases h23 t ht with ⟨u, hu, htu⟩
  refine ⟨u, hu, ?_⟩
  exact measure_mono_null (symmDiff_trans_subset s t u) (measure_union_null hst htu)

/-- Pulling back `SigmaAlgebraLeAE` along a measure-preserving map. -/
private lemma sigmaAlgebraLeAE_comap_mp {X : Type*} {m₁ m₂ : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    (h12 : SigmaAlgebraLeAE μ m₁ m₂) :
    SigmaAlgebraLeAE μ (MeasurableSpace.comap T m₁) (MeasurableSpace.comap T m₂) := by
  rintro _ ⟨s, hs, rfl⟩
  rcases h12 s hs with ⟨t, ht, h0⟩
  refine ⟨T ⁻¹' t, ⟨t, ht, rfl⟩, ?_⟩
  have hpre : symmDiff (T ⁻¹' s) (T ⁻¹' t) = T ⁻¹' (symmDiff s t) := by
    ext x; simp [Set.mem_symmDiff]
  rw [hpre, hT.measure_preimage (NullMeasurableSet.of_null h0), h0]

/-- Conditional expectation of `1_{P = a}` given a finite discrete partition `Q`. -/
private lemma condEntropy_comap_eq_discCondEntropy {X α β : Type*} [mX : MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsProbabilityMeasure μ]
    (P : X → α) (Q : X → β)
    (hP : ∀ a : α, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b : β, MeasurableSet (Q ⁻¹' {b})) :
    condEntropy μ P (MeasurableSpace.comap Q ⊤) = discCondEntropy μ P Q := by
  classical
  have hmQ : MeasurableSpace.comap Q ⊤ ≤ mX := by
    rintro _ ⟨B, -, rfl⟩
    have hset : Q ⁻¹' B = ⋃ b ∈ Finset.univ.filter (fun b => b ∈ B), Q ⁻¹' {b} := by ext x; simp
    rw [hset]; exact Finset.measurableSet_biUnion _ fun b _ => hQ b
  have hfib_int : ∀ a : α, Integrable (Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ))) μ := fun a =>
    (integrable_const (1 : ℝ)).indicator (hP a)
  have hce_eq : ∀ a : α,
      μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | MeasurableSpace.comap Q ⊤] =ᵐ[μ]
        fun x => if (μ (Q ⁻¹' {Q x})).toReal = 0 then 0
          else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal := by
    intro a
    let g : X → ℝ := fun x => if (μ (Q ⁻¹' {Q x})).toReal = 0 then 0
      else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal
    have hg_meas : Measurable[MeasurableSpace.comap Q ⊤] g := by
      let f0 : β → ℝ := fun b => if (μ (Q ⁻¹' {b})).toReal = 0 then 0
        else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal
      change Measurable[MeasurableSpace.comap Q ⊤] (f0 ∘ Q)
      exact (@measurable_of_finite β ℝ ⊤ _ _ _ f0).comp (Measurable.of_comap_le le_rfl)
    have hg_bdd : ∀ x, |g x| ≤ 1 := fun x => by
      dsimp only [g]; split_ifs with h0
      · simp
      · have hpos : 0 < (μ (Q ⁻¹' {Q x})).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        have hle : (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal ≤ (μ (Q ⁻¹' {Q x})).toReal :=
          (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
            (measure_mono Set.inter_subset_right)
        rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hpos.le), div_le_one hpos]
        exact hle
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmQ (hfib_int a)
      (fun s _ _ => (Integrable.of_bound (hg_meas.mono hmQ le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hg_bdd x)).integrableOn)
      ?_ hg_meas.stronglyMeasurable.aestronglyMeasurable
    rintro _ ⟨B, -, rfl⟩ _
    classical
    let Bs : Finset β := Finset.univ.filter (fun b => b ∈ B)
    have hpre : Q ⁻¹' B = ⋃ b ∈ Bs, Q ⁻¹' {b} := by ext x; simp [Bs]
    have hdisj : Set.PairwiseDisjoint (Bs : Set β) (fun b => Q ⁻¹' {b}) := by
      intro b₁ _ b₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x h1 h2; exact hne (h1.symm.trans h2)
    rw [hpre, integral_biUnion_finset Bs (fun b _ => hQ b) hdisj
        (fun b _ => (Integrable.of_bound (hg_meas.mono hmQ le_rfl).aestronglyMeasurable 1
          (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hg_bdd x)).integrableOn),
      integral_biUnion_finset Bs (fun b _ => hQ b) hdisj (fun b _ => (hfib_int a).integrableOn)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hg_const : Set.EqOn g (fun _ => if (μ (Q ⁻¹' {b})).toReal = 0 then 0
        else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal) (Q ⁻¹' {b}) := fun x hx => by
      change Q x = b at hx; simp [g, hx]
    rw [setIntegral_congr_fun (hQ b) hg_const, setIntegral_const, smul_eq_mul,
      setIntegral_indicator (hP a), setIntegral_const, smul_eq_mul, mul_one]
    simp only [Measure.real]
    rw [Set.inter_comm]
    by_cases h0 : (μ (Q ⁻¹' {b})).toReal = 0
    · have hle : (μ (Q ⁻¹' {b} ∩ P ⁻¹' {a})).toReal ≤ 0 := by
        rw [← h0]; exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
          (measure_mono Set.inter_subset_left)
      have hpa0 : (μ (Q ⁻¹' {b} ∩ P ⁻¹' {a})).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      rw [h0, hpa0, zero_mul]
    · simp only [h0, ↓reduceIte]; field_simp [h0]
  -- Evaluate `condEntropy μ P (comap Q ⊤)` using `hce_eq` and `discCondEntropy_formula`.
  rw [Solenoid.discCondEntropy_formula μ P Q hP hQ]
  unfold condEntropy
  have hae : (fun x => ∑ a : α, Real.negMulLog
      (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | MeasurableSpace.comap Q ⊤] x)) =ᵐ[μ]
      fun x => ∑ a : α, Real.negMulLog
        (if (μ (Q ⁻¹' {Q x})).toReal = 0 then 0
         else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal) := by
    have hall : ∀ᵐ x ∂μ, ∀ a : α,
        μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | MeasurableSpace.comap Q ⊤] x =
          if (μ (Q ⁻¹' {Q x})).toReal = 0 then 0
          else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal :=
      ae_all_iff.mpr hce_eq
    filter_upwards [hall] with x hx
    refine Finset.sum_congr rfl fun a _ => by rw [hx a]
  rw [integral_congr_ae hae]
  have huniv : (⋃ b ∈ (Finset.univ : Finset β), Q ⁻¹' {b}) = Set.univ := by ext x; simp
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset β) : Set β) (fun b => Q ⁻¹' {b}) := by
    intro b₁ _ b₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x h1 h2; exact hne (h1.symm.trans h2)
  have hint_rhs : Integrable (fun x => ∑ a : α, Real.negMulLog
      (if (μ (Q ⁻¹' {Q x})).toReal = 0 then 0
       else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal)) μ := by
    refine integrable_finsetSum Finset.univ fun a _ => ?_
    have hm : Measurable (fun x => Real.negMulLog
        (if (μ (Q ⁻¹' {Q x})).toReal = 0 then 0
         else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal)) := by
      let f0 : β → ℝ := fun b => Real.negMulLog
        (if (μ (Q ⁻¹' {b})).toReal = 0 then 0
         else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal)
      have hQ_m : Measurable[mX] (f0 ∘ Q) :=
        (@measurable_of_finite β ℝ ⊤ _ _ _ f0).comp ((Measurable.of_comap_le le_rfl).mono hmQ le_rfl)
      exact hQ_m
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    have h01 : 0 ≤ (if (μ (Q ⁻¹' {Q x})).toReal = 0 then (0 : ℝ)
        else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal) ∧
        (if (μ (Q ⁻¹' {Q x})).toReal = 0 then (0 : ℝ)
        else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal) ≤ 1 := by
      split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < (μ (Q ⁻¹' {Q x})).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        exact ⟨div_nonneg ENNReal.toReal_nonneg hpos.le,
          (div_le_one hpos).mpr ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
            (measure_mono Set.inter_subset_right))⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h01.1 h01.2)]
    exact (Real.negMulLog_le_one_sub_self h01.1).trans (by linarith)
  rw [← setIntegral_univ, ← huniv,
    integral_biUnion_finset (Finset.univ : Finset β) (fun b _ => hQ b) hdisj (fun _ _ => hint_rhs.integrableOn)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hconst : Set.EqOn (fun x => ∑ a : α, Real.negMulLog
      (if (μ (Q ⁻¹' {Q x})).toReal = 0 then 0
       else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {Q x})).toReal / (μ (Q ⁻¹' {Q x})).toReal))
      (fun _ => ∑ a : α, Real.negMulLog
        (if (μ (Q ⁻¹' {b})).toReal = 0 then 0
         else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal)) (Q ⁻¹' {b}) := fun x hx => by
    change Q x = b at hx; simp [hx]
  rw [setIntegral_congr_fun (hQ b) hconst, setIntegral_const, smul_eq_mul]
  rfl

/-- Anti-monotonicity of `condEntropy μ P m` in `m`. -/
private lemma condEntropy_anti' {X ι : Type*} {m₁ m₂ : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hm₂ : m₂ ≤ mX) (h12 : m₁ ≤ m₂)
    (P : X → ι) (hP : ∀ a : ι, MeasurableSet (P ⁻¹' {a})) :
    condEntropy μ P m₂ ≤ condEntropy μ P m₁ := by
  have hm₁ : m₁ ≤ mX := h12.trans hm₂
  have hfib_int : ∀ a, Integrable (Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ))) μ := fun a =>
    (integrable_const (1 : ℝ)).indicator (hP a)
  have hbounds : ∀ (m : MeasurableSpace X) (hm : m ≤ mX) (a : ι),
      (∀ᵐ x ∂μ, 0 ≤ μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x) ∧
      (∀ᵐ x ∂μ, μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x ≤ 1) := fun m hm a => by
    refine ⟨condExp_nonneg (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x), ?_⟩
    have hle : μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] μ[(fun _ : X => (1 : ℝ)) | m] :=
      condExp_mono (hfib_int a) (integrable_const 1)
        (ae_of_all _ fun x => by by_cases hx : x ∈ P ⁻¹' {a} <;> simp [hx])
    rwa [condExp_const hm (1 : ℝ)] at hle
  have hneg_int : ∀ (m : MeasurableSpace X) (hm : m ≤ mX) (a : ι),
      Integrable (fun x => Real.negMulLog (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x)) μ :=
    fun m hm a => by
      rcases hbounds m hm a with ⟨h0, h1⟩
      have hsm : StronglyMeasurable[mX] (fun x => Real.negMulLog (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x)) :=
        Real.continuous_negMulLog.comp_stronglyMeasurable
          ((stronglyMeasurable_condExp (m := m) (μ := μ) (f := Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)))).mono hm)
      refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
      filter_upwards [h0, h1] with x hx0 hx1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx0 hx1)]
      exact (Real.negMulLog_le_one_sub_self hx0).trans (by linarith)
  unfold condEntropy
  rw [integral_finsetSum Finset.univ fun a _ => hneg_int m₂ hm₂ a,
    integral_finsetSum Finset.univ fun a _ => hneg_int m₁ hm₁ a]
  refine Finset.sum_le_sum fun a _ => ?_
  let g : X → ℝ := μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m₂]
  rcases hbounds m₂ hm₂ a with ⟨hg0, _⟩
  have hjensen : μ[Real.negMulLog ∘ g | m₁] ≤ᵐ[μ] Real.negMulLog ∘ μ[g | m₁] :=
    Real.concaveOn_negMulLog.condExp_map_le hm₁
      Real.continuous_negMulLog.continuousOn.upperSemicontinuousOn
      hg0 isClosed_Ici integrable_condExp (hneg_int m₂ hm₂ a)
  have htower : μ[g | m₁] =ᵐ[μ] μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m₁] :=
    condExp_condExp_of_le h12 hm₂
  have hpt : μ[Real.negMulLog ∘ g | m₁] ≤ᵐ[μ]
      fun x => Real.negMulLog (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m₁] x) := by
    filter_upwards [hjensen, htower] with x hx1 hx2
    change μ[Real.negMulLog ∘ g | m₁] x ≤ Real.negMulLog (μ[g | m₁] x) at hx1
    rwa [← hx2]
  calc ∫ x, Real.negMulLog (g x) ∂μ
      = ∫ x, μ[Real.negMulLog ∘ g | m₁] x ∂μ := (integral_condExp hm₁).symm
    _ ≤ ∫ x, Real.negMulLog (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m₁] x) ∂μ :=
        integral_mono_ae integrable_condExp (hneg_int m₁ hm₁ a) hpt

/-- If `condEntropy μ P m ≤ 0` (`m ≤ mX`), then `P` is `m`-measurable modulo `μ`-null sets! -/
private lemma condEntropy_le_zero_imp_sigmaAlgebraLeAE {X ι : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : m ≤ mX)
    (P : X → ι) (hP : ∀ a : ι, MeasurableSet (P ⁻¹' {a}))
    (h0 : condEntropy μ P m ≤ 0) :
    SigmaAlgebraLeAE μ (MeasurableSpace.comap P ⊤) m := by
  have hfib_int : ∀ a, Integrable (Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ))) μ := fun a =>
    (integrable_const (1 : ℝ)).indicator (hP a)
  have hbounds : ∀ a : ι,
      (∀ᵐ x ∂μ, 0 ≤ μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x) ∧
      (∀ᵐ x ∂μ, μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x ≤ 1) := fun a => by
    refine ⟨condExp_nonneg (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x), ?_⟩
    have hle : μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] μ[(fun _ : X => (1 : ℝ)) | m] :=
      condExp_mono (hfib_int a) (integrable_const 1)
        (ae_of_all _ fun x => by by_cases hx : x ∈ P ⁻¹' {a} <;> simp [hx])
    rwa [condExp_const hm (1 : ℝ)] at hle
  have hneg_int : ∀ a : ι,
      Integrable (fun x => Real.negMulLog (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x)) μ := fun a => by
    rcases hbounds a with ⟨hb0, hb1⟩
    have hsm : StronglyMeasurable[mX] (fun x => Real.negMulLog (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x)) :=
      Real.continuous_negMulLog.comp_stronglyMeasurable
        ((stronglyMeasurable_condExp (m := m) (μ := μ) (f := Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)))).mono hm)
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
    filter_upwards [hb0, hb1] with x hx0 hx1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx0 hx1)]
    exact (Real.negMulLog_le_one_sub_self hx0).trans (by linarith)
  have hneg_nn : ∀ a : ι,
      0 ≤ ∫ x, Real.negMulLog (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x) ∂μ := fun a => by
    refine integral_nonneg_of_ae ?_
    rcases hbounds a with ⟨hb0, hb1⟩
    filter_upwards [hb0, hb1] with x hx0 hx1
    exact Real.negMulLog_nonneg hx0 hx1
  unfold condEntropy at h0
  rw [integral_finsetSum Finset.univ fun a _ => hneg_int a] at h0
  have hsum0 : ∑ a : ι, ∫ x, Real.negMulLog (μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x) ∂μ = 0 :=
    le_antisymm h0 (Finset.sum_nonneg fun a _ => hneg_nn a)
  have hatom : ∀ a : ι, ∃ B : Set X, m.MeasurableSet' B ∧ μ (symmDiff (P ⁻¹' {a}) B) = 0 := by
    intro a
    let g : X → ℝ := μ[Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) | m]
    have hint0 : ∫ x, Real.negMulLog (g x) ∂μ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hneg_nn b).mp hsum0 a (Finset.mem_univ a)
    rcases hbounds a with ⟨hb0, hb1⟩
    have hae_nml0 : ∀ᵐ x ∂μ, Real.negMulLog (g x) = 0 := by
      have hnn : 0 ≤ᵐ[μ] fun x => Real.negMulLog (g x) := by
        filter_upwards [hb0, hb1] with x hx0 hx1; exact Real.negMulLog_nonneg hx0 hx1
      exact (integral_eq_zero_iff_of_nonneg_ae hnn (hneg_int a)).mp hint0
    let B : Set X := {x | (1 / 2 : ℝ) ≤ g x}
    have hB_m : m.MeasurableSet' B := by
      let _ : MeasurableSpace X := m
      exact measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
    have hg_ind : g =ᵐ[μ] Set.indicator B (fun _ => (1 : ℝ)) := by
      filter_upwards [hb0, hb1, hae_nml0] with x hx0 hx1 hnl0
      unfold Real.negMulLog at hnl0
      have h01 : g x = 0 ∨ g x = 1 := by
        rcases eq_or_lt_of_le hx0 with hgx0 | hgx_pos
        · exact Or.inl hgx0.symm
        · right
          have hlog0 : Real.log (g x) = 0 := by
            have : -(g x) * Real.log (g x) = 0 := hnl0
            rcases mul_eq_zero.mp this with h1 | h2
            · linarith
            · exact h2
          rcases Real.log_eq_zero.mp hlog0 with h | h | h <;> linarith
      rcases h01 with hgx0 | hgx1
      · have hnot : x ∉ B := by simp [B, hgx0]
        rw [Set.indicator_of_notMem hnot, hgx0]
      · have hmem : x ∈ B := by simp [B, hgx1]; norm_num
        rw [Set.indicator_of_mem hmem, hgx1]
    -- Show `μ (B \ P⁻¹{a}) = 0` and `μ (P⁻¹{a} \ B) = 0` via `setIntegral_condExp`.
    have h1 : μ (B \ P ⁻¹' {a}) = 0 := by
      have hI : ∫ x in B, (1 - Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) x) ∂μ = 0 := by
        rw [integral_sub (integrable_const (1 : ℝ)).integrableOn (hfib_int a).integrableOn,
          ← setIntegral_condExp hm (hfib_int a) hB_m]
        have hconst : ∫ x in B, g x ∂μ = ∫ x in B, (1 : ℝ) ∂μ := by
          refine setIntegral_congr_ae (hm B hB_m) ?_
          filter_upwards [hg_ind] with x hx hxB
          rw [hx, Set.indicator_of_mem hxB]
        rw [hconst, sub_self]
      have hfn : ∀ x ∈ B, 1 - Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) x =
          Set.indicator (B \ P ⁻¹' {a}) (fun _ => (1 : ℝ)) x := fun x hxB => by
        by_cases hxP : x ∈ P ⁻¹' {a}
        · have : x ∉ B \ P ⁻¹' {a} := fun h => h.2 hxP
          simp [hxP, this]
        · have : x ∈ B \ P ⁻¹' {a} := ⟨hxB, hxP⟩
          simp [hxP, this]
      rw [setIntegral_congr_fun (hm B hB_m) hfn, setIntegral_indicator ((hm B hB_m).diff (hP a)),
        Set.inter_eq_right.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul, mul_one] at hI
      exact (ENNReal.toReal_eq_zero_iff _).mp hI |>.resolve_right (measure_ne_top μ _)
    have h2 : μ (P ⁻¹' {a} \ B) = 0 := by
      have hBc_m : m.MeasurableSet' Bᶜ := m.measurableSet_compl B hB_m
      have hI : ∫ x in Bᶜ, Set.indicator (P ⁻¹' {a}) (fun _ => (1 : ℝ)) x ∂μ = 0 := by
        rw [← setIntegral_condExp hm (hfib_int a) hBc_m]
        have hconst : ∫ x in Bᶜ, g x ∂μ = ∫ x in Bᶜ, (0 : ℝ) ∂μ := by
          refine setIntegral_congr_ae (hm Bᶜ hBc_m) ?_
          filter_upwards [hg_ind] with x hx hxBc
          rw [hx, Set.indicator_of_notMem hxBc]
        rw [hconst, integral_zero]
      rw [setIntegral_indicator (hP a), Set.inter_comm, ← Set.sdiff_eq,
        setIntegral_const, smul_eq_mul, mul_one] at hI
      exact (ENNReal.toReal_eq_zero_iff _).mp hI |>.resolve_right (measure_ne_top μ _)
    refine ⟨B, hB_m, ?_⟩
    rw [Set.symmDiff_def]
    exact measure_union_null h2 h1
  -- Lift from atoms `P ⁻¹' {a}` to all sets in `comap P ⊤`
  choose B hBm hB0 using hatom
  rintro _ ⟨S, -, rfl⟩
  classical
  let Ss : Finset ι := Finset.univ.filter (fun a => a ∈ S)
  have hpre : P ⁻¹' S = ⋃ a ∈ Ss, P ⁻¹' {a} := by ext x; simp [Ss]
  refine ⟨⋃ a ∈ Ss, B a, ?_, ?_⟩
  · let _ : MeasurableSpace X := m
    exact Finset.measurableSet_biUnion Ss fun a _ => hBm a
  · rw [hpre]
    have hsub : symmDiff (⋃ a ∈ Ss, P ⁻¹' {a}) (⋃ a ∈ Ss, B a) ⊆
        ⋃ a ∈ Ss, symmDiff (P ⁻¹' {a}) (B a) := by
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨⟨a, ha, hxP⟩, hnot⟩ | ⟨⟨a, ha, hxB⟩, hnot⟩
      · exact ⟨a, ha, Or.inl ⟨hxP, fun h => hnot ⟨a, ha, h⟩⟩⟩
      · exact ⟨a, ha, Or.inr ⟨hxB, fun h => hnot ⟨a, ha, h⟩⟩⟩
    exact measure_mono_null hsub (measure_biUnion_null_iff Ss.countable_toSet |>.mpr fun a _ => hB0 a)

/-- Theorem 8(c), Part (ii-a): Full half-space tails for every finite coordinate-grid interval
partition on `⟨U, Z⟩` and `⟨V, Z⟩`. -/
theorem thm_gaussian_c_part_iia
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν]
    (hsing : ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))))
    (hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n)
    (hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0)
    {μ_φ : Measure (Heisenberg3 → ℝ)}
    (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)
    (H : Subgroup Heisenberg3) (φH : IntHom H)
    (hZ : Heisenberg3.Z ∈ H) (hφZ : evalInt φH ⟨Heisenberg3.Z, hZ⟩ ≠ 0)
    (F : Finset Heisenberg3) (n : F → ℕ) (q : (u : F) → ℝ → Fin (n u))
    (hq : ∀ u : F, Measurable (q u) ∧ ∀ i : Fin (n u), ((q u) ⁻¹' {i}).OrdConnected) :
    let gridPart : (Heisenberg3 → ℝ) → ((u : F) → Fin (n u)) := fun y u => q u (y u.1)
    SigmaAlgebraEqAE μ_φ
      (partitionHalfSpaceTail GS.toMPSystem H φH gridPart)
      (⨆ g : H, MeasurableSpace.comap
        (fun y : Heisenberg3 → ℝ => gridPart (GS.toMPSystem.act g.1 y)) ⊤) := by
  have := GS.isProb
  intro gridPart
  have hgrid_meas : Measurable gridPart :=
    measurable_pi_iff.mpr fun u => (hq u).1.comp (measurable_pi_apply u.1)
  -- Direction `1`: `partitionHalfSpaceTail ≤ ⨆ g : H, ...` is immediate.
  have hle_fwd : SigmaAlgebraLeAE μ_φ
      (partitionHalfSpaceTail GS.toMPSystem H φH gridPart)
      (⨆ g : H, MeasurableSpace.comap
        (fun y : Heisenberg3 → ℝ => gridPart (GS.toMPSystem.act g.1 y)) ⊤) := by
    have hle : partitionHalfSpaceTail GS.toMPSystem H φH gridPart ≤
        ⨆ g : H, MeasurableSpace.comap
          (fun y : Heisenberg3 → ℝ => gridPart (GS.toMPSystem.act g.1 y)) ⊤ :=
      (iInf_le _ 0).trans (iSup₂_le fun g _ => le_iSup_of_le g le_rfl)
    exact fun s hs => ⟨s, hle s hs, by simp⟩
  -- Direction `2`: use zero `Z`-entropy of `gridPart` to show `comap gridPart ⊤ ≤_{ae} partitionHalfSpaceTail`.
  let dZ : ℤ := evalInt φH ⟨Heisenberg3.Z, hZ⟩
  let σ : ℤ := if 0 < dZ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσdZ : 1 ≤ σ * dZ := by
    dsimp [σ]; split_ifs with h
    · omega
    · have : dZ < 0 := lt_of_le_of_ne (not_lt.mp h) hφZ; omega
  let stepG : H := ⟨Heisenberg3.Z, hZ⟩ ^ (-σ)
  have hstep_val : stepG.1 = Heisenberg3.Z ^ (-σ) := by
    change ((⟨Heisenberg3.Z, hZ⟩ : H) ^ (-σ)).1 = _; rw [Subgroup.coe_zpow]
  have hstep_eval : evalInt φH stepG ≤ -1 := by
    have h1 : evalInt φH stepG = (-σ) * dZ := by
      unfold evalInt dZ stepG; rw [map_zpow, toAdd_zpow, zsmul_eq_mul]; rfl
    nlinarith
  let T : (Heisenberg3 → ℝ) → (Heisenberg3 → ℝ) := GS.toMPSystem.act stepG.1
  have hT_mp : MeasurePreserving T μ_φ μ_φ := GS.mp stepG.1
  have hT_pow : ∀ k : ℕ, T^[k] = GS.toMPSystem.act ((stepG ^ k).1) := fun k => by
    induction k with
    | zero => funext y; simp [StationaryGaussianSystem.toMPSystem]
    | succ k ih =>
      funext y
      rw [Function.iterate_succ_apply', ih, pow_succ', Subgroup.coe_mul, GS.toMPSystem.act_mul]
  let pastSigma : (Heisenberg3 → ℝ) → (Heisenberg3 → ℝ) → MeasurableSpace (Heisenberg3 → ℝ) :=
    fun _ _ => ⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + 1] y)) ⊤
  have hFpast_le : (⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + 1] y)) ⊤) ≤ MeasurableSpace.pi := by
    refine iSup_le fun k => ?_
    rintro _ ⟨B, -, rfl⟩
    have hm : Measurable (fun y => gridPart (T^[k + 1] y)) := by
      rw [hT_pow (k + 1)]; exact hgrid_meas.comp (GS.mp _).measurable
    exact hm (Set.toFinite B).measurableSet
  -- Chain rule lower bound: `L * condEntropy μ_φ gridPart Fpast ≤ H(joinOver {stepG^0, ..., stepG^{L-1}} gridPart)`.
  have hchain : ∀ L : ℕ,
      (L : ℝ) * condEntropy μ_φ gridPart (⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + 1] y)) ⊤) ≤
        shannonEntropy μ_φ (fun y (c : Fin L) => gridPart (T^[c.1] y)) := by
    intro L
    induction L with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact shannonEntropy_nonneg' μ_φ _
    | succ L ih =>
      let ev : (Fin (L + 1) → (u : F) → Fin (n u)) ≃
          ((u : F) → Fin (n u)) × (Fin L → (u : F) → Fin (n u)) :=
        { toFun := fun f => (f 0, fun c => f c.succ)
          invFun := fun pr => Fin.cons pr.1 pr.2
          left_inv := fun f => by ext c; refine Fin.cases rfl (fun _ => rfl) c
          right_inv := fun ⟨a, f⟩ => by ext <;> simp }
      have hm_fin : ∀ M : ℕ, Measurable (fun y (c : Fin M) => gridPart (T^[c.1] y)) := fun M =>
        measurable_pi_iff.mpr fun c => by rw [hT_pow c.1]; exact hgrid_meas.comp (GS.mp _).measurable
      have hm_shift : Measurable (fun y (c : Fin L) => gridPart (T^[c.1 + 1] y)) :=
        measurable_pi_iff.mpr fun c => by rw [hT_pow (c.1 + 1)]; exact hgrid_meas.comp (GS.mp _).measurable
      have heq_split : shannonEntropy μ_φ (fun y (c : Fin (L + 1)) => gridPart (T^[c.1] y)) =
          shannonEntropy μ_φ (fun y => (gridPart y, fun c : Fin L => gridPart (T^[c.1 + 1] y))) :=
        shannonEntropy_eq_of_equiv μ_φ _ _
          (fun a => (hm_fin (L + 1)) (measurableSet_singleton a))
          (fun b => (hgrid_meas.prodMk hm_shift) (measurableSet_singleton b))
          ev fun y => rfl
      have hshift_eq : shannonEntropy μ_φ (fun y (c : Fin L) => gridPart (T^[c.1 + 1] y)) =
          shannonEntropy μ_φ (fun y (c : Fin L) => gridPart (T^[c.1] y)) := by
        unfold shannonEntropy
        refine Finset.sum_congr rfl fun a _ => ?_
        have hpre : (fun y (c : Fin L) => gridPart (T^[c.1 + 1] y)) ⁻¹' {a} =
            T ⁻¹' ((fun y (c : Fin L) => gridPart (T^[c.1] y)) ⁻¹' {a}) := by
          ext y; simp [Function.iterate_succ_apply]
        rw [hpre, hT_mp.measure_preimage ((hm_fin L) (measurableSet_singleton a)).nullMeasurableSet]
      have hcond_le : condEntropy μ_φ gridPart (⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + 1] y)) ⊤) ≤
          discCondEntropy μ_φ gridPart (fun y (c : Fin L) => gridPart (T^[c.1 + 1] y)) := by
        rw [← condEntropy_comap_eq_discCondEntropy μ_φ gridPart
          (fun y (c : Fin L) => gridPart (T^[c.1 + 1] y))
          (fun a => hgrid_meas (measurableSet_singleton a))
          (fun b => hm_shift (measurableSet_singleton b))]
        refine condEntropy_anti' μ_φ hFpast_le ?_ gridPart (fun a => hgrid_meas (measurableSet_singleton a))
        -- `comap (fun y (c : Fin L) => gridPart (T^[c+1] y)) ⊤ ≤ Fpast`
        have hle_pi : MeasurableSpace.comap (fun y (c : Fin L) => gridPart (T^[c.1 + 1] y)) ⊤ ≤
            ⨆ c : Fin L, MeasurableSpace.comap (fun y => gridPart (T^[c.1 + 1] y)) ⊤ := by
          have htop_eq : (⊤ : MeasurableSpace (Fin L → (u : F) → Fin (n u))) = MeasurableSpace.pi := by
            ext s; simp only [MeasurableSpace.measurableSet_top, true_iff]
            exact (Set.toFinite s).measurableSet
          rw [htop_eq, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
          refine iSup_mono fun c => ?_
          rw [MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono le_top
        exact hle_pi.trans (iSup_le fun c => le_iSup_of_le c.1 le_rfl)
      rw [heq_split]
      have hdef : discCondEntropy μ_φ gridPart (fun y (c : Fin L) => gridPart (T^[c.1 + 1] y)) =
          shannonEntropy μ_φ (fun y => (gridPart y, fun c : Fin L => gridPart (T^[c.1 + 1] y))) -
            shannonEntropy μ_φ (fun y (c : Fin L) => gridPart (T^[c.1 + 1] y)) := rfl
      rw [hshift_eq] at hdef
      push_cast; linarith
  have _ := pastSigma
  -- Identify `H(fun y (c : Fin L) => gridPart (T^[c.1] y))` with `H(joinOver GS.toMPSystem (Zbox L) gridPart)`!
  have hZbox_eq : ∀ L : ℕ,
      shannonEntropy μ_φ (fun y (c : Fin L) => gridPart (T^[c.1] y)) =
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) gridPart) := by
    intro L
    have hZ_inj : Function.Injective (fun c : ℕ => Heisenberg3.Z ^ (c : ℤ)) := fun c₁ c₂ h => by
      dsimp only at h
      rw [Solenoid.heisenberg3_Z_zpow, Solenoid.heisenberg3_Z_zpow] at h
      have hc : (c₁ : ℤ) = (c₂ : ℤ) := congrArg Heisenberg3.c h
      exact_mod_cast hc
    let eF : Fin L ≃ Zbox L :=
      { toFun := fun c => ⟨Heisenberg3.Z ^ (c.1 : ℤ), Finset.mem_image_of_mem _ (Finset.mem_range.mpr c.2)⟩
        invFun := fun g =>
          let c := Classical.choose (Finset.mem_image.mp g.2)
          ⟨c, Finset.mem_range.mp (Classical.choose_spec (Finset.mem_image.mp g.2)).1⟩
        left_inv := fun c => Fin.ext (hZ_inj (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (fun k : ℕ => Heisenberg3.Z ^ (k : ℤ)) (Finset.mem_range.mpr c.2)))).2)
        right_inv := fun g => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp g.2)).2 }
    rcases hσ with hσ1 | hσm1
    · -- `σ = 1`, so `stepG = Z⁻¹`: shift by `Z^{L-1}` (for `L ≥ 1`) to match `Z^0, ..., Z^{L-1}`!
      cases L with
      | zero =>
        unfold shannonEntropy
        have h1 : ∀ a : Fin 0 → (u : F) → Fin (n u),
            ((fun y (c : Fin 0) => gridPart (T^[c.1] y)) ⁻¹' {a}) = Set.univ := fun a => by
          ext y; simp [Subsingleton.elim _ a]
        have hZ0 : Zbox 0 = ∅ := rfl
        have : IsEmpty ↥(Zbox 0) := ⟨fun g => by rw [hZ0] at g; exact Finset.notMem_empty g.1 g.2⟩
        have h2 : ∀ a : ↥(Zbox 0) → (u : F) → Fin (n u),
            ((joinOver GS.toMPSystem (Zbox 0) gridPart) ⁻¹' {a}) = Set.univ := fun a => by
          ext y; simp [Subsingleton.elim _ a]
        simp [h1, h2, Real.negMulLog_one]
      | succ L' =>
        let rev : Fin (L' + 1) ≃ Fin (L' + 1) := Fin.revPerm
        have hshift : shannonEntropy μ_φ (fun y (c : Fin (L' + 1)) => gridPart (T^[c.1] y)) =
            shannonEntropy μ_φ (fun y (c : Fin (L' + 1)) =>
              gridPart (GS.toMPSystem.act (Heisenberg3.Z ^ ((L' - c.1 : ℕ) : ℤ)) y)) := by
          unfold shannonEntropy
          refine Finset.sum_congr rfl fun a _ => ?_
          have hm : MeasurableSet ((fun y (c : Fin (L' + 1)) => gridPart (T^[c.1] y)) ⁻¹' {a}) :=
            (measurable_pi_iff.mpr fun c => by rw [hT_pow c.1]; exact hgrid_meas.comp (GS.mp _).measurable)
              (measurableSet_singleton a)
          have hpre : (fun y (c : Fin (L' + 1)) =>
                gridPart (GS.toMPSystem.act (Heisenberg3.Z ^ ((L' - c.1 : ℕ) : ℤ)) y)) ⁻¹' {a} =
              (GS.toMPSystem.act (Heisenberg3.Z ^ (L' : ℤ))) ⁻¹'
                ((fun y (c : Fin (L' + 1)) => gridPart (T^[c.1] y)) ⁻¹' {a}) := by
            ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
            have hfun : (fun c : Fin (L' + 1) =>
                gridPart (GS.toMPSystem.act (Heisenberg3.Z ^ ((L' - c.1 : ℕ) : ℤ)) y)) =
                fun c : Fin (L' + 1) =>
                  gridPart (T^[c.1] (GS.toMPSystem.act (Heisenberg3.Z ^ (L' : ℤ)) y)) := by
              funext c
              rw [hT_pow c.1, ← GS.toMPSystem.act_mul]
              congr 2
              have hsc : (stepG ^ c.1).1 = Heisenberg3.Z ^ (-(c.1 : ℤ)) := by
                rw [Subgroup.coe_pow, hstep_val, hσ1, ← zpow_natCast, ← zpow_mul]; congr 1; ring
              rw [hsc, ← zpow_add]
              congr 1; have hc := c.2; omega
            rw [hfun]
          rw [hpre, (GS.toMPSystem.mp (Heisenberg3.Z ^ (L' : ℤ))).measure_preimage hm.nullMeasurableSet]
        rw [hshift]
        refine shannonEntropy_eq_of_equiv μ_φ _ _
          (fun a => (measurable_pi_iff.mpr fun c => hgrid_meas.comp (GS.mp _).measurable) (measurableSet_singleton a))
          (fun b => (measurable_joinOver GS.toMPSystem (Zbox (L' + 1)) hgrid_meas) (measurableSet_singleton b))
          (Equiv.piCongrLeft' (fun _ => (u : F) → Fin (n u)) (rev.trans eF)) fun y => ?_
        funext g
        simp only [joinOver, Equiv.piCongrLeft'_apply, Equiv.symm_trans_apply, rev]
        have hg_val : Heisenberg3.Z ^ ((eF.symm g).1 : ℤ) = g.1 := congrArg Subtype.val (eF.apply_symm_apply g)
        have hrev_val : L' - (Fin.revPerm.symm (eF.symm g)).1 = (eF.symm g).1 := by
          simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; have := (eF.symm g).2; omega
        rw [hrev_val, hg_val]
    · -- `σ = -1`, so `stepG = Z`: direct match with `Zbox L`!
      refine shannonEntropy_eq_of_equiv μ_φ _ _
        (fun a => (measurable_pi_iff.mpr fun c => by rw [hT_pow c.1]; exact hgrid_meas.comp (GS.mp _).measurable)
          (measurableSet_singleton a))
        (fun b => (measurable_joinOver GS.toMPSystem (Zbox L) hgrid_meas) (measurableSet_singleton b))
        (Equiv.piCongrLeft' (fun _ => (u : F) → Fin (n u)) eF) fun y => ?_
      funext g
      simp only [joinOver, Equiv.piCongrLeft'_apply]
      rw [hT_pow]
      have hsc : (stepG ^ (eF.symm g).1).1 = g.1 := by
        rw [Subgroup.coe_pow, hstep_val, hσm1, neg_neg, zpow_one, ← zpow_natCast]
        exact congrArg Subtype.val (eF.apply_symm_apply g)
      rw [hsc]
  -- Conclude `condEntropy μ_φ gridPart Fpast ≤ 0` -> `SigmaAlgebraLeAE μ_φ (comap gridPart ⊤) Fpast`!
  have hcond_le0 : condEntropy μ_φ gridPart (⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + 1] y)) ⊤) ≤ 0 := by
    have htend : Tendsto (fun L : ℕ => ((Zbox L).card : ℝ)⁻¹ *
        shannonEntropy μ_φ (joinOver GS.toMPSystem (Zbox L) gridPart)) atTop (𝓝 0) :=
      tendsto_Zbox_gridPart_zero hsing hsym hreal GS F n q hq
    refine ge_of_tendsto htend (eventually_ge_atTop 1 |>.mono fun L hL => ?_)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [Zbox_card L, ← hZbox_eq L]
    have h1 := mul_le_mul_of_nonneg_left (hchain L) (inv_nonneg.mpr hL_pos.le)
    rwa [inv_mul_cancel_left₀ hL_pos.ne'] at h1
  have hstep_ae : SigmaAlgebraLeAE μ_φ (MeasurableSpace.comap gridPart ⊤)
      (⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + 1] y)) ⊤) :=
    condEntropy_le_zero_imp_sigmaAlgebraLeAE μ_φ hFpast_le gridPart
      (fun a => hgrid_meas (measurableSet_singleton a)) hcond_le0
  -- Iterate `N` times: `comap gridPart ⊤ ≤_{ae} ⨆ k, comap (gridPart ∘ T^[k + N]) ⊤` for every `N ≥ 1`.
  have hiter : ∀ N : ℕ, SigmaAlgebraLeAE μ_φ (MeasurableSpace.comap gridPart ⊤)
      (⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + N + 1] y)) ⊤) := by
    intro N
    induction N with
    | zero => simpa only [add_zero] using hstep_ae
    | succ N ih =>
      refine sigmaAlgebraLeAE_trans ih (sigmaAlgebraLeAE_iSup_left fun k => ?_)
      have hpull : SigmaAlgebraLeAE μ_φ
          (MeasurableSpace.comap (T^[k + N + 1]) (MeasurableSpace.comap gridPart ⊤))
          (MeasurableSpace.comap (T^[k + N + 1])
            (⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + 1] y)) ⊤)) := by
        have hmp_k : MeasurePreserving (T^[k + N + 1]) μ_φ μ_φ := by
          rw [hT_pow (k + N + 1)]; exact GS.mp _
        exact sigmaAlgebraLeAE_comap_mp hmp_k hstep_ae
      have hlhs_eq : MeasurableSpace.comap (T^[k + N + 1]) (MeasurableSpace.comap gridPart ⊤) =
          MeasurableSpace.comap (fun y => gridPart (T^[k + N + 1] y)) ⊤ := by
        rw [MeasurableSpace.comap_comp]; rfl
      have hrhs_le : MeasurableSpace.comap (T^[k + N + 1])
          (⨆ r : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[r + 1] y)) ⊤) ≤
          ⨆ j : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[j + (N + 1) + 1] y)) ⊤ := by
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun r => ?_
        rw [MeasurableSpace.comap_comp]
        have hcomp : (fun y => gridPart (T^[r + 1] y)) ∘ T^[k + N + 1] =
            fun y => gridPart (T^[(r + k) + (N + 1) + 1] y) := by
          funext y; dsimp only [Function.comp_apply]
          rw [← Function.iterate_add_apply]
          congr 2; omega
        rw [hcomp]
        exact le_iSup_of_le (r + k) le_rfl
      rw [hlhs_eq] at hpull
      exact fun s hs => by rcases hpull s hs with ⟨t, ht, h0⟩; exact ⟨t, hrhs_le t ht, h0⟩
  -- For EVERY `m : ℤ`, `comap gridPart ⊤ ≤_{ae} partitionHalfSpace GS.toMPSystem H φH gridPart m`.
  have hle_half : ∀ m : ℤ, SigmaAlgebraLeAE μ_φ (MeasurableSpace.comap gridPart ⊤)
      (partitionHalfSpace GS.toMPSystem H φH gridPart m) := by
    intro m
    let N : ℕ := Int.toNat (-m)
    refine sigmaAlgebraLeAE_trans (hiter N) ?_
    have hle : (⨆ k : ℕ, MeasurableSpace.comap (fun y => gridPart (T^[k + N + 1] y)) ⊤) ≤
        partitionHalfSpace GS.toMPSystem H φH gridPart m := by
      refine iSup_le fun k => ?_
      have hpow_g : (fun y => gridPart (T^[k + N + 1] y)) =
          fun y => gridPart (GS.toMPSystem.act ((stepG ^ (k + N + 1)).1) y) := by
        funext y; rw [hT_pow (k + N + 1)]
      rw [hpow_g]
      have heval : evalInt φH (stepG ^ (k + N + 1)) ≤ m := by
        have h1 : evalInt φH (stepG ^ (k + N + 1)) = ((k + N + 1 : ℕ) : ℤ) * evalInt φH stepG := by
          unfold evalInt; rw [map_pow, toAdd_pow, nsmul_eq_mul]
        rw [h1]
        have h2 : ((k + N + 1 : ℕ) : ℤ) * evalInt φH stepG ≤ -((k + N + 1 : ℕ) : ℤ) := by nlinarith
        have hN_ge : -m ≤ (N : ℤ) := by dsimp [N]; omega
        have hkN : (N : ℤ) ≤ ((k + N + 1 : ℕ) : ℤ) := by omega
        linarith
      exact le_iSup₂_of_le (stepG ^ (k + N + 1)) heval le_rfl
    exact fun s hs => ⟨s, hle s hs, by simp⟩
  -- Upgrade to `partitionHalfSpaceTail` via `limsup` of a.e.-approximants `B_{-k}`.
  have hle_tail : SigmaAlgebraLeAE μ_φ (MeasurableSpace.comap gridPart ⊤)
      (partitionHalfSpaceTail GS.toMPSystem H φH gridPart) := by
    intro s hs
    have hex_m : ∀ k : ℕ, ∃ B : Set (Heisenberg3 → ℝ),
        (partitionHalfSpace GS.toMPSystem H φH gridPart (-(k : ℤ))).MeasurableSet' B ∧
        μ_φ (symmDiff s B) = 0 := fun k => hle_half (-(k : ℤ)) s hs
    choose B hBm hB0 using hex_m
    let B_tail : Set (Heisenberg3 → ℝ) := ⋂ k : ℕ, ⋃ j : ℕ, B (k + j)
    refine ⟨B_tail, ?_, ?_⟩
    · change @MeasurableSet _ (⨅ m : ℤ, partitionHalfSpace GS.toMPSystem H φH gridPart m) B_tail
      rw [MeasurableSpace.measurableSet_iInf]
      intro m
      let K₀ : ℕ := Int.toNat (-m)
      have hB_eq : B_tail = ⋂ k : ℕ, ⋃ j : ℕ, B (k + K₀ + j) := by
        ext y; simp only [B_tail, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · intro h k; exact h (k + K₀)
        · intro h k
          obtain ⟨j, hj⟩ := h k
          exact ⟨K₀ + j, by convert hj using 2; omega⟩
      rw [hB_eq]
      have hmono : ∀ k j : ℕ, partitionHalfSpace GS.toMPSystem H φH gridPart (-((k + K₀ + j : ℕ) : ℤ)) ≤
          partitionHalfSpace GS.toMPSystem H φH gridPart m := fun k j =>
        iSup₂_le fun g hg => le_iSup₂_of_le g (by dsimp [K₀] at hg ⊢; omega) le_rfl
      refine @MeasurableSet.iInter _ _ (partitionHalfSpace GS.toMPSystem H φH gridPart m) _ _ fun k =>
        @MeasurableSet.iUnion _ _ (partitionHalfSpace GS.toMPSystem H φH gridPart m) _ _ fun j =>
          hmono k j _ (hBm (k + K₀ + j))
    · have hsub : symmDiff s B_tail ⊆ ⋃ n : ℕ, symmDiff s (B n) := by
        intro y hy
        simp only [Set.mem_symmDiff, B_tail, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hy ⊢
        rcases hy with ⟨hys, ⟨k, hnot⟩⟩ | ⟨hall, hnot⟩
        · exact ⟨k + 0, Or.inl ⟨hys, hnot 0⟩⟩
        · obtain ⟨j, hj⟩ := hall 0
          exact ⟨0 + j, Or.inr ⟨hj, hnot⟩⟩
      exact measure_mono_null hsub (measure_iUnion_null hB0)
  -- `partitionHalfSpaceTail` is `H`-invariant, so `comap (gridPart ∘ act g) ⊤ ≤_{ae} partitionHalfSpaceTail` for all `g : H`.
  have htail_inv : ∀ g : H,
      MeasurableSpace.comap (GS.toMPSystem.act g.1) (partitionHalfSpaceTail GS.toMPSystem H φH gridPart) ≤
        partitionHalfSpaceTail GS.toMPSystem H φH gridPart := by
    intro g
    refine le_iInf fun m => ?_
    have h1 : MeasurableSpace.comap (GS.toMPSystem.act g.1) (partitionHalfSpaceTail GS.toMPSystem H φH gridPart) ≤
        MeasurableSpace.comap (GS.toMPSystem.act g.1)
          (partitionHalfSpace GS.toMPSystem H φH gridPart (m - evalInt φH g)) :=
      MeasurableSpace.comap_mono (iInf_le _ (m - evalInt φH g))
    refine h1.trans ?_
    unfold partitionHalfSpace
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun h => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hh => ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : (fun y => gridPart (GS.toMPSystem.act h.1 y)) ∘ GS.toMPSystem.act g.1 =
        fun y => gridPart (GS.toMPSystem.act (h * g).1 y) := by
      funext y; simp [GS.toMPSystem.act_mul]
    rw [hcomp]
    have hhg : evalInt φH (h * g) ≤ m := by
      have : evalInt φH (h * g) = evalInt φH h + evalInt φH g := by
        unfold evalInt; rw [map_mul, toAdd_mul]
      omega
    exact le_iSup₂_of_le (h * g) hhg le_rfl
  have hle_bwd : SigmaAlgebraLeAE μ_φ
      (⨆ g : H, MeasurableSpace.comap
        (fun y : Heisenberg3 → ℝ => gridPart (GS.toMPSystem.act g.1 y)) ⊤)
      (partitionHalfSpaceTail GS.toMPSystem H φH gridPart) := by
    refine sigmaAlgebraLeAE_iSup_left fun g => ?_
    have hpull := sigmaAlgebraLeAE_comap_mp (GS.toMPSystem.mp g.1) hle_tail
    have hlhs : MeasurableSpace.comap (GS.toMPSystem.act g.1) (MeasurableSpace.comap gridPart ⊤) =
        MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => gridPart (GS.toMPSystem.act g.1 y)) ⊤ := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hlhs] at hpull
    exact fun s hs => by rcases hpull s hs with ⟨t, ht, h0⟩; exact ⟨t, htail_inv g t ht, h0⟩
  exact ⟨hle_fwd, hle_bwd⟩

/-! ## Section 4: `Heisenberg3` torsion-freeness, symmetric generating set, and Theorem 8(c) -/

theorem heisenberg3_torsion_free (g : Heisenberg3) (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  rcases hfin with ⟨n, hn, hgn⟩
  have ha_pow : ∀ m : ℕ, (g ^ m).a = (m : ℤ) * g.a ∧ (g ^ m).b = (m : ℤ) * g.b := fun m => by
    induction m with
    | zero => exact ⟨by simp; rfl, by simp; rfl⟩
    | succ m ih =>
      rw [pow_succ]
      constructor
      · change (g ^ m).a + g.a = ((m + 1 : ℕ) : ℤ) * g.a; rw [ih.1]; push_cast; ring
      · change (g ^ m).b + g.b = ((m + 1 : ℕ) : ℤ) * g.b; rw [ih.2]; push_cast; ring
  have h1a : (n : ℤ) * g.a = 0 := by rw [← (ha_pow n).1, hgn]; rfl
  have h1b : (n : ℤ) * g.b = 0 := by rw [← (ha_pow n).2, hgn]; rfl
  have hn_ne : (n : ℤ) ≠ 0 := by omega
  have ha0 : g.a = 0 := (mul_eq_zero.mp h1a).resolve_left hn_ne
  have hb0 : g.b = 0 := (mul_eq_zero.mp h1b).resolve_left hn_ne
  have hc_pow : ∀ m : ℕ, (g ^ m).c = (m : ℤ) * g.c := fun m => by
    induction m with
    | zero => simp; rfl
    | succ m ih =>
      rw [pow_succ]
      change (g ^ m).c + g.c - (g ^ m).b * g.a = ((m + 1 : ℕ) : ℤ) * g.c
      rw [ih, ha0]; push_cast; ring
  have h1c : (n : ℤ) * g.c = 0 := by rw [← hc_pow n, hgn]; rfl
  have hc0 : g.c = 0 := (mul_eq_zero.mp h1c).resolve_left hn_ne
  exact hg (Heisenberg3.ext ha0 hb0 hc0)

theorem heisenberg3_isSymmetricGenSet : IsSymmetricGenSet Heisenberg3.stdGenSet := by
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [Heisenberg3.stdGenSet, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [Subgroup.eq_top_iff']
    intro g
    have hg_eq : g = Heisenberg3.U ^ g.a * Heisenberg3.V ^ g.b * Heisenberg3.Z ^ g.c := by
      rw [Solenoid.heisenberg3_U_zpow, Solenoid.heisenberg3_V_zpow, Solenoid.heisenberg3_Z_zpow]
      apply Heisenberg3.ext
      · change g.a = (g.a + 0) + 0; ring
      · change g.b = (0 + g.b) + 0; ring
      · change g.c = (0 + 0 - 0 * 0) + g.c - (0 + g.b) * 0; ring
    rw [hg_eq]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [Heisenberg3.stdGenSet])) _
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [Heisenberg3.stdGenSet])) _
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [Heisenberg3.stdGenSet])) _

/-- Theorem 8(c) assembled from `GaussianSepRiesz`, `GaussianSepSzego`, `GaussianSep`, and `thm_gaussian_b`. -/
theorem thm_gaussian_c_of
    (h_gaussian_b :
      ∀ (_ : HostKraNilsequenceCriterion) (_ : LeibmanNilsequenceLimit)
        {c : ℕ} {G : Type} [Group G] {φ : G → ℝ} {μ_φ : Measure (G → ℝ)}
        (_ : IsNilpotentOfStep c G) (_ : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
        (Sgen : Finset G) (_ : IsSymmetricGenSet Sgen)
        (GS : StationaryGaussianSystem G φ μ_φ)
        (C_φ α : ℝ) (_ : 0 < C_φ) (_ : 0 < α)
        (_ : ∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α))
        {k : ℕ} (_ : k = 2 ∨ (c ≤ 2 ∧ 2 ≤ k))
        (T : Fin k → G) (_ : Function.Injective T) (_ : ∀ m, T m ≠ 1)
        (f : Fin k → (G → ℝ) → ℂ) (_ : ∀ m, Measurable (f m))
        (_ : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C),
        ∀ᵐ x ∂μ_φ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
            Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T f x)) atTop
              (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ_φ) * L)))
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
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBox = 0 ∧
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBoxUZ = 0 ∧
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBoxVZ = 0 ∧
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
        (∀ (H : Subgroup Heisenberg3), (H = Heisenberg3.subUZ ∨ H = Heisenberg3.subVZ) →
          ∀ (φH : IntHom H),
            (∃ hZ : Heisenberg3.Z ∈ H, evalInt φH ⟨Heisenberg3.Z, hZ⟩ ≠ 0) →
            ∀ (u₀ : Heisenberg3),
              SigmaAlgebraLeAE μ_φ
                (MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y u₀) inferInstance)
                (⨅ m : ℤ, ⨆ (g : H) (_ : evalInt φH g ≤ m),
                  MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y (g.1⁻¹ * u₀))
                    inferInstance)) ∧
        (HostKraNilsequenceCriterion → LeibmanNilsequenceLimit →
          ∀ {k : ℕ}, 2 ≤ k → ∀ (T : Fin k → Heisenberg3),
            Function.Injective T → (∀ m, T m ≠ 1) →
            ∀ (f : Fin k → (Heisenberg3 → ℝ) → ℂ),
              (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
              ∀ᵐ x ∂μ_φ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
                ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
                  Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T f x)) atTop
                    (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ_φ) * L)))) := by
  obtain ⟨ν, C_ν, hν_prob, hsing, hC_ν_pos, _, hprops⟩ := exists_riesz_measure α hα0 hα1
  have hsym : ∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n := fun n => (hprops n).1
  have hreal : ∀ n : ℤ, (torusFourierCoeff ν n).im = 0 := fun n => (hprops n).2.1
  have hdecay_ν : ∀ n : ℤ, ‖torusFourierCoeff ν n‖ ≤ C_ν * (Real.log (2 + (|n| : ℝ))) ^ (-α) :=
    fun n => (hprops n).2.2
  have hspd : IsSymmPosDef (heisRieszCov ν) := isSymmPosDef_heisRieszCov ν hsym hreal
  obtain ⟨C_φ, hC_φ_pos, hdecay_φ⟩ := heisRieszCov_wordLength_decay hC_ν_pos hα0 hdecay_ν
  have hex_GS := exists_stationaryGaussianSystem (heisRieszCov ν) hspd
  refine ⟨ν, C_ν, C_φ, hν_prob, hsing, hC_ν_pos, hC_φ_pos, hprops, hspd, hdecay_φ, hex_GS, ?_⟩
  intro μ_φ GS
  rcases thm_gaussian_c_part_i hsing hsym hreal GS with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · intro H _ φH ⟨hZ, hφZ⟩ F n q hq
    exact thm_gaussian_c_part_iia hsing hsym hreal GS H φH hZ hφZ F n q hq
  · intro H _ φH ⟨hZ, hφZ⟩ u₀
    exact thm_gaussian_c_part_iib hsing hsym hreal GS H φH hZ hφZ u₀
  · intro hHK hLeib k hk T hTinj hTne f hfm hfb
    exact h_gaussian_b hHK hLeib Witnesses.heisenberg3_isNilpotentOfStep2 heisenberg3_torsion_free
      Heisenberg3.stdGenSet heisenberg3_isSymmetricGenSet GS C_φ α hC_φ_pos hα0 hdecay_φ
      (Or.inr ⟨le_rfl, hk⟩) T hTinj hTne f hfm hfb

end NilpotentGowers.Proofs.GaussianSep
