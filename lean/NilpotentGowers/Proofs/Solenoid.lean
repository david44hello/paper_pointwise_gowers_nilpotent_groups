-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
public import NilpotentGowers.Witnesses
@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs.Solenoid

/-! ## Section 1: Basic algebra, topology, and Haar measure properties of `Solenoid6` and `Heisenberg3` -/

local instance instSecondCountableAddCircle : SecondCountableTopology (AddCircle (1 : ℝ)) :=
  (QuotientAddGroup.isOpenQuotientMap_mk).secondCountableTopology

local instance instSecondCountableSolenoid6 : SecondCountableTopology Solenoid6 :=
  TopologicalSpace.secondCountableTopology_induced Solenoid6 (ℕ → AddCircle (1 : ℝ)) Subtype.val

/-- Permutation of `Solenoid6` induced by `solenoidAlpha2`. -/
abbrev perm2 : Equiv.Perm Solenoid6 := solenoidAlpha2.toEquiv

/-- Permutation of `Solenoid6` induced by `solenoidAlpha3`. -/
abbrev perm3 : Equiv.Perm Solenoid6 := solenoidAlpha3.toEquiv

theorem solenoidAct_eq (g : Heisenberg3) (x : ℤ → Solenoid6) (k : ℤ) :
    solenoidAct g x k =
      (perm3 ^ g.b) ((perm2 ^ (g.c - g.b * (k - g.a))) (x (k - g.a))) := rfl

theorem commute_perm2_perm3 : Commute perm2 perm3 := by
  ext t j
  change (2 : ℕ) • ((3 : ℕ) • t.1 j) = (3 : ℕ) • ((2 : ℕ) • t.1 j)
  rw [smul_comm]

theorem perm23_zpow_comm (a b : ℤ) (t : Solenoid6) :
    (perm2 ^ a) ((perm3 ^ b) t) = (perm3 ^ b) ((perm2 ^ a) t) := by
  have h := (commute_perm2_perm3.zpow_left a).zpow_right b
  exact Equiv.congr_fun h t

theorem perm2_zpow_add (a b : ℤ) (t : Solenoid6) :
    (perm2 ^ a) ((perm2 ^ b) t) = (perm2 ^ (a + b)) t := by
  rw [zpow_add]; rfl

theorem perm3_zpow_add (a b : ℤ) (t : Solenoid6) :
    (perm3 ^ a) ((perm3 ^ b) t) = (perm3 ^ (a + b)) t := by
  rw [zpow_add]; rfl

theorem solenoid_pow6_smul (t : Solenoid6) (j : ℕ) :
    ∀ d : ℕ, (6 ^ d : ℕ) • t.1 (j + d) = t.1 j
  | 0 => by simp
  | d + 1 => by
      calc (6 ^ (d + 1) : ℕ) • t.1 (j + (d + 1))
          = (6 ^ d * 6 : ℕ) • t.1 ((j + d) + 1) := by rw [pow_succ, Nat.add_assoc]
        _ = (6 ^ d : ℕ) • ((6 : ℕ) • t.1 ((j + d) + 1)) := by rw [mul_smul]
        _ = (6 ^ d : ℕ) • t.1 (j + d) := by rw [t.2 (j + d)]
        _ = t.1 j := solenoid_pow6_smul t j d

theorem perm2_npow_apply (v : ℕ) :
    ∀ (t : Solenoid6) (j : ℕ), ((perm2 ^ v) t).1 j = (2 ^ v : ℕ) • t.1 j := by
  induction v with
  | zero => intro t j; simp
  | succ v ih =>
      intro t j
      rw [pow_succ, Equiv.Perm.mul_apply, ih (perm2 t) j]
      change (2 ^ v : ℕ) • ((2 : ℕ) • t.1 j) = (2 ^ (v + 1) : ℕ) • t.1 j
      rw [← mul_smul, ← pow_succ]

theorem perm3_npow_apply (u : ℕ) :
    ∀ (t : Solenoid6) (j : ℕ), ((perm3 ^ u) t).1 j = (3 ^ u : ℕ) • t.1 j := by
  induction u with
  | zero => intro t j; simp
  | succ u ih =>
      intro t j
      rw [pow_succ, Equiv.Perm.mul_apply, ih (perm3 t) j]
      change (3 ^ u : ℕ) • ((3 : ℕ) • t.1 j) = (3 ^ (u + 1) : ℕ) • t.1 j
      rw [← mul_smul, ← pow_succ]

theorem perm32_npow_apply (u v : ℕ) (t : Solenoid6) (j : ℕ) :
    ((perm3 ^ u) ((perm2 ^ v) t)).1 j = (3 ^ u * 2 ^ v : ℕ) • t.1 j := by
  rw [perm3_npow_apply, perm2_npow_apply, ← mul_smul]

theorem perm23_inv_apply (t : Solenoid6) (i : ℕ) :
    ((perm2⁻¹ * perm3⁻¹) t).1 i = t.1 (i + 1) := by
  change (3 : ℕ) • ((2 : ℕ) • t.1 (i + 2)) = t.1 (i + 1)
  rw [← mul_smul]
  exact t.2 (i + 1)

theorem perm23_neg_npow_apply :
    ∀ (d : ℕ) (t : Solenoid6) (i : ℕ),
      ((perm2 ^ (-(d : ℤ))) ((perm3 ^ (-(d : ℤ))) t)).1 i = t.1 (i + d)
  | 0, t, i => by simp
  | d + 1, t, i => by
      have h1 : (-(↑(d + 1) : ℤ)) = -(d : ℤ) + (-1 : ℤ) := by omega
      rw [h1, zpow_add, zpow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      rw [perm23_zpow_comm (-1 : ℤ) (-(d : ℤ))]
      rw [perm23_neg_npow_apply d ((perm2 ^ (-1 : ℤ)) ((perm3 ^ (-1 : ℤ)) t)) i]
      rw [zpow_neg_one, zpow_neg_one, ← Equiv.Perm.mul_apply, perm23_inv_apply, Nat.add_assoc]

theorem addEquiv_npow_map_add (e : Solenoid6 ≃+ Solenoid6) :
    ∀ (n : ℕ) (x y : Solenoid6), (e.toEquiv ^ n) (x + y) = (e.toEquiv ^ n) x + (e.toEquiv ^ n) y
  | 0, x, y => by simp
  | n + 1, x, y => by
      rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change (e.toEquiv ^ n) (e (x + y)) = (e.toEquiv ^ n) (e x) + (e.toEquiv ^ n) (e y)
      rw [e.map_add, addEquiv_npow_map_add e n]

theorem addEquiv_zpow_map_add (e : Solenoid6 ≃+ Solenoid6) (m : ℤ) (x y : Solenoid6) :
    (e.toEquiv ^ m) (x + y) = (e.toEquiv ^ m) x + (e.toEquiv ^ m) y := by
  cases m with
  | ofNat n =>
      simpa using addEquiv_npow_map_add e n x y
  | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact addEquiv_npow_map_add e.symm (n + 1) x y

theorem continuous_solenoidAlpha2 : Continuous solenoidAlpha2 := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact (continuous_nsmul (2 : ℕ)).comp ((continuous_apply j).comp continuous_subtypeVal)

theorem continuous_solenoidAlpha2_symm : Continuous solenoidAlpha2.symm := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact (continuous_nsmul (3 : ℕ)).comp ((continuous_apply (j + 1)).comp continuous_subtypeVal)

theorem continuous_solenoidAlpha3 : Continuous solenoidAlpha3 := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact (continuous_nsmul (3 : ℕ)).comp ((continuous_apply j).comp continuous_subtypeVal)

theorem continuous_solenoidAlpha3_symm : Continuous solenoidAlpha3.symm := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact (continuous_nsmul (2 : ℕ)).comp ((continuous_apply (j + 1)).comp continuous_subtypeVal)

theorem continuous_perm_npow {e : Equiv.Perm Solenoid6} (he : Continuous e) :
    ∀ n : ℕ, Continuous (e ^ n)
  | 0 => continuous_id
  | n + 1 => by
      rw [pow_succ]
      exact (continuous_perm_npow he n).comp he

theorem continuous_perm_zpow {e : Equiv.Perm Solenoid6}
    (he : Continuous e) (hes : Continuous e.symm) (m : ℤ) :
    Continuous (e ^ m) := by
  cases m with
  | ofNat n =>
      simpa using continuous_perm_npow he n
  | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact continuous_perm_npow hes (n + 1)

/-- Bundled topological additive automorphism `(α_3^b ∘ α_2^a)` on `Solenoid6`. -/
def solenoidContAut (a b : ℤ) : Solenoid6 ≃ₜ+ Solenoid6 where
  toEquiv := (perm3 ^ b) * (perm2 ^ a)
  map_add' x y := by
    change (perm3 ^ b) ((perm2 ^ a) (x + y)) =
      (perm3 ^ b) ((perm2 ^ a) x) + (perm3 ^ b) ((perm2 ^ a) y)
    rw [addEquiv_zpow_map_add solenoidAlpha2 a x y, addEquiv_zpow_map_add solenoidAlpha3 b]
  continuous_toFun :=
    (continuous_perm_zpow continuous_solenoidAlpha3 continuous_solenoidAlpha3_symm b).comp
      (continuous_perm_zpow continuous_solenoidAlpha2 continuous_solenoidAlpha2_symm a)
  continuous_invFun := by
    let p : Equiv.Perm Solenoid6 := ((perm3 ^ b) * (perm2 ^ a))⁻¹
    change Continuous ⇑p
    have hp : p = (perm2 ^ (-a)) * (perm3 ^ (-b)) := by
      simp only [p, mul_inv_rev, zpow_neg]
    rw [hp]
    exact (continuous_perm_zpow continuous_solenoidAlpha2 continuous_solenoidAlpha2_symm (-a)).comp
      (continuous_perm_zpow continuous_solenoidAlpha3 continuous_solenoidAlpha3_symm (-b))

theorem solenoidContAut_apply (a b : ℤ) (t : Solenoid6) :
    solenoidContAut a b t = (perm3 ^ b) ((perm2 ^ a) t) := rfl

theorem measurePreserving_solenoidContAut (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] (a b : ℤ) :
    MeasurePreserving (solenoidContAut a b) ν ν where
  measurable := (solenoidContAut a b).continuous.measurable
  map_eq := by
    have hchar := addEquivAddHaarChar_smul_map ν (solenoidContAut a b)
    rw [addEquivAddHaarChar_eq_one_of_compactSpace (solenoidContAut a b), one_smul] at hchar
    exact hchar

theorem measurePreserving_solenoidAct_of_haar (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] (g : Heisenberg3) :
    MeasurePreserving (solenoidAct g)
      (Measure.infinitePi (fun _ : ℤ => ν)) (Measure.infinitePi (fun _ : ℤ => ν)) := by
  let μ := Measure.infinitePi (fun _ : ℤ => ν)
  have hdecomp : solenoidAct g =
      (fun (y : ℤ → Solenoid6) (k : ℤ) => solenoidContAut (g.c - g.b * (k - g.a)) g.b (y k)) ∘
        (fun (x : ℤ → Solenoid6) (k : ℤ) => x (k - g.a)) := by
    funext x k
    rfl
  rw [hdecomp]
  have hshift : MeasurePreserving (fun (x : ℤ → Solenoid6) (k : ℤ) => x (k - g.a)) μ μ := by
    refine ⟨by fun_prop, ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj sub_left_injective
  have hcoord_meas : ∀ k : ℤ,
      Measurable (solenoidContAut (g.c - g.b * (k - g.a)) g.b) :=
    fun k => (solenoidContAut _ _).continuous.measurable
  have hcoord : MeasurePreserving
      (fun (y : ℤ → Solenoid6) (k : ℤ) => solenoidContAut (g.c - g.b * (k - g.a)) g.b (y k)) μ μ := by
    refine ⟨measurable_pi_iff.mpr fun k => (hcoord_meas k).comp (measurable_pi_apply k), ?_⟩
    rw [Measure.infinitePi_map_pi _ hcoord_meas]
    congr 1; funext k
    exact (measurePreserving_solenoidContAut ν (g.c - g.b * (k - g.a)) g.b).map_eq
  exact hcoord.comp hshift

/-- The `MPSystem` on `(ℤ → Solenoid6, Measure.infinitePi (fun _ => ν))` for any probability
Haar measure `ν` on `Solenoid6`. -/
def solenoidMPSystemOfHaar (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    MPSystem Heisenberg3 (ℤ → Solenoid6) (Measure.infinitePi (fun _ : ℤ => ν)) where
  isProb := inferInstance
  act := solenoidAct
  act_one := Witnesses.heisenberg3_solenoidAct_one
  act_mul := Witnesses.heisenberg3_solenoidAct_mul
  mp := measurePreserving_solenoidAct_of_haar ν

/-- One-parameter dense ray `r ↦ (r / 6^j mod 1)_{j ≥ 0}` in `Solenoid6`. -/
def solenoidRay (r : ℝ) : Solenoid6 :=
  ⟨fun j => ((r / (6 : ℝ) ^ j : ℝ) : AddCircle (1 : ℝ)), fun j => by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    rw [pow_succ]
    have h6 : ((6 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp
    ring⟩

theorem solenoidRay_ne_zero_of_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    solenoidRay r ≠ 0 := by
  intro h
  have h0 : (solenoidRay r).1 0 = 0 := congrFun (congrArg Subtype.val h) 0
  simp only [solenoidRay, pow_zero, div_one] at h0
  rw [AddCircle.coe_eq_zero_iff] at h0
  rcases h0 with ⟨n, hn⟩
  rw [zsmul_eq_mul, mul_one] at hn
  have hlt1 : (n : ℝ) < 1 := by linarith
  have hgt0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : n < 1 := by exact_mod_cast hlt1
  have hn0 : 0 < n := by exact_mod_cast hgt0
  omega

theorem nat_pow32_eq_imp {p q M : ℕ} (h : 3 ^ p * 2 ^ q = 3 ^ M * 2 ^ M) :
    p = M ∧ q = M := by
  have hp_le : p ≤ M := by
    by_contra hlt
    rw [not_le] at hlt
    have hdvd : 3 ^ (M + 1) ∣ 3 ^ M * 2 ^ M := by
      have hsub : 3 ^ (M + 1) ∣ 3 ^ p := pow_dvd_pow 3 hlt
      rw [← h]
      exact dvd_mul_of_dvd_left hsub (2 ^ q)
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero M (by decide))] at hdvd
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by decide)
  have hM_le : M ≤ p := by
    by_contra hlt
    rw [not_le] at hlt
    have hdvd : 3 ^ (p + 1) ∣ 3 ^ p * 2 ^ q := by
      have hsub : 3 ^ (p + 1) ∣ 3 ^ M := pow_dvd_pow 3 hlt
      rw [h]
      exact dvd_mul_of_dvd_left hsub (2 ^ M)
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero p (by decide))] at hdvd
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by decide)
  have hp : p = M := le_antisymm hp_le hM_le
  rcases hp with rfl
  have hq_eq : 2 ^ q = 2 ^ p :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero p (by decide))) h
  exact ⟨rfl, Nat.pow_right_injective (by decide) hq_eq⟩

/-- Faithfulness of `solenoidAct` on `ℤ → Solenoid6`. -/
theorem solenoidAct_faithful (g : Heisenberg3) (h : ∀ x, solenoidAct g x = x) : g = 1 := by
  let tStar : Solenoid6 := solenoidRay (1 / 6)
  have htStar : tStar ≠ 0 := solenoidRay_ne_zero_of_Ioo (by norm_num) (by norm_num)
  have ha : g.a = 0 := by
    by_contra hne
    let x₀ : ℤ → Solenoid6 := fun k => if k = 0 then tStar else 0
    have hx := congrFun (h x₀) g.a
    rw [solenoidAct_eq] at hx
    simp only [x₀, sub_self, ↓reduceIte, hne] at hx
    have hx' : (solenoidContAut (g.c - g.b * 0) g.b) tStar = 0 := hx
    exact htStar ((solenoidContAut (g.c - g.b * 0) g.b).toAddEquiv.map_eq_zero_iff.mp hx')
  have hx0 := congrFun (h (fun _ => tStar)) 0
  rw [solenoidAct_eq, ha, sub_zero, mul_zero, sub_zero] at hx0
  let M : ℕ := g.b.natAbs + g.c.natAbs
  have hbM : 0 ≤ g.b + (M : ℤ) := by omega
  have hcM : 0 ≤ g.c + (M : ℤ) := by omega
  let p : ℕ := (g.b + (M : ℤ)).toNat
  let q : ℕ := (g.c + (M : ℤ)).toNat
  have hp : (p : ℤ) = g.b + (M : ℤ) := Int.toNat_of_nonneg hbM
  have hq : (q : ℤ) = g.c + (M : ℤ) := Int.toNat_of_nonneg hcM
  have hpow : (perm3 ^ p) ((perm2 ^ q) tStar) =
      (perm3 ^ M) ((perm2 ^ M) tStar) := by
    have h1 := congrArg (fun u => (perm3 ^ M) ((perm2 ^ M) u)) hx0
    have lhs_eq : (perm3 ^ M) ((perm2 ^ M)
        ((perm3 ^ g.b) ((perm2 ^ g.c) tStar))) =
        (perm3 ^ p) ((perm2 ^ q) tStar) := by
      change (perm3 ^ (M : ℤ)) ((perm2 ^ (M : ℤ))
        ((perm3 ^ g.b) ((perm2 ^ g.c) tStar))) =
        (perm3 ^ (p : ℤ)) ((perm2 ^ (q : ℤ)) tStar)
      rw [perm23_zpow_comm (M : ℤ) g.b, perm3_zpow_add, perm2_zpow_add]
      have hp' : (M : ℤ) + g.b = (p : ℤ) := by omega
      have hq' : (M : ℤ) + g.c = (q : ℤ) := by omega
      rw [hp', hq']
    rwa [lhs_eq] at h1
  let j : ℕ := p + q + 2 * M
  have hj := congrFun (congrArg Subtype.val hpow) j
  rw [perm32_npow_apply, perm32_npow_apply] at hj
  simp only [tStar, solenoidRay, ← AddCircle.coe_nsmul, nsmul_eq_mul] at hj
  have hlt_pq : ((3 ^ p * 2 ^ q : ℕ) : ℝ) * (1 / 6 / (6 : ℝ) ^ j) < 1 := by
    have hle1 : 3 ^ p * 2 ^ q ≤ 6 ^ (p + q) := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 6) p)
        (Nat.pow_le_pow_left (by decide : 2 ≤ 6) q)
    have hlt1 : (6 ^ (p + q) : ℕ) < 6 ^ (j + 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hreal : ((3 ^ p * 2 ^ q : ℕ) : ℝ) < (6 : ℝ) ^ (j + 1) := by
      exact_mod_cast (lt_of_le_of_lt hle1 hlt1)
    have hpos : (0 : ℝ) < (6 : ℝ) ^ (j + 1) := by positivity
    calc ((3 ^ p * 2 ^ q : ℕ) : ℝ) * (1 / 6 / (6 : ℝ) ^ j)
        = ((3 ^ p * 2 ^ q : ℕ) : ℝ) / (6 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
      _ < 1 := (div_lt_one hpos).mpr hreal
  have hlt_M : ((3 ^ M * 2 ^ M : ℕ) : ℝ) * (1 / 6 / (6 : ℝ) ^ j) < 1 := by
    have hle1 : 3 ^ M * 2 ^ M ≤ 6 ^ (2 * M) := by
      have h6M : 6 ^ (2 * M) = 6 ^ M * 6 ^ M := by rw [two_mul, pow_add]
      rw [h6M]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 6) M)
        (Nat.pow_le_pow_left (by decide : 2 ≤ 6) M)
    have hlt1 : (6 ^ (2 * M) : ℕ) < 6 ^ (j + 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hreal : ((3 ^ M * 2 ^ M : ℕ) : ℝ) < (6 : ℝ) ^ (j + 1) := by
      exact_mod_cast (lt_of_le_of_lt hle1 hlt1)
    have hpos : (0 : ℝ) < (6 : ℝ) ^ (j + 1) := by positivity
    calc ((3 ^ M * 2 ^ M : ℕ) : ℝ) * (1 / 6 / (6 : ℝ) ^ j)
        = ((3 ^ M * 2 ^ M : ℕ) : ℝ) / (6 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
      _ < 1 := (div_lt_one hpos).mpr hreal
  have hsub : ((((3 ^ p * 2 ^ q : ℕ) : ℝ) * (1 / 6 / (6 : ℝ) ^ j) -
      ((3 ^ M * 2 ^ M : ℕ) : ℝ) * (1 / 6 / (6 : ℝ) ^ j) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hj, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  rcases hsub with ⟨n, hn⟩
  rw [zsmul_eq_mul, mul_one] at hn
  have hpos_pq : (0 : ℝ) ≤ ((3 ^ p * 2 ^ q : ℕ) : ℝ) * (1 / 6 / (6 : ℝ) ^ j) := by positivity
  have hpos_M : (0 : ℝ) ≤ ((3 ^ M * 2 ^ M : ℕ) : ℝ) * (1 / 6 / (6 : ℝ) ^ j) := by positivity
  have hn_lt : (n : ℝ) < 1 := by linarith
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by linarith
  have hn1 : n < 1 := by exact_mod_cast hn_lt
  have hn2 : -1 < n := by exact_mod_cast hn_gt
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero] at hn
  have hfac_ne : (1 / 6 / (6 : ℝ) ^ j : ℝ) ≠ 0 := by positivity
  have hcast_eq : ((3 ^ p * 2 ^ q : ℕ) : ℝ) = ((3 ^ M * 2 ^ M : ℕ) : ℝ) :=
    mul_right_cancel₀ hfac_ne (sub_eq_zero.mp hn.symm)
  have hnat_eq : 3 ^ p * 2 ^ q = 3 ^ M * 2 ^ M := by exact_mod_cast hcast_eq
  obtain ⟨hpM, hqM⟩ := nat_pow32_eq_imp hnat_eq
  have hb0 : g.b = 0 := by omega
  have hc0 : g.c = 0 := by omega
  ext
  · exact ha
  · exact hb0
  · exact hc0

theorem measure_singleton_proj_zero (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] (m : ℕ) (θ₀ : AddCircle (1 : ℝ)) :
    ν {t : Solenoid6 | t.1 m = θ₀} = 0 := by
  let E : Set Solenoid6 := {t : Solenoid6 | t.1 m = θ₀}
  have hEm : MeasurableSet E :=
    isClosed_eq ((continuous_apply m).comp continuous_subtypeVal) continuous_const |>.measurableSet
  by_contra hne
  have hpos : 0 < (ν E).toReal := ENNReal.toReal_pos hne (measure_ne_top ν E)
  obtain ⟨L, hL⟩ := exists_nat_gt ((ν E).toReal)⁻¹
  have hLpos : 0 < L := by
    have : (0 : ℝ) < ((ν E).toReal)⁻¹ := inv_pos.mpr hpos
    have : (0 : ℝ) < (L : ℝ) := lt_trans this hL
    exact_mod_cast this
  let g : Fin L → Solenoid6 := fun i => solenoidRay ((i.1 : ℝ) * (6 : ℝ) ^ m / (L : ℝ))
  let S_i : Fin L → Set Solenoid6 := fun i => (fun t => g i + t) ⁻¹' E
  have hS_meas : ∀ i : Fin L, MeasurableSet (S_i i) :=
    fun i => hEm.preimage (continuous_const_add (g i)).measurable
  have hS_eq : ∀ i : Fin L, ν (S_i i) = ν E :=
    fun i => measure_preimage_add ν (g i) E
  have hdisj : Pairwise (fun i j : Fin L => Disjoint (S_i i) (S_i j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    change (g i).1 m + t.1 m = θ₀ at hti
    change (g j).1 m + t.1 m = θ₀ at htj
    have hgij : (g i).1 m = (g j).1 m := add_right_cancel (hti.trans htj.symm)
    have hgm : ∀ k : Fin L, (g k).1 m = (((k.1 : ℝ) / (L : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      intro k
      simp only [g, solenoidRay]
      congr 1
      have h6 : ((6 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp
    rw [hgm i, hgm j] at hgij
    have hsub : ((((i.1 : ℝ) / (L : ℝ) - (j.1 : ℝ) / (L : ℝ) : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hgij, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hsub
    rcases hsub with ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) / (L : ℝ) := by positivity
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) / (L : ℝ) := by positivity
    have hi1 : (i.1 : ℝ) / (L : ℝ) < 1 := (div_lt_one hLr).mpr (by exact_mod_cast i.2)
    have hj1 : (j.1 : ℝ) / (L : ℝ) < 1 := (div_lt_one hLr).mpr (by exact_mod_cast j.2)
    have hn_lt : (n : ℝ) < 1 := by linarith
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by linarith
    have hn1 : n < 1 := by exact_mod_cast hn_lt
    have hn2 : -1 < n := by exact_mod_cast hn_gt
    have hn0 : n = 0 := by omega
    rw [hn0, Int.cast_zero] at hn
    have hij_r : (i.1 : ℝ) = (j.1 : ℝ) :=
      (div_left_inj₀ hLr.ne').mp (sub_eq_zero.mp hn.symm)
    exact hij (Fin.ext (by exact_mod_cast hij_r))
  have hunion : ν (⋃ i : Fin L, S_i i) = ∑ i : Fin L, ν (S_i i) := by
    rw [measure_iUnion hdisj hS_meas, tsum_fintype]
  have hle : (∑ i : Fin L, ν (S_i i)) ≤ 1 := by
    rw [← hunion]
    calc ν (⋃ i : Fin L, S_i i) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  simp only [hS_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hle
  have hreal_le : (L : ℝ) * (ν E).toReal ≤ 1 := by
    rw [nsmul_eq_mul] at hle
    have hfin : (L : ℝ≥0∞) * ν E ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) (measure_ne_top ν E)
    have := (ENNReal.toReal_le_toReal hfin ENNReal.one_ne_top).mpr hle
    simpa [ENNReal.toReal_mul] using this
  have hreal_gt : 1 < (L : ℝ) * (ν E).toReal := (inv_lt_iff_one_lt_mul₀ hpos).mp hL
  linarith

/-! ## Section 2: Part (a) — Følner box cardinality, discrete Shannon entropy, and zero `H_3(ℤ)`-entropy -/

def homHeisU : Multiplicative ℤ →* Heisenberg3 where
  toFun x := ⟨Multiplicative.toAdd x, 0, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply Heisenberg3.ext
    · exact toAdd_mul x y
    · change (0 : ℤ) = 0 + 0; ring
    · change (0 : ℤ) = 0 + 0 - 0 * Multiplicative.toAdd y; ring

def homHeisV : Multiplicative ℤ →* Heisenberg3 where
  toFun x := ⟨0, Multiplicative.toAdd x, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply Heisenberg3.ext
    · change (0 : ℤ) = 0 + 0; ring
    · exact toAdd_mul x y
    · change (0 : ℤ) = 0 + 0 - Multiplicative.toAdd x * 0; ring

def homHeisZ : Multiplicative ℤ →* Heisenberg3 where
  toFun x := ⟨0, 0, Multiplicative.toAdd x⟩
  map_one' := rfl
  map_mul' x y := by
    apply Heisenberg3.ext
    · change (0 : ℤ) = 0 + 0; ring
    · change (0 : ℤ) = 0 + 0; ring
    · change Multiplicative.toAdd (x * y) =
        Multiplicative.toAdd x + Multiplicative.toAdd y - 0 * 0
      rw [toAdd_mul]; ring

theorem heisenberg3_U_zpow (a : ℤ) : Heisenberg3.U ^ a = ⟨a, 0, 0⟩ := by
  change (homHeisU (Multiplicative.ofAdd 1)) ^ a = homHeisU (Multiplicative.ofAdd a)
  rw [← homHeisU.map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

theorem heisenberg3_V_zpow (b : ℤ) : Heisenberg3.V ^ b = ⟨0, b, 0⟩ := by
  change (homHeisV (Multiplicative.ofAdd 1)) ^ b = homHeisV (Multiplicative.ofAdd b)
  rw [← homHeisV.map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

theorem heisenberg3_Z_zpow (c : ℤ) : Heisenberg3.Z ^ c = ⟨0, 0, c⟩ := by
  change (homHeisZ (Multiplicative.ofAdd 1)) ^ c = homHeisZ (Multiplicative.ofAdd c)
  rw [← homHeisZ.map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

theorem heisenberg3_VUZ_eq (a b c : ℤ) :
    Heisenberg3.V ^ b * Heisenberg3.U ^ a * Heisenberg3.Z ^ c = ⟨a, b, c - b * a⟩ := by
  rw [heisenberg3_V_zpow, heisenberg3_U_zpow, heisenberg3_Z_zpow]
  apply Heisenberg3.ext
  · change (0 + a) + 0 = a; ring
  · change (b + 0) + 0 = b; ring
  · change (0 + 0 - b * a) + c - (b + 0) * 0 = c - b * a; ring

theorem folnerBox_card (N : ℕ) :
    (Heisenberg3.folnerBox N).card = (2 * N + 1) * (2 * N + 1) * (2 * N ^ 2 + 1) := by
  unfold Heisenberg3.folnerBox
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_product]
    simp only [Int.card_Icc]
    have h1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    have h2 : (((N : ℤ) ^ 2) + 1 - -((N : ℤ) ^ 2)).toNat = 2 * N ^ 2 + 1 := by
      have hcast : ((N : ℤ) ^ 2) = ((N ^ 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast]
      omega
    rw [h1, h2]
  · rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ h
    simp only [heisenberg3_VUZ_eq, Heisenberg3.mk.injEq] at h
    rcases h with ⟨rfl, rfl, hc⟩
    have hc' : c₁ = c₂ := by linarith
    subst hc'
    rfl

theorem folnerBox_card_ge_pow4 {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) ^ 4) ≤ ((Heisenberg3.folnerBox N).card : ℝ) := by
  have hnat : N ^ 4 ≤ (Heisenberg3.folnerBox N).card := by
    rw [folnerBox_card]
    nlinarith
  exact_mod_cast hnat

theorem measurableSet_prod_singleton {X α β : Type*} [MeasurableSpace X]
    {P : X → α} {Q : X → β}
    (hP : ∀ a, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b, MeasurableSet (Q ⁻¹' {b}))
    (ab : α × β) : MeasurableSet ((fun x => (P x, Q x)) ⁻¹' {ab}) := by
  have hpre : (fun x => (P x, Q x)) ⁻¹' {ab} = P ⁻¹' {ab.1} ∩ Q ⁻¹' {ab.2} := by
    ext x; cases ab; simp
  rw [hpre]
  exact (hP ab.1).inter (hQ ab.2)

theorem shannonEntropy_nonneg {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X → ι) :
    0 ≤ shannonEntropy μ p := by
  refine Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
  have hle : μ (p ⁻¹' {a}) ≤ 1 := by
    calc μ (p ⁻¹' {a}) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr hle |>.trans_eq
    ENNReal.toReal_one

theorem sum_prob_fibers {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X → ι)
    (hp : ∀ a : ι, MeasurableSet (p ⁻¹' {a})) :
    ∑ a : ι, (μ (p ⁻¹' {a})).toReal = 1 := by
  have huniv : (⋃ a ∈ (Finset.univ : Finset ι), p ⁻¹' {a}) = Set.univ := by ext x; simp
  have hm : ∑ a : ι, μ (p ⁻¹' {a}) = 1 := by
    rw [← measure_biUnion_finset, huniv, measure_univ]
    · intro a _ b _ hab
      change Disjoint (p ⁻¹' {a}) (p ⁻¹' {b})
      rw [Set.disjoint_left]
      intro x hxa hxb
      exact hab (hxa.symm.trans hxb)
    · intro a _; exact hp a
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _), hm, ENNReal.toReal_one]

theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    Real.negMulLog (∑ i ∈ s, w i) ≤ ∑ i ∈ s, Real.negMulLog (w i) := by
  let S := ∑ i ∈ s, w i
  have hS0 : 0 ≤ S := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hS0 with hSeq | hSpos
  · have hall : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hSeq.symm
    change Real.negMulLog S ≤ _
    rw [← hSeq, Real.negMulLog_zero, Finset.sum_eq_zero]
    intro i hi
    rw [hall i hi, Real.negMulLog_zero]
  · change -S * Real.log S ≤ ∑ i ∈ s, (-w i * Real.log (w i))
    have hrewrite : -S * Real.log S = ∑ i ∈ s, (-w i * Real.log S) := by
      simp only [S, neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hrewrite]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases eq_or_lt_of_le (hw i hi) with hwi0 | hwipos
    · simp [← hwi0]
    · have hle : w i ≤ S := Finset.single_le_sum hw hi
      have hlog : Real.log (w i) ≤ Real.log S := Real.log_le_log hwipos hle
      nlinarith

theorem shannonEntropy_le_of_factors {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X → α) (q : X → β)
    (hq : ∀ b : β, MeasurableSet (q ⁻¹' {b})) (π : β → α) (hπ : ∀ x, p x = π (q x)) :
    shannonEntropy μ p ≤ shannonEntropy μ q := by
  classical
  unfold shannonEntropy
  have hfib : ∀ a : α, (μ (p ⁻¹' {a})).toReal =
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), (μ (q ⁻¹' {b})).toReal := by
    intro a
    have hset : p ⁻¹' {a} = ⋃ b ∈ Finset.univ.filter (fun b => π b = a), q ⁻¹' {b} := by
      ext x
      simp [hπ x]
    rw [hset, measure_biUnion_finset]
    · rw [ENNReal.toReal_sum (fun b _ => measure_ne_top μ _)]
    · intro b₁ _ b₂ _ hb
      change Disjoint (q ⁻¹' {b₁}) (q ⁻¹' {b₂})
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hb (hx1.symm.trans hx2)
    · intro b _; exact hq b
  calc ∑ a : α, Real.negMulLog (μ (p ⁻¹' {a})).toReal
      = ∑ a : α, Real.negMulLog
          (∑ b ∈ Finset.univ.filter (fun b => π b = a), (μ (q ⁻¹' {b})).toReal) := by
        refine Finset.sum_congr rfl fun a _ => by rw [hfib a]
    _ ≤ ∑ a : α, ∑ b ∈ Finset.univ.filter (fun b => π b = a),
          Real.negMulLog (μ (q ⁻¹' {b})).toReal :=
        Finset.sum_le_sum fun a _ => negMulLog_sum_le _ _ fun _ _ => ENNReal.toReal_nonneg
    _ = ∑ b : β, Real.negMulLog (μ (q ⁻¹' {b})).toReal := by
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

theorem shannonEntropy_eq_of_equiv {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X → α) (q : X → β)
    (hp : ∀ a : α, MeasurableSet (p ⁻¹' {a})) (hq : ∀ b : β, MeasurableSet (q ⁻¹' {b}))
    (e : α ≃ β) (he : ∀ x, q x = e (p x)) :
    shannonEntropy μ p = shannonEntropy μ q :=
  le_antisymm
    (shannonEntropy_le_of_factors μ p q hq e.symm fun x => by simp [he x])
    (shannonEntropy_le_of_factors μ q p hp e he)

theorem shannonEntropy_le_log_card {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (q : X → ι)
    (hq : ∀ a : ι, MeasurableSet (q ⁻¹' {a})) :
    shannonEntropy μ q ≤ Real.log (Fintype.card ι) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun a : ι => (μ (q ⁻¹' {a})).toReal)
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by simp [Finset.sum_const])
    (fun _ _ => ENNReal.toReal_nonneg)
  simp only [smul_eq_mul, ← Finset.mul_sum, sum_prob_fibers μ q hq, mul_one] at hjensen
  have hrhs : Real.negMulLog ((Fintype.card ι : ℝ)⁻¹) =
      (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card ι) := by
    simp [Real.negMulLog, Real.log_inv]
  rw [hrhs] at hjensen
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hcard_pos)).mp hjensen

/-- Discrete conditional Shannon entropy `H(P | Q) = H(P, Q) - H(Q)`. -/
def discCondEntropy {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) (P : X → α) (Q : X → β) : ℝ :=
  shannonEntropy μ (fun x => (P x, Q x)) - shannonEntropy μ Q

theorem shannonEntropy_le_add_discCondEntropy {X α β : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] (μ : Measure X) [IsProbabilityMeasure μ] (P : X → α) (Q : X → β)
    (hP : ∀ a : α, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b : β, MeasurableSet (Q ⁻¹' {b})) :
    shannonEntropy μ P ≤ shannonEntropy μ Q + discCondEntropy μ P Q := by
  unfold discCondEntropy
  linarith [shannonEntropy_le_of_factors μ P (fun x => (P x, Q x))
    (measurableSet_prod_singleton hP hQ) Prod.fst (fun _ => rfl)]

theorem discCondEntropy_formula {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : X → α) (Q : X → β)
    (hP : ∀ a : α, MeasurableSet (P ⁻¹' {a})) (hQ : ∀ b : β, MeasurableSet (Q ⁻¹' {b})) :
    discCondEntropy μ P Q =
      ∑ b : β, (μ (Q ⁻¹' {b})).toReal *
        ∑ a : α, Real.negMulLog
          (if (μ (Q ⁻¹' {b})).toReal = 0 then 0
           else (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal / (μ (Q ⁻¹' {b})).toReal) := by
  unfold discCondEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  let sb : ℝ := (μ (Q ⁻¹' {b})).toReal
  let pab : α → ℝ := fun a => (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal
  have hsum_pab : ∑ a : α, pab a = sb := by
    have hset : Q ⁻¹' {b} = ⋃ a ∈ (Finset.univ : Finset α), P ⁻¹' {a} ∩ Q ⁻¹' {b} := by
      ext x; simp
    have hm : μ (Q ⁻¹' {b}) = ∑ a : α, μ (P ⁻¹' {a} ∩ Q ⁻¹' {b}) := by
      calc μ (Q ⁻¹' {b})
          = μ (⋃ a ∈ (Finset.univ : Finset α), P ⁻¹' {a} ∩ Q ⁻¹' {b}) := congrArg μ hset
        _ = ∑ a : α, μ (P ⁻¹' {a} ∩ Q ⁻¹' {b}) := by
            rw [measure_biUnion_finset]
            · intro a₁ _ a₂ _ hne
              change Disjoint (P ⁻¹' {a₁} ∩ Q ⁻¹' {b}) (P ⁻¹' {a₂} ∩ Q ⁻¹' {b})
              rw [Set.disjoint_left]; intro x hx1 hx2; exact hne (hx1.1.symm.trans hx2.1)
            · intro a _; exact (hP a).inter (hQ b)
    change ∑ a : α, (μ (P ⁻¹' {a} ∩ Q ⁻¹' {b})).toReal = (μ (Q ⁻¹' {b})).toReal
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _), ← hm]
  have hpre : ∀ a : α, (fun x => (P x, Q x)) ⁻¹' {(a, b)} = P ⁻¹' {a} ∩ Q ⁻¹' {b} := by
    intro a; ext x; simp
  simp_rw [hpre]
  change (∑ a : α, Real.negMulLog (pab a)) - Real.negMulLog sb =
    sb * ∑ a : α, Real.negMulLog (if sb = 0 then 0 else pab a / sb)
  by_cases hsb : sb = 0
  · have hp0 : ∀ a : α, pab a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).mp
        (hsum_pab.trans hsb) a (Finset.mem_univ a)
    simp [hsb, hp0]
  · simp only [hsb, ↓reduceIte]
    have hmul : ∀ a : α, Real.negMulLog (pab a) =
        (pab a / sb) * Real.negMulLog sb + sb * Real.negMulLog (pab a / sb) := by
      intro a
      conv_lhs => rw [show pab a = sb * (pab a / sb) from (mul_div_cancel₀ (pab a) hsb).symm]
      exact Real.negMulLog_mul sb (pab a / sb)
    simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_div, hsum_pab, div_self hsb, one_mul, add_sub_cancel_left]

theorem discCondEntropy_prod_right_le {X α β γ : Type*} [MeasurableSpace X]
    [Fintype α] [Fintype β] [Fintype γ] (μ : Measure X) [IsProbabilityMeasure μ]
    (A : X → α) (B : X → β) (C : X → γ)
    (hA : ∀ a : α, MeasurableSet (A ⁻¹' {a}))
    (hB : ∀ b : β, MeasurableSet (B ⁻¹' {b}))
    (hC : ∀ c : γ, MeasurableSet (C ⁻¹' {c})) :
    discCondEntropy μ A (fun x => (B x, C x)) ≤ discCondEntropy μ A C := by
  rw [discCondEntropy_formula μ A (fun x => (B x, C x)) hA (measurableSet_prod_singleton hB hC),
    discCondEntropy_formula μ A C hA hC]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun c _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  let p : β → ℝ := fun b => (μ (A ⁻¹' {a} ∩ ((fun x => (B x, C x)) ⁻¹' {(b, c)}))).toReal
  let s : β → ℝ := fun b => (μ ((fun x => (B x, C x)) ⁻¹' {(b, c)})).toReal
  let pAC : ℝ := (μ (A ⁻¹' {a} ∩ C ⁻¹' {c})).toReal
  let tc : ℝ := (μ (C ⁻¹' {c})).toReal
  have hs_sum : ∑ b : β, s b = tc := by
    have hset : C ⁻¹' {c} = ⋃ b ∈ (Finset.univ : Finset β), B ⁻¹' {b} ∩ C ⁻¹' {c} := by
      ext x; simp
    have hm : μ (C ⁻¹' {c}) = ∑ b : β, μ (B ⁻¹' {b} ∩ C ⁻¹' {c}) := by
      calc μ (C ⁻¹' {c})
          = μ (⋃ b ∈ (Finset.univ : Finset β), B ⁻¹' {b} ∩ C ⁻¹' {c}) := congrArg μ hset
        _ = ∑ b : β, μ (B ⁻¹' {b} ∩ C ⁻¹' {c}) := by
            rw [measure_biUnion_finset]
            · intro b₁ _ b₂ _ hb
              change Disjoint (B ⁻¹' {b₁} ∩ C ⁻¹' {c}) (B ⁻¹' {b₂} ∩ C ⁻¹' {c})
              rw [Set.disjoint_left]; intro x hx1 hx2; exact hb (hx1.1.symm.trans hx2.1)
            · intro b _; exact (hB b).inter (hC c)
    have hpre : ∀ b, (fun x => (B x, C x)) ⁻¹' {(b, c)} = B ⁻¹' {b} ∩ C ⁻¹' {c} := by
      intro b; ext x; simp
    change ∑ b : β, (μ ((fun x => (B x, C x)) ⁻¹' {(b, c)})).toReal = (μ (C ⁻¹' {c})).toReal
    simp_rw [hpre]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _), ← hm]
  have hp_sum : ∑ b : β, p b = pAC := by
    have hset : A ⁻¹' {a} ∩ C ⁻¹' {c} =
        ⋃ b ∈ (Finset.univ : Finset β), A ⁻¹' {a} ∩ (B ⁻¹' {b} ∩ C ⁻¹' {c}) := by
      ext x; simp
    have hm : μ (A ⁻¹' {a} ∩ C ⁻¹' {c}) =
        ∑ b : β, μ (A ⁻¹' {a} ∩ (B ⁻¹' {b} ∩ C ⁻¹' {c})) := by
      calc μ (A ⁻¹' {a} ∩ C ⁻¹' {c})
          = μ (⋃ b ∈ (Finset.univ : Finset β), A ⁻¹' {a} ∩ (B ⁻¹' {b} ∩ C ⁻¹' {c})) :=
            congrArg μ hset
        _ = ∑ b : β, μ (A ⁻¹' {a} ∩ (B ⁻¹' {b} ∩ C ⁻¹' {c})) := by
            rw [measure_biUnion_finset]
            · intro b₁ _ b₂ _ hb
              change Disjoint (A ⁻¹' {a} ∩ (B ⁻¹' {b₁} ∩ C ⁻¹' {c}))
                (A ⁻¹' {a} ∩ (B ⁻¹' {b₂} ∩ C ⁻¹' {c}))
              rw [Set.disjoint_left]; intro x hx1 hx2; exact hb (hx1.2.1.symm.trans hx2.2.1)
            · intro b _; exact (hA a).inter ((hB b).inter (hC c))
    have hpre : ∀ b, (fun x => (B x, C x)) ⁻¹' {(b, c)} = B ⁻¹' {b} ∩ C ⁻¹' {c} := by
      intro b; ext x; simp
    change ∑ b : β, (μ (A ⁻¹' {a} ∩ ((fun x => (B x, C x)) ⁻¹' {(b, c)}))).toReal = _
    simp_rw [hpre]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _), ← hm]
  have hp_le_s : ∀ b : β, p b ≤ s b := fun b =>
    (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr
      (measure_mono Set.inter_subset_right)
  change ∑ b : β, s b * Real.negMulLog (if s b = 0 then 0 else p b / s b) ≤
    tc * Real.negMulLog (if tc = 0 then 0 else pAC / tc)
  by_cases htc : tc = 0
  · have hs0 : ∀ b : β, s b = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).mp
        (hs_sum.trans htc) b (Finset.mem_univ b)
    simp [htc, hs0]
  · have htc_pos : 0 < tc := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm htc)
    simp only [htc, ↓reduceIte]
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ) (w := fun b : β => s b / tc)
      (p := fun b : β => if s b = 0 then 0 else p b / s b)
      (fun b _ => div_nonneg ENNReal.toReal_nonneg htc_pos.le)
      (by rw [← Finset.sum_div, hs_sum, div_self htc])
      (fun b _ => Set.mem_Ici.mpr (by split_ifs <;> positivity))
    have hcomb : ∑ b : β, (s b / tc) • (if s b = 0 then 0 else p b / s b) = pAC / tc := by
      rw [← hp_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [smul_eq_mul]
      by_cases hsb : s b = 0
      · have hpb : p b = 0 := le_antisymm ((hp_le_s b).trans_eq hsb) ENNReal.toReal_nonneg
        simp [hsb, hpb]
      · simp only [hsb, ↓reduceIte]
        field_simp
    rw [hcomb] at hj
    have hmul := mul_le_mul_of_nonneg_left hj htc_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ htc]

theorem discCondEntropy_pair_le {X α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace X]
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] (μ : Measure X) [IsProbabilityMeasure μ]
    (P₁ : X → α₁) (P₂ : X → α₂) (Q₁ : X → β₁) (Q₂ : X → β₂)
    (hP₁ : ∀ a, MeasurableSet (P₁ ⁻¹' {a})) (hP₂ : ∀ a, MeasurableSet (P₂ ⁻¹' {a}))
    (hQ₁ : ∀ b, MeasurableSet (Q₁ ⁻¹' {b})) (hQ₂ : ∀ b, MeasurableSet (Q₂ ⁻¹' {b})) :
    discCondEntropy μ (fun x => (P₁ x, P₂ x)) (fun x => (Q₁ x, Q₂ x)) ≤
      discCondEntropy μ P₁ Q₁ + discCondEntropy μ P₂ Q₂ := by
  let Q := fun x => (Q₁ x, Q₂ x)
  have hQ : ∀ b, MeasurableSet (Q ⁻¹' {b}) := measurableSet_prod_singleton hQ₁ hQ₂
  have hchain : discCondEntropy μ (fun x => (P₁ x, P₂ x)) Q =
      discCondEntropy μ P₁ Q + discCondEntropy μ P₂ (fun x => (P₁ x, Q x)) := by
    unfold discCondEntropy
    have heq : shannonEntropy μ (fun x => ((P₁ x, P₂ x), Q x)) =
        shannonEntropy μ (fun x => (P₂ x, (P₁ x, Q x))) := by
      refine shannonEntropy_eq_of_equiv μ _ _
        (measurableSet_prod_singleton (measurableSet_prod_singleton hP₁ hP₂) hQ)
        (measurableSet_prod_singleton hP₂ (measurableSet_prod_singleton hP₁ hQ))
        { toFun := fun p => (p.1.2, (p.1.1, p.2))
          invFun := fun p => ((p.2.1, p.1), p.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        (fun _ => rfl)
    rw [heq]
    ring
  rw [hchain]
  have h1 : discCondEntropy μ P₁ Q ≤ discCondEntropy μ P₁ Q₁ := by
    have heq : discCondEntropy μ P₁ (fun x => (Q₂ x, Q₁ x)) = discCondEntropy μ P₁ Q := by
      unfold discCondEntropy
      rw [shannonEntropy_eq_of_equiv μ (fun x => (P₁ x, (Q₂ x, Q₁ x))) (fun x => (P₁ x, Q x))
            (measurableSet_prod_singleton hP₁ (measurableSet_prod_singleton hQ₂ hQ₁))
            (measurableSet_prod_singleton hP₁ hQ)
            ((Equiv.refl α₁).prodCongr (Equiv.prodComm β₂ β₁)) (fun _ => rfl),
          shannonEntropy_eq_of_equiv μ (fun x => (Q₂ x, Q₁ x)) Q
            (measurableSet_prod_singleton hQ₂ hQ₁) hQ (Equiv.prodComm β₂ β₁) (fun _ => rfl)]
    rw [← heq]
    exact discCondEntropy_prod_right_le μ P₁ Q₂ Q₁ hP₁ hQ₂ hQ₁
  have h2 : discCondEntropy μ P₂ (fun x => (P₁ x, Q x)) ≤ discCondEntropy μ P₂ Q₂ :=
    (discCondEntropy_prod_right_le μ P₂ P₁ Q hP₂ hP₁ hQ).trans
      (discCondEntropy_prod_right_le μ P₂ Q₁ Q₂ hP₂ hQ₁ hQ₂)
  linarith

theorem discCondEntropy_comp_mp {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {n : ℕ} (p q : X → Fin n)
    (hp : Measurable p) (hq : Measurable q) (g : G) :
    discCondEntropy μ (fun x => p (S.act g x)) (fun x => q (S.act g x)) =
      discCondEntropy μ p q := by
  unfold discCondEntropy shannonEntropy
  congr 1
  · refine Finset.sum_congr rfl fun ab _ => ?_
    have hpre : (fun x => (p (S.act g x), q (S.act g x))) ⁻¹' {ab} =
        (S.act g) ⁻¹' ((fun x => (p x, q x)) ⁻¹' {ab}) := rfl
    have hmab : MeasurableSet ((fun x => (p x, q x)) ⁻¹' {ab}) :=
      measurableSet_prod_singleton
        (fun a => hp (measurableSet_singleton a))
        (fun b => hq (measurableSet_singleton b)) ab
    rw [hpre, (S.mp g).measure_preimage hmab.nullMeasurableSet]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hpre : (fun x => q (S.act g x)) ⁻¹' {b} = (S.act g) ⁻¹' (q ⁻¹' {b}) := rfl
    rw [hpre, (S.mp g).measure_preimage (hq (measurableSet_singleton b)).nullMeasurableSet]

theorem measurable_joinOver {G X ι : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    [MeasurableSpace ι] (S : MPSystem G X μ) (F : Finset G) {p : X → ι} (hp : Measurable p) :
    Measurable (joinOver S F p) :=
  measurable_pi_iff.mpr fun g => hp.comp (S.mp g.1).measurable

open scoped Classical in
theorem discCondEntropy_joinOver_le {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {n : ℕ} (p q : X → Fin n) (hp : Measurable p) (hq : Measurable q)
    (F : Finset G) :
    discCondEntropy μ (joinOver S F p) (joinOver S F q) ≤
      (F.card : ℝ) * discCondEntropy μ p q := by
  have := S.isProb
  induction F using Finset.induction_on with
  | empty =>
      unfold discCondEntropy shannonEntropy
      have h2 : ∀ b : (↥(∅ : Finset G) → Fin n),
          (μ ((joinOver S ∅ q) ⁻¹' {b})).toReal = 1 := fun b => by
        have : (joinOver S ∅ q) ⁻¹' {b} = Set.univ := by
          ext x; simp [Subsingleton.elim (joinOver S ∅ q x) b]
        rw [this, measure_univ, ENNReal.toReal_one]
      have h12 : ∀ ab : (↥(∅ : Finset G) → Fin n) × (↥(∅ : Finset G) → Fin n),
          (μ ((fun x => (joinOver S ∅ p x, joinOver S ∅ q x)) ⁻¹' {ab})).toReal = 1 := fun ab => by
        have : (fun x => (joinOver S ∅ p x, joinOver S ∅ q x)) ⁻¹' {ab} = Set.univ := by
          ext x; simp [Subsingleton.elim (joinOver S ∅ p x, joinOver S ∅ q x) ab]
        rw [this, measure_univ, ENNReal.toReal_one]
      simp_rw [h12, h2, Real.negMulLog_one, Finset.sum_const_zero]
      simp
  | @insert g s hgs ih =>
      let ev : (↥(insert g s) → Fin n) ≃ (Fin n × (↥s → Fin n)) :=
        { toFun := fun f => (f ⟨g, Finset.mem_insert_self g s⟩,
              fun h => f ⟨h.1, Finset.mem_insert_of_mem h.2⟩)
          invFun := fun pr h =>
              if hh : h.1 = g then pr.1
              else pr.2 ⟨h.1, (Finset.mem_insert.mp h.2).resolve_left hh⟩
          left_inv := fun f => by
            funext ⟨h, hh⟩
            dsimp
            by_cases hhg : h = g
            · subst hhg; simp
            · simp [hhg]
          right_inv := fun ⟨a, f⟩ => by
            ext
            · simp
            · rename_i h
              have hne : h.1 ≠ g := fun heq => hgs (heq ▸ h.2)
              simp [hne] }
      have hmp_ins : ∀ a, MeasurableSet ((joinOver S (insert g s) p) ⁻¹' {a}) :=
        fun a => (measurable_joinOver S (insert g s) hp) (measurableSet_singleton a)
      have hmq_ins : ∀ b, MeasurableSet ((joinOver S (insert g s) q) ⁻¹' {b}) :=
        fun b => (measurable_joinOver S (insert g s) hq) (measurableSet_singleton b)
      have hmp_s : ∀ a, MeasurableSet ((joinOver S s p) ⁻¹' {a}) :=
        fun a => (measurable_joinOver S s hp) (measurableSet_singleton a)
      have hmq_s : ∀ b, MeasurableSet ((joinOver S s q) ⁻¹' {b}) :=
        fun b => (measurable_joinOver S s hq) (measurableSet_singleton b)
      have hmp_g : ∀ a, MeasurableSet ((fun x => p (S.act g x)) ⁻¹' {a}) :=
        fun a => (hp.comp (S.mp g).measurable) (measurableSet_singleton a)
      have hmq_g : ∀ b, MeasurableSet ((fun x => q (S.act g x)) ⁻¹' {b}) :=
        fun b => (hq.comp (S.mp g).measurable) (measurableSet_singleton b)
      have heq_cond : discCondEntropy μ (joinOver S (insert g s) p) (joinOver S (insert g s) q) =
          discCondEntropy μ (fun x => (p (S.act g x), joinOver S s p x))
            (fun x => (q (S.act g x), joinOver S s q x)) := by
        unfold discCondEntropy
        rw [shannonEntropy_eq_of_equiv μ
              (fun x => (joinOver S (insert g s) p x, joinOver S (insert g s) q x))
              (fun x => ((p (S.act g x), joinOver S s p x), (q (S.act g x), joinOver S s q x)))
              (measurableSet_prod_singleton hmp_ins hmq_ins)
              (measurableSet_prod_singleton
                (measurableSet_prod_singleton hmp_g hmp_s)
                (measurableSet_prod_singleton hmq_g hmq_s))
              (ev.prodCongr ev) (fun _ => rfl),
            shannonEntropy_eq_of_equiv μ
              (joinOver S (insert g s) q)
              (fun x => (q (S.act g x), joinOver S s q x))
              hmq_ins (measurableSet_prod_singleton hmq_g hmq_s) ev (fun _ => rfl)]
      rw [heq_cond, Finset.card_insert_of_notMem hgs, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc discCondEntropy μ (fun x => (p (S.act g x), joinOver S s p x))
              (fun x => (q (S.act g x), joinOver S s q x))
          ≤ discCondEntropy μ (fun x => p (S.act g x)) (fun x => q (S.act g x)) +
              discCondEntropy μ (joinOver S s p) (joinOver S s q) :=
            discCondEntropy_pair_le μ _ _ _ _ hmp_g hmp_s hmq_g hmq_s
        _ = discCondEntropy μ p q + discCondEntropy μ (joinOver S s p) (joinOver S s q) := by
            rw [discCondEntropy_comp_mp S p q hp hq g]
        _ ≤ discCondEntropy μ p q + (s.card : ℝ) * discCondEntropy μ p q := by linarith [ih]
        _ = (s.card : ℝ) * discCondEntropy μ p q + discCondEntropy μ p q := add_comm _ _

theorem exists_delta_discCondEntropy_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (p q : X → Fin n), Measurable p → Measurable q →
        (μ {x | p x ≠ q x}).toReal < δ → discCondEntropy μ p q < ε := by
  let ε' : ℝ := ε / ((n : ℝ) ^ 2 + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) 1) Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε' hε'
  refine ⟨δ, hδpos, fun {X} _ μ _ p q hp hq hdiff => ?_⟩
  unfold discCondEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  have hprob_mem : ∀ s : Set X, (μ s).toReal ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_le_toReal (measure_ne_top μ s) ENNReal.one_ne_top).mpr
        ((measure_mono (Set.subset_univ s)).trans_eq measure_univ) |>.trans_eq ENNReal.toReal_one⟩
  have hterm : ∀ b : Fin n,
      (∑ a : Fin n, Real.negMulLog (μ ((fun x => (p x, q x)) ⁻¹' {(a, b)})).toReal) -
        Real.negMulLog (μ (q ⁻¹' {b})).toReal ≤ (n : ℝ) * ε' := by
    intro b
    have hsplit : (∑ a : Fin n, Real.negMulLog (μ ((fun x => (p x, q x)) ⁻¹' {(a, b)})).toReal) -
        Real.negMulLog (μ (q ⁻¹' {b})).toReal =
        (Real.negMulLog (μ ((fun x => (p x, q x)) ⁻¹' {(b, b)})).toReal -
          Real.negMulLog (μ (q ⁻¹' {b})).toReal) +
        ∑ a ∈ Finset.univ.erase b,
          Real.negMulLog (μ ((fun x => (p x, q x)) ⁻¹' {(a, b)})).toReal := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      ring
    rw [hsplit]
    have hdiag : Real.negMulLog (μ ((fun x => (p x, q x)) ⁻¹' {(b, b)})).toReal -
        Real.negMulLog (μ (q ⁻¹' {b})).toReal ≤ ε' := by
      have hsub1 : (fun x => (p x, q x)) ⁻¹' {(b, b)} ⊆ q ⁻¹' {b} :=
        fun x hx => (Prod.mk.inj hx).2
      have hsub2 : q ⁻¹' {b} \ ((fun x => (p x, q x)) ⁻¹' {(b, b)}) ⊆ {x | p x ≠ q x} := by
        intro x ⟨hqb, hnot⟩
        change q x = b at hqb
        intro hpq
        exact hnot (Prod.ext (hpq.trans hqb) hqb)
      have hle1 : (μ ((fun x => (p x, q x)) ⁻¹' {(b, b)})).toReal ≤ (μ (q ⁻¹' {b})).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr
          (measure_mono hsub1)
      have hm_bb : MeasurableSet ((fun x => (p x, q x)) ⁻¹' {(b, b)}) :=
        measurableSet_prod_singleton
          (fun a => hp (measurableSet_singleton a))
          (fun c => hq (measurableSet_singleton c)) (b, b)
      have hdiff_b : (μ (q ⁻¹' {b})).toReal -
          (μ ((fun x => (p x, q x)) ⁻¹' {(b, b)})).toReal ≤ (μ {x | p x ≠ q x}).toReal := by
        rw [← ENNReal.toReal_sub_of_le (measure_mono hsub1) (measure_ne_top μ _),
          ← measure_sdiff hsub1 hm_bb.nullMeasurableSet (measure_ne_top μ _)]
        exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr
          (measure_mono hsub2)
      have hdist : dist (μ ((fun x => (p x, q x)) ⁻¹' {(b, b)})).toReal
          (μ (q ⁻¹' {b})).toReal < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
        exact lt_of_le_of_lt hdiff_b hdiff
      have hclose := hδ _ (hprob_mem _) _ (hprob_mem _) hdist
      rw [Real.dist_eq] at hclose
      exact (le_abs_self _).trans hclose.le
    have hoff : ∀ a ∈ Finset.univ.erase b,
        Real.negMulLog (μ ((fun x => (p x, q x)) ⁻¹' {(a, b)})).toReal ≤ ε' := by
      intro a ha
      have hab : a ≠ b := Finset.ne_of_mem_erase ha
      have hsub : (fun x => (p x, q x)) ⁻¹' {(a, b)} ⊆ {x | p x ≠ q x} := by
        intro x hx
        have hpa : p x = a := (Prod.mk.inj hx).1
        have hqb : q x = b := (Prod.mk.inj hx).2
        change p x ≠ q x
        rw [hpa, hqb]
        exact hab
      have hle : (μ ((fun x => (p x, q x)) ⁻¹' {(a, b)})).toReal ≤ (μ {x | p x ≠ q x}).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr
          (measure_mono hsub)
      have hdist : dist (μ ((fun x => (p x, q x)) ⁻¹' {(a, b)})).toReal 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
        exact lt_of_le_of_lt hle hdiff
      have hclose := hδ _ (hprob_mem _) 0 ⟨le_rfl, zero_le_one⟩ hdist
      rw [Real.negMulLog_zero, Real.dist_eq, sub_zero] at hclose
      exact (le_abs_self _).trans hclose.le
    have hsum_off : ∑ a ∈ Finset.univ.erase b,
        Real.negMulLog (μ ((fun x => (p x, q x)) ⁻¹' {(a, b)})).toReal ≤
        ((Finset.univ.erase b).card : ℝ) * ε' := by
      calc ∑ a ∈ Finset.univ.erase b, _
          ≤ ∑ _a ∈ Finset.univ.erase b, ε' := Finset.sum_le_sum hoff
        _ = ((Finset.univ.erase b).card : ℝ) * ε' := by simp
    have hn_pos : 1 ≤ n := Fin.pos b
    have hcard_er : ((Finset.univ.erase b).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn_pos, Nat.cast_one]
    rw [hcard_er] at hsum_off
    linarith
  have htotal : ∑ b : Fin n,
      ((∑ a : Fin n, Real.negMulLog (μ ((fun x => (p x, q x)) ⁻¹' {(a, b)})).toReal) -
        Real.negMulLog (μ (q ⁻¹' {b})).toReal) ≤ (n : ℝ) ^ 2 * ε' := by
    calc ∑ b : Fin n, _
        ≤ ∑ _b : Fin n, (n : ℝ) * ε' := Finset.sum_le_sum fun b _ => hterm b
      _ = (n : ℝ) ^ 2 * ε' := by simp [sq, mul_assoc]
  have hlt : (n : ℝ) ^ 2 * ε' < ε := by
    dsimp [ε']
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  exact lt_of_le_of_lt htotal hlt

/-- Representative of `θ ∈ AddCircle 1` in `[0, 1)`. -/
def torusVal (θ : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) (0 : ℝ) θ : ℝ)

theorem torusVal_nonneg (θ : AddCircle (1 : ℝ)) : 0 ≤ torusVal θ :=
  (AddCircle.equivIco (1 : ℝ) (0 : ℝ) θ).2.1

theorem torusVal_lt_one (θ : AddCircle (1 : ℝ)) : torusVal θ < 1 := by
  unfold torusVal
  linarith [(AddCircle.equivIco (1 : ℝ) (0 : ℝ) θ).2.2]

theorem coe_torusVal (θ : AddCircle (1 : ℝ)) :
    ((torusVal θ : ℝ) : AddCircle (1 : ℝ)) = θ :=
  AddCircle.coe_equivIco

theorem torusVal_coe_fract (x : ℝ) : torusVal (x : AddCircle (1 : ℝ)) = Int.fract x := by
  unfold torusVal
  have h := AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) x
  simp [h]

theorem measurable_torusVal : Measurable torusVal := by
  refine measurable_of_Ici fun c => ?_
  by_cases hc0 : c ≤ 0
  · have : torusVal ⁻¹' Set.Ici c = Set.univ := by
      ext θ; simp [hc0.trans (torusVal_nonneg θ)]
    rw [this]; exact MeasurableSet.univ
  · rw [not_le] at hc0
    by_cases hc1 : 1 ≤ c
    · have : torusVal ⁻¹' Set.Ici c = ∅ := by
        ext θ; simp [not_le.mpr ((torusVal_lt_one θ).trans_le hc1)]
      rw [this]; exact MeasurableSet.empty
    · rw [not_le] at hc1
      have hset : torusVal ⁻¹' Set.Ici c =
          {((c : ℝ) : AddCircle (1 : ℝ))} ∪ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo c 1 := by
        ext θ
        constructor
        · intro hθ
          change c ≤ torusVal θ at hθ
          rcases eq_or_lt_of_le hθ with heq | hlt
          · left
            rw [Set.mem_singleton_iff, heq, coe_torusVal]
          · right
            exact ⟨torusVal θ, ⟨hlt, torusVal_lt_one θ⟩, coe_torusVal θ⟩
        · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩)
          · change c ≤ torusVal (c : AddCircle (1 : ℝ))
            rw [torusVal_coe_fract, Int.fract_eq_self.mpr ⟨hc0.le, hc1⟩]
          · change c ≤ torusVal (y : AddCircle (1 : ℝ))
            rw [torusVal_coe_fract, Int.fract_eq_self.mpr ⟨(hc0.trans hy1).le, hy2⟩]
            exact hy1.le
      rw [hset]
      exact (isClosed_singleton.measurableSet).union
        ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet)

/-- Partition of `AddCircle 1` into `6^r` equal half-open intervals `[ℓ / 6^r, (ℓ + 1) / 6^r)`. -/
def torusBin (r : ℕ) (θ : AddCircle (1 : ℝ)) : Fin (6 ^ r) :=
  ⟨⌊torusVal θ * (6 : ℝ) ^ r⌋₊, by
    rw [Nat.floor_lt (mul_nonneg (torusVal_nonneg θ) (by positivity))]
    calc torusVal θ * (6 : ℝ) ^ r < 1 * (6 : ℝ) ^ r :=
          mul_lt_mul_of_pos_right (torusVal_lt_one θ) (by positivity)
      _ = ((6 ^ r : ℕ) : ℝ) := by norm_cast; ring⟩

theorem measurable_torusBin (r : ℕ) : Measurable (torusBin r) := by
  intro s _
  have hm : Measurable (fun θ : AddCircle (1 : ℝ) => ⌊torusVal θ * (6 : ℝ) ^ r⌋₊) :=
    (measurable_torusVal.mul measurable_const).nat_floor
  have hset : (torusBin r) ⁻¹' s =
      (fun θ : AddCircle (1 : ℝ) => ⌊torusVal θ * (6 : ℝ) ^ r⌋₊) ⁻¹' (Fin.val '' s) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro h; exact ⟨torusBin r θ, h, rfl⟩
    · rintro ⟨x, hx, hval⟩
      have heq : torusBin r θ = x := Fin.ext hval.symm
      rwa [heq]
  rw [hset]
  exact hm trivial

theorem torusBin_coarsen {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (θ : AddCircle (1 : ℝ)) :
    (torusBin r₁ θ).1 = (torusBin r₂ θ).1 / (6 ^ (r₂ - r₁)) := by
  let u := torusVal θ
  have hu0 : 0 ≤ u := torusVal_nonneg θ
  let B : ℕ := 6 ^ (r₂ - r₁)
  have hB : 0 < B := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let ℓ : ℕ := (torusBin r₂ θ).1
  have hℓ_le : (ℓ : ℝ) ≤ u * (6 : ℝ) ^ r₂ := Nat.floor_le (by positivity)
  have hℓ_lt : u * (6 : ℝ) ^ r₂ < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : (6 : ℝ) ^ r₂ = (6 : ℝ) ^ r₁ * (B : ℝ) := by
    dsimp [B]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hr]
  let Q : ℕ := ℓ / B
  let R : ℕ := ℓ % B
  have hdiv : B * Q + R = ℓ := Nat.div_add_mod ℓ B
  have hR_lt : R < B := Nat.mod_lt ℓ hB
  have hQ_le : (Q : ℝ) * (B : ℝ) ≤ (ℓ : ℝ) := by
    have : Q * B ≤ ℓ := by rw [mul_comm]; omega
    exact_mod_cast this
  have hQ_gt : (ℓ : ℝ) + 1 ≤ ((Q : ℝ) + 1) * (B : ℝ) := by
    have : ℓ + 1 ≤ (Q + 1) * B := by rw [add_mul, one_mul, mul_comm Q B]; omega
    exact_mod_cast this
  have h1 : (Q : ℝ) ≤ u * (6 : ℝ) ^ r₁ := by
    apply le_of_mul_le_mul_right _ hBr
    calc (Q : ℝ) * (B : ℝ) ≤ (ℓ : ℝ) := hQ_le
      _ ≤ u * (6 : ℝ) ^ r₂ := hℓ_le
      _ = (u * (6 : ℝ) ^ r₁) * (B : ℝ) := by rw [hpow]; ring
  have h2 : u * (6 : ℝ) ^ r₁ < (Q : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_right _ hBr.le
    calc (u * (6 : ℝ) ^ r₁) * (B : ℝ) = u * (6 : ℝ) ^ r₂ := by rw [hpow]; ring
      _ < (ℓ : ℝ) + 1 := hℓ_lt
      _ ≤ ((Q : ℝ) + 1) * (B : ℝ) := hQ_gt
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩

theorem torusBin_nsmul_eq {r d A B : ℕ} (hB : 0 < B) (hAB : A * B = 6 ^ d)
    (θ : AddCircle (1 : ℝ)) :
    (torusBin r (A • θ)).1 = ((torusBin (r + d) θ).1 / B) % (6 ^ r) := by
  let u := torusVal θ
  have hu0 : 0 ≤ u := torusVal_nonneg θ
  have hθ : θ = (u : AddCircle (1 : ℝ)) := (coe_torusVal θ).symm
  have hAθ : torusVal (A • θ) = Int.fract ((A : ℝ) * u) := by
    conv_lhs => rw [hθ, ← AddCircle.coe_nsmul, nsmul_eq_mul, torusVal_coe_fract]
  let ℓ : ℕ := (torusBin (r + d) θ).1
  have hℓ_le : (ℓ : ℝ) ≤ u * (6 : ℝ) ^ (r + d) := Nat.floor_le (by positivity)
  have hℓ_lt : u * (6 : ℝ) ^ (r + d) < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hABr : (A : ℝ) * (B : ℝ) = (6 : ℝ) ^ d := by exact_mod_cast hAB
  have hscale : u * (6 : ℝ) ^ (r + d) = ((A : ℝ) * u * (6 : ℝ) ^ r) * (B : ℝ) := by
    rw [pow_add, ← hABr]; ring
  let Q : ℕ := ℓ / B
  let R : ℕ := ℓ % B
  have hdiv : B * Q + R = ℓ := Nat.div_add_mod ℓ B
  have hR_lt : R < B := Nat.mod_lt ℓ hB
  have hQ_le : (Q : ℝ) * (B : ℝ) ≤ (ℓ : ℝ) := by
    have : Q * B ≤ ℓ := by rw [mul_comm]; omega
    exact_mod_cast this
  have hQ_gt : (ℓ : ℝ) + 1 ≤ ((Q : ℝ) + 1) * (B : ℝ) := by
    have : ℓ + 1 ≤ (Q + 1) * B := by rw [add_mul, one_mul, mul_comm Q B]; omega
    exact_mod_cast this
  have hQ1 : (Q : ℝ) ≤ (A : ℝ) * u * (6 : ℝ) ^ r := by
    apply le_of_mul_le_mul_right _ hBr
    calc (Q : ℝ) * (B : ℝ) ≤ (ℓ : ℝ) := hQ_le
      _ ≤ u * (6 : ℝ) ^ (r + d) := hℓ_le
      _ = ((A : ℝ) * u * (6 : ℝ) ^ r) * (B : ℝ) := hscale
  have hQ2 : (A : ℝ) * u * (6 : ℝ) ^ r < (Q : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_right _ hBr.le
    calc ((A : ℝ) * u * (6 : ℝ) ^ r) * (B : ℝ) = u * (6 : ℝ) ^ (r + d) := hscale.symm
      _ < (ℓ : ℝ) + 1 := hℓ_lt
      _ ≤ ((Q : ℝ) + 1) * (B : ℝ) := hQ_gt
  have hfloorQ : ⌊(A : ℝ) * u * (6 : ℝ) ^ r⌋₊ = Q :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨hQ1, hQ2⟩
  let z : ℤ := ⌊(A : ℝ) * u⌋
  have hz0 : 0 ≤ z := Int.floor_nonneg.mpr (by positivity)
  let k : ℕ := z.toNat
  have hk : (k : ℝ) = (z : ℝ) := by
    have : (k : ℤ) = z := Int.toNat_of_nonneg hz0
    exact_mod_cast this
  have hfract_eq : (A : ℝ) * u = (k : ℝ) + Int.fract ((A : ℝ) * u) := by
    rw [hk]; unfold Int.fract; ring
  let b : ℕ := (torusBin r (A • θ)).1
  have hb_lt : b < 6 ^ r := (torusBin r (A • θ)).2
  have hb_def : b = ⌊Int.fract ((A : ℝ) * u) * (6 : ℝ) ^ r⌋₊ := by
    dsimp [b, torusBin]; rw [hAθ]
  have hb_le : (b : ℝ) ≤ Int.fract ((A : ℝ) * u) * (6 : ℝ) ^ r := by
    rw [hb_def]; exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (by positivity))
  have hb_lt1 : Int.fract ((A : ℝ) * u) * (6 : ℝ) ^ r < (b : ℝ) + 1 := by
    rw [hb_def]; exact Nat.lt_floor_add_one _
  have hkb1 : ((b + k * 6 ^ r : ℕ) : ℝ) ≤ (A : ℝ) * u * (6 : ℝ) ^ r := by
    rw [hfract_eq, add_mul]
    push_cast
    linarith
  have hkb2 : (A : ℝ) * u * (6 : ℝ) ^ r < ((b + k * 6 ^ r : ℕ) : ℝ) + 1 := by
    rw [hfract_eq, add_mul]
    push_cast
    linarith
  have hfloor_kb : ⌊(A : ℝ) * u * (6 : ℝ) ^ r⌋₊ = b + k * 6 ^ r :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨hkb1, hkb2⟩
  have hQ_eq : Q = b + k * 6 ^ r := hfloorQ.symm.trans hfloor_kb
  change b = Q % (6 ^ r)
  rw [hQ_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]

/-- `6`-adic finite cylinder coordinate map on `ℤ → Solenoid6`. -/
def cylMap (K m r : ℕ) (x : ℤ → Solenoid6) :
    (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r)) :=
  fun k => torusBin r ((x k.1).1 m)

theorem measurable_cylMap (K m r : ℕ) : Measurable (cylMap K m r) := by
  refine measurable_pi_iff.mpr fun k => ?_
  have hcont : Continuous (fun x : ℤ → Solenoid6 => (x k.1).1 m) :=
    ((continuous_apply m).comp continuous_subtypeVal).comp (continuous_apply k.1)
  exact (measurable_torusBin r).comp hcont.measurable

theorem cylMap_factors {K₁ m₁ r₁ K m r : ℕ}
    (hK : K₁ ≤ K) (hm : m₁ ≤ m) (hr : r₁ + (m - m₁) ≤ r) :
    ∃ π : (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r)) →
        (↥(Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ)) → Fin (6 ^ r₁)),
      ∀ x, cylMap K₁ m₁ r₁ x = π (cylMap K m r x) := by
  have h6pos : ∀ s : ℕ, 0 < 6 ^ s := fun s => Nat.pos_of_ne_zero (pow_ne_zero s (by decide))
  refine ⟨fun w k =>
    ⟨((w ⟨k.1, by
        have hk := Finset.mem_Icc.mp k.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).1 /
          (6 ^ (r - (r₁ + (m - m₁))))) % (6 ^ r₁),
      Nat.mod_lt _ (h6pos r₁)⟩, fun x => ?_⟩
  funext k
  apply Fin.ext
  change (torusBin r₁ ((x k.1).1 m₁)).1 =
    ((torusBin r ((x k.1).1 m)).1 / (6 ^ (r - (r₁ + (m - m₁))))) % (6 ^ r₁)
  have hsol : (x k.1).1 m₁ = (6 ^ (m - m₁) : ℕ) • (x k.1).1 m := by
    have h := solenoid_pow6_smul (x k.1) m₁ (m - m₁)
    rw [Nat.add_sub_of_le hm] at h
    exact h.symm
  rw [hsol, torusBin_nsmul_eq (B := 1) (by decide) (mul_one _), Nat.div_one,
    torusBin_coarsen hr ((x k.1).1 m)]

/-- Predicate for `6`-adic cylinder subsets of `ℤ → Solenoid6`. -/
def IsCylSet (C : Set (ℤ → Solenoid6)) : Prop :=
  ∃ (K m r : ℕ) (S : Set (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r))),
    C = (cylMap K m r) ⁻¹' S

theorem isCylSet_empty : IsCylSet ∅ :=
  ⟨0, 0, 0, ∅, rfl⟩

theorem isCylSet_univ : IsCylSet Set.univ :=
  ⟨0, 0, 0, Set.univ, rfl⟩

theorem IsCylSet.compl {C : Set (ℤ → Solenoid6)} (hC : IsCylSet C) : IsCylSet Cᶜ := by
  rcases hC with ⟨K, m, r, S, rfl⟩
  exact ⟨K, m, r, Sᶜ, rfl⟩

theorem IsCylSet.measurableSet {C : Set (ℤ → Solenoid6)} (hC : IsCylSet C) :
    MeasurableSet C := by
  rcases hC with ⟨K, m, r, S, rfl⟩
  exact (measurable_cylMap K m r) (Set.toFinite S).measurableSet

theorem IsCylSet.union {C₁ C₂ : Set (ℤ → Solenoid6)}
    (h₁ : IsCylSet C₁) (h₂ : IsCylSet C₂) : IsCylSet (C₁ ∪ C₂) := by
  rcases h₁ with ⟨K₁, m₁, r₁, S₁, rfl⟩
  rcases h₂ with ⟨K₂, m₂, r₂, S₂, rfl⟩
  let K := max K₁ K₂
  let m := max m₁ m₂
  let r := max (r₁ + (m - m₁)) (r₂ + (m - m₂))
  obtain ⟨π₁, hπ₁⟩ :=
    cylMap_factors (K := K) (m := m) (r := r) (le_max_left K₁ K₂) (le_max_left m₁ m₂)
      (le_max_left _ _)
  obtain ⟨π₂, hπ₂⟩ :=
    cylMap_factors (K := K) (m := m) (r := r) (le_max_right K₁ K₂) (le_max_right m₁ m₂)
      (le_max_right _ _)
  refine ⟨K, m, r, (π₁ ⁻¹' S₁) ∪ (π₂ ⁻¹' S₂), ?_⟩
  ext x
  simp [hπ₁ x, hπ₂ x]

theorem symmDiff_union_subset {α : Type*} (A₁ A₂ B₁ B₂ : Set α) :
    symmDiff (A₁ ∪ A₂) (B₁ ∪ B₂) ⊆ symmDiff A₁ B₁ ∪ symmDiff A₂ B₂ := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
  tauto

theorem symmDiff_trans_subset {α : Type*} (A B C : Set α) :
    symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
  tauto

theorem cylApprox_finset_biUnion (μ : Measure (ℤ → Solenoid6)) [IsProbabilityMeasure μ]
    {f : ℕ → Set (ℤ → Solenoid6)}
    (hf : ∀ i, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C, IsCylSet C ∧ μ (symmDiff (f i) C) < ε) :
    ∀ (M : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
      ∃ C, IsCylSet C ∧ μ (symmDiff (⋃ i ∈ Finset.range M, f i) C) < ε
  | 0, ε, hε => by
      refine ⟨∅, isCylSet_empty, ?_⟩
      simp [pos_iff_ne_zero.mpr hε]
  | M + 1, ε, hε => by
      have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε, by norm_num⟩
      obtain ⟨C₁, hC₁, hm₁⟩ := cylApprox_finset_biUnion μ hf M (ε / 2) hε2
      obtain ⟨C₂, hC₂, hm₂⟩ := hf M (ε / 2) hε2
      refine ⟨C₁ ∪ C₂, hC₁.union hC₂, ?_⟩
      have hu : (⋃ i ∈ Finset.range (M + 1), f i) =
          (⋃ i ∈ Finset.range M, f i) ∪ f M := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, hxi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Or.inl ⟨i, hlt, hxi⟩
          · exact Or.inr hxi
        · rintro (⟨i, hi, hxi⟩ | hxM)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
          · exact ⟨M, Nat.lt_succ_self M, hxM⟩
      rw [hu]
      calc μ (symmDiff ((⋃ i ∈ Finset.range M, f i) ∪ f M) (C₁ ∪ C₂))
          ≤ μ (symmDiff (⋃ i ∈ Finset.range M, f i) C₁ ∪ symmDiff (f M) C₂) :=
            measure_mono (symmDiff_union_subset _ _ _ _)
        _ ≤ μ (symmDiff (⋃ i ∈ Finset.range M, f i) C₁) + μ (symmDiff (f M) C₂) :=
            measure_union_le _ _
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hm₁ hm₂
        _ = ε := ENNReal.add_halves ε

/-- The σ-algebra of Borel sets approximable in symmetric-difference measure by `6`-adic cylinders. -/
def cylApproxMeasurableSpace (μ : Measure (ℤ → Solenoid6)) [IsProbabilityMeasure μ] :
    MeasurableSpace (ℤ → Solenoid6) where
  MeasurableSet' E :=
    MeasurableSet E ∧ ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C, IsCylSet C ∧ μ (symmDiff E C) < ε
  measurableSet_empty :=
    ⟨MeasurableSet.empty, fun ε hε => ⟨∅, isCylSet_empty, by simp [pos_iff_ne_zero.mpr hε]⟩⟩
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
    · refine ⟨∅, isCylSet_empty, ?_⟩
      exact lt_of_le_of_lt ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        ENNReal.one_lt_top
    have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε, by norm_num⟩
    let U : Set (ℤ → Solenoid6) := ⋃ i, f i
    let UM : ℕ → Set (ℤ → Solenoid6) := fun M => ⋃ i ∈ Finset.range M, f i
    have hUM_meas : ∀ M, MeasurableSet (UM M) :=
      fun M => Finset.measurableSet_biUnion _ fun i _ => (hf i).1
    have hUM_mono : Monotone UM := fun M₁ M₂ hle x hx => by
      simp only [UM, Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨i, hi, hxi⟩
      exact ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hle), hxi⟩
    have hUM_union : (⋃ M, UM M) = U := by
      ext x
      simp only [UM, U, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨M, i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
    have htend : Tendsto (fun M => μ (UM M)) atTop (𝓝 (μ U)) := by
      rw [← hUM_union]
      exact tendsto_measure_iUnion_atTop hUM_mono
    have hdiff_tend : Tendsto (fun M => μ (U \ UM M)) atTop (𝓝 0) := by
      have hsub_eq : ∀ M, μ (U \ UM M) = μ U - μ (UM M) := fun M =>
        measure_sdiff (fun x hx => hUM_union ▸ Set.mem_iUnion.mpr ⟨M, hx⟩)
          (hUM_meas M).nullMeasurableSet (measure_ne_top μ _)
      simp_rw [hsub_eq]
      rw [← tsub_self (μ U)]
      exact ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl (measure_ne_top μ U))
    have hev : ∀ᶠ M in atTop, μ (U \ UM M) < ε / 2 :=
      hdiff_tend.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hε2))
    obtain ⟨M, hM⟩ := hev.exists
    obtain ⟨C, hC, hmC⟩ := cylApprox_finset_biUnion μ (fun i => (hf i).2) M (ε / 2) hε2
    refine ⟨C, hC, ?_⟩
    have hsym_sub : symmDiff U (UM M) = U \ UM M :=
      symmDiff_of_ge fun x hx => hUM_union ▸ Set.mem_iUnion.mpr ⟨M, hx⟩
    calc μ (symmDiff U C)
        ≤ μ (symmDiff U (UM M) ∪ symmDiff (UM M) C) :=
          measure_mono (symmDiff_trans_subset U (UM M) C)
      _ ≤ μ (symmDiff U (UM M)) + μ (symmDiff (UM M) C) := measure_union_le _ _
      _ = μ (U \ UM M) + μ (symmDiff (UM M) C) := by rw [hsym_sub]
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hM hmC
      _ = ε := ENNReal.add_halves ε

theorem isCylSet_mem_cylApprox (μ : Measure (ℤ → Solenoid6)) [IsProbabilityMeasure μ]
    {C : Set (ℤ → Solenoid6)} (hC : IsCylSet C) :
    (cylApproxMeasurableSpace μ).MeasurableSet' C :=
  ⟨hC.measurableSet, fun ε hε => ⟨C, hC, by rw [symmDiff_self]; simp [pos_iff_ne_zero.mpr hε]⟩⟩

theorem null_mem_cylApprox (μ : Measure (ℤ → Solenoid6)) [IsProbabilityMeasure μ]
    {E : Set (ℤ → Solenoid6)} (hEm : MeasurableSet E) (hE0 : μ E = 0) :
    (cylApproxMeasurableSpace μ).MeasurableSet' E :=
  ⟨hEm, fun ε hε => ⟨∅, isCylSet_empty, by
    have hse : symmDiff E ∅ = E := by ext x; simp [Set.mem_symmDiff]
    rw [hse, hE0]
    exact pos_iff_ne_zero.mpr hε⟩⟩

theorem le_cylApproxMeasurableSpace (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    (inferInstance : MeasurableSpace (ℤ → Solenoid6)) ≤
      cylApproxMeasurableSpace (Measure.infinitePi (fun _ : ℤ => ν)) := by
  let μ := Measure.infinitePi (fun _ : ℤ => ν)
  change MeasurableSpace.pi ≤ cylApproxMeasurableSpace μ
  refine iSup_le fun k => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  change (Subtype.instMeasurableSpace : MeasurableSpace Solenoid6) ≤ _
  have hsol_ms : (Subtype.instMeasurableSpace : MeasurableSpace Solenoid6) =
      ⨆ m : ℕ, MeasurableSpace.comap (fun t : Solenoid6 => t.1 m) inferInstance := by
    change MeasurableSpace.comap Subtype.val MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_congr fun m => by rw [MeasurableSpace.comap_comp]; rfl
  refine le_trans (le_of_eq hsol_ms) (iSup_le fun m => ?_)
  rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
  have hcircle_le : (inferInstance : MeasurableSpace (AddCircle (1 : ℝ))) ≤
      MeasurableSpace.comap torusVal (borel ℝ) := by
    have hid : (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) =
        ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ torusVal := by
      funext θ; exact (coe_torusVal θ).symm
    have hmeas_coe : Measurable ((↑) : ℝ → AddCircle (1 : ℝ)) :=
      (AddCircle.continuous_mk' 1).measurable
    intro U hU
    have hpre : U = torusVal ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' U) := by
      conv_lhs => rw [← Set.preimage_id (s := U), hid, Set.preimage_comp]
    refine ⟨((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' U, ?_, hpre.symm⟩
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact hmeas_coe hU
  refine le_trans (MeasurableSpace.comap_mono hcircle_le) ?_
  rw [MeasurableSpace.comap_comp, borel_eq_generateFrom_Ici, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  change (cylApproxMeasurableSpace μ).MeasurableSet'
    {x : ℤ → Solenoid6 | c ≤ torusVal ((x k).1 m)}
  by_cases hc0 : c ≤ 0
  · have : {x : ℤ → Solenoid6 | c ≤ torusVal ((x k).1 m)} = Set.univ := by
      ext x; simp [hc0.trans (torusVal_nonneg _)]
    rw [this]; exact isCylSet_mem_cylApprox μ isCylSet_univ
  · rw [not_le] at hc0
    by_cases hc1 : 1 ≤ c
    · have : {x : ℤ → Solenoid6 | c ≤ torusVal ((x k).1 m)} = ∅ := by
        ext x; simp [not_le.mpr ((torusVal_lt_one _).trans_le hc1)]
      rw [this]; exact (cylApproxMeasurableSpace μ).measurableSet_empty
    · rw [not_le] at hc1
      have hdecomp : {x : ℤ → Solenoid6 | c ≤ torusVal ((x k).1 m)} =
          {x : ℤ → Solenoid6 | (x k).1 m = ((c : ℝ) : AddCircle (1 : ℝ))} ∪
          ⋃ (r : ℕ), {x : ℤ → Solenoid6 |
            c < (((torusBin r ((x k).1 m)).1 : ℝ) / (6 : ℝ) ^ r)} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · left
            rw [heq, coe_torusVal]
          · right
            have hdiff_pos : 0 < torusVal ((x k).1 m) - c := sub_pos.mpr hlt
            obtain ⟨r, hr⟩ : ∃ r : ℕ, (torusVal ((x k).1 m) - c)⁻¹ < (6 : ℝ) ^ r := by
              have ht := tendsto_pow_atTop_atTop_of_one_lt (r := (6 : ℝ)) (by norm_num)
              exact (ht.eventually (eventually_gt_atTop _)).exists
            refine ⟨r, ?_⟩
            have h6pos : (0 : ℝ) < (6 : ℝ) ^ r := by positivity
            have h1_6 : 1 / (6 : ℝ) ^ r < torusVal ((x k).1 m) - c := by
              rw [one_div]
              exact inv_lt_of_inv_lt₀ hdiff_pos hr
            have hfl : torusVal ((x k).1 m) * (6 : ℝ) ^ r <
                ((torusBin r ((x k).1 m)).1 : ℝ) + 1 := Nat.lt_floor_add_one _
            have hdiv_lt : torusVal ((x k).1 m) - 1 / (6 : ℝ) ^ r <
                ((torusBin r ((x k).1 m)).1 : ℝ) / (6 : ℝ) ^ r := by
              rw [lt_div_iff₀ h6pos, sub_mul, div_mul_cancel₀ 1 h6pos.ne']
              linarith
            linarith
        · rintro (heq | ⟨r, hr⟩)
          · rw [heq, torusVal_coe_fract, Int.fract_eq_self.mpr ⟨hc0.le, hc1⟩]
          · have h6pos : (0 : ℝ) < (6 : ℝ) ^ r := by positivity
            have hfl : (((torusBin r ((x k).1 m)).1 : ℝ)) ≤
                torusVal ((x k).1 m) * (6 : ℝ) ^ r :=
              Nat.floor_le (mul_nonneg (torusVal_nonneg _) h6pos.le)
            have hle : ((torusBin r ((x k).1 m)).1 : ℝ) / (6 : ℝ) ^ r ≤
                torusVal ((x k).1 m) := (div_le_iff₀ h6pos).mpr hfl
            exact (hr.trans_le hle).le
      rw [hdecomp]
      let f_u : ℕ → Set (ℤ → Solenoid6) := fun idx =>
        if idx = 0 then
          {x : ℤ → Solenoid6 | (x k).1 m = ((c : ℝ) : AddCircle (1 : ℝ))}
        else
          (⋃ (r : ℕ), {x : ℤ → Solenoid6 |
            c < (((torusBin r ((x k).1 m)).1 : ℝ) / (6 : ℝ) ^ r)})
      have hu_nat : {x : ℤ → Solenoid6 | (x k).1 m = ((c : ℝ) : AddCircle (1 : ℝ))} ∪
          (⋃ (r : ℕ), {x : ℤ → Solenoid6 |
            c < (((torusBin r ((x k).1 m)).1 : ℝ) / (6 : ℝ) ^ r)}) =
          ⋃ (idx : ℕ), f_u idx := by
        ext x
        constructor
        · rintro (h1 | h2)
          · exact Set.mem_iUnion.mpr ⟨0, h1⟩
          · exact Set.mem_iUnion.mpr ⟨1, h2⟩
        · intro hx
          rcases Set.mem_iUnion.mp hx with ⟨idx, hidx⟩
          by_cases h0 : idx = 0
          · subst h0; exact Or.inl hidx
          · dsimp only [f_u] at hidx
            simp only [h0, ↓reduceIte] at hidx
            exact Or.inr hidx
      rw [hu_nat]
      refine (cylApproxMeasurableSpace μ).measurableSet_iUnion f_u fun idx => ?_
      dsimp only [f_u]
      by_cases hidx0 : idx = 0
      · simp only [hidx0, ↓reduceIte]
        have hsing_meas : MeasurableSet
            {x : ℤ → Solenoid6 | (x k).1 m = ((c : ℝ) : AddCircle (1 : ℝ))} :=
          isClosed_eq (((continuous_apply m).comp continuous_subtypeVal).comp (continuous_apply k))
            continuous_const |>.measurableSet
        have hsing_zero : μ {x : ℤ → Solenoid6 | (x k).1 m = ((c : ℝ) : AddCircle (1 : ℝ))} = 0 := by
          have hpre : {x : ℤ → Solenoid6 | (x k).1 m = ((c : ℝ) : AddCircle (1 : ℝ))} =
              (Function.eval k) ⁻¹' {t : Solenoid6 | t.1 m = ((c : ℝ) : AddCircle (1 : ℝ))} := rfl
          have htm : MeasurableSet {t : Solenoid6 | t.1 m = ((c : ℝ) : AddCircle (1 : ℝ))} :=
            isClosed_eq ((continuous_apply m).comp continuous_subtypeVal) continuous_const |>.measurableSet
          rw [hpre, (measurePreserving_eval_infinitePi (fun _ : ℤ => ν) k).measure_preimage
            htm.nullMeasurableSet]
          exact measure_singleton_proj_zero ν m _
        exact null_mem_cylApprox μ hsing_meas hsing_zero
      · simp only [hidx0, ↓reduceIte]
        refine (cylApproxMeasurableSpace μ).measurableSet_iUnion _ fun r => ?_
        refine isCylSet_mem_cylApprox μ ?_
        let K := k.natAbs
        have hk_mem : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact ⟨K, m, r,
          {w | c < ((w ⟨k, hk_mem⟩).1 : ℝ) / (6 : ℝ) ^ r}, rfl⟩

theorem cylApprox_finset_common {n : ℕ} (K_i m_i r_i : Fin n → ℕ)
    (S_i : ∀ i : Fin n, Set (↥(Finset.Icc (-(K_i i : ℤ)) (K_i i : ℤ)) → Fin (6 ^ (r_i i)))) :
    ∃ (K m r : ℕ)
      (T_i : Fin n → Set (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r))),
      ∀ i : Fin n, (cylMap (K_i i) (m_i i) (r_i i)) ⁻¹' (S_i i) = (cylMap K m r) ⁻¹' (T_i i) := by
  let K : ℕ := Finset.univ.sup K_i
  let m : ℕ := Finset.univ.sup m_i
  let r : ℕ := Finset.univ.sup (fun i => r_i i + (m - m_i i))
  have hfac : ∀ i : Fin n,
      ∃ π : (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r)) →
          (↥(Finset.Icc (-(K_i i : ℤ)) (K_i i : ℤ)) → Fin (6 ^ (r_i i))),
        ∀ x, cylMap (K_i i) (m_i i) (r_i i) x = π (cylMap K m r x) := fun i =>
    cylMap_factors
      (Finset.le_sup (f := K_i) (Finset.mem_univ i))
      (Finset.le_sup (f := m_i) (Finset.mem_univ i))
      (Finset.le_sup (f := fun j => r_i j + (m - m_i j)) (Finset.mem_univ i))
  choose π hπ using hfac
  refine ⟨K, m, r, fun i => (π i) ⁻¹' (S_i i), fun i => ?_⟩
  ext x; simp [hπ i x]

theorem approx_partition_by_cyl (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) (p : (ℤ → Solenoid6) → Fin n) (hp : Measurable p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K m r : ℕ) (ψ : (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r)) → Fin n),
      (Measure.infinitePi (fun _ : ℤ => ν)
        {x | p x ≠ ψ (cylMap K m r x)}).toReal < δ := by
  classical
  let μ := Measure.infinitePi (fun _ : ℤ => ν)
  let η : ℝ≥0∞ := ENNReal.ofReal (δ / (2 * (n : ℝ)))
  have hη : η ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos hδ (by positivity)
  have hex : ∀ i : Fin n, ∃ C, IsCylSet C ∧ μ (symmDiff (p ⁻¹' {i}) C) < η := fun i =>
    (le_cylApproxMeasurableSpace ν (p ⁻¹' {i}) (hp (measurableSet_singleton i))).2 η hη
  choose C hC hmC using hex
  choose K_i m_i r_i S_i hC_eq using hC
  obtain ⟨K, m, r, T_i, hT_eq⟩ := cylApprox_finset_common K_i m_i r_i S_i
  let ψ : (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r)) → Fin n :=
    fun w => if h : ∃ i : Fin n, w ∈ T_i i then Classical.choose h else ⟨0, hn⟩
  refine ⟨K, m, r, ψ, ?_⟩
  have hsub : {x | p x ≠ ψ (cylMap K m r x)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), symmDiff (p ⁻¹' {i}) ((cylMap K m r) ⁻¹' (T_i i)) := by
    intro x hx
    change p x ≠ ψ (cylMap K m r x) at hx
    rw [Set.mem_iUnion₂]
    by_cases hex_w : ∃ i : Fin n, cylMap K m r x ∈ T_i i
    · let j := Classical.choose hex_w
      have hj_mem : cylMap K m r x ∈ T_i j := Classical.choose_spec hex_w
      have hψ : ψ (cylMap K m r x) = j := by
        dsimp only [ψ, j]
        exact dite_eq_left_of_eq_true (eq_true hex_w)
      have hpj : p x ≠ j := by rwa [← hψ]
      refine ⟨j, Finset.mem_univ j, Or.inr ⟨hj_mem, hpj⟩⟩
    · push Not at hex_w
      refine ⟨p x, Finset.mem_univ (p x), Or.inl ⟨rfl, hex_w (p x)⟩⟩
  have hsum_lt : μ {x | p x ≠ ψ (cylMap K m r x)} ≤ (n : ℝ≥0∞) * η := by
    calc μ {x | p x ≠ ψ (cylMap K m r x)}
        ≤ μ (⋃ i ∈ (Finset.univ : Finset (Fin n)),
            symmDiff (p ⁻¹' {i}) ((cylMap K m r) ⁻¹' (T_i i))) := measure_mono hsub
      _ ≤ ∑ i : Fin n, μ (symmDiff (p ⁻¹' {i}) ((cylMap K m r) ⁻¹' (T_i i))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _i : Fin n, η := Finset.sum_le_sum fun i _ => by
          rw [← hT_eq i, ← hC_eq i]
          exact (hmC i).le
      _ = (n : ℝ≥0∞) * η := by simp [nsmul_eq_mul]
  have hfin : (n : ℝ≥0∞) * η ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
  have htoReal_le : (μ {x | p x ≠ ψ (cylMap K m r x)}).toReal ≤ ((n : ℝ≥0∞) * η).toReal :=
    (ENNReal.toReal_le_toReal (measure_ne_top μ _) hfin).mpr hsum_lt
  have hrhs : ((n : ℝ≥0∞) * η).toReal = δ / 2 := by
    dsimp [η]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (div_nonneg hδ.le (by positivity))]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

theorem shannonEntropy_joinOver_folnerBox_cyl_le (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    {n K m r N : ℕ} (hN : 1 ≤ N)
    (ψ : (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r)) → Fin n) :
    shannonEntropy (Measure.infinitePi (fun _ : ℤ => ν))
      (joinOver (solenoidMPSystemOfHaar ν) (Heisenberg3.folnerBox N)
        (fun x => ψ (cylMap K m r x))) ≤
      ((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6 := by
  let μ := Measure.infinitePi (fun _ : ℤ => ν)
  let S := solenoidMPSystemOfHaar ν
  let M : ℕ := N ^ 2 + N * K
  let Ψ := cylMap (K + N) (m + M) (r + 2 * M)
  have hΨ_meas : ∀ w, MeasurableSet (Ψ ⁻¹' {w}) :=
    fun w => (measurable_cylMap (K + N) (m + M) (r + 2 * M)) (Set.toFinite {w}).measurableSet
  have hfactors :
      ∃ π : (↥(Finset.Icc (-((K + N : ℕ) : ℤ)) ((K + N : ℕ) : ℤ)) → Fin (6 ^ (r + 2 * M))) →
          (↥(Heisenberg3.folnerBox N) → Fin n),
        ∀ x, joinOver S (Heisenberg3.folnerBox N) (fun y => ψ (cylMap K m r y)) x = π (Ψ x) := by
    have hg_factor : ∀ g : ↥(Heisenberg3.folnerBox N),
        ∃ π_g : (↥(Finset.Icc (-((K + N : ℕ) : ℤ)) ((K + N : ℕ) : ℤ)) → Fin (6 ^ (r + 2 * M))) →
            Fin n,
          ∀ x, ψ (cylMap K m r (solenoidAct g.1 x)) = π_g (Ψ x) := by
      intro ⟨g, hg⟩
      unfold Heisenberg3.folnerBox at hg
      rw [Finset.mem_image] at hg
      rcases hg with ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩
      simp only [Finset.mem_product, Finset.mem_Icc] at habc
      rcases habc with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ⟨hc1, hc2⟩⟩
      have hk_factor : ∀ k : ↥(Finset.Icc (-(K : ℤ)) (K : ℤ)),
          ∃ f_k : Fin (6 ^ (r + 2 * M)) → Fin (6 ^ r),
            ∃ hk_shift : k.1 - a ∈ Finset.Icc (-((K + N : ℕ) : ℤ)) ((K + N : ℕ) : ℤ),
              ∀ x, torusBin r (((solenoidAct (Heisenberg3.V ^ b * Heisenberg3.U ^ a * Heisenberg3.Z ^ c) x) k.1).1 m) =
                f_k (Ψ x ⟨k.1 - a, hk_shift⟩) := by
        intro ⟨k, hk⟩
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        have hk_shift : k - a ∈ Finset.Icc (-((K + N : ℕ) : ℤ)) ((K + N : ℕ) : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hb_abs : |b| ≤ (M : ℤ) := by
          have hNM : (N : ℤ) ≤ (M : ℤ) := by
            dsimp [M]
            have : (N : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith
            nlinarith
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hd_abs : |c - b * k| ≤ (M : ℤ) := by
          have hbk : |b * k| ≤ (N : ℤ) * (K : ℤ) := by
            rw [abs_mul]
            exact mul_le_mul (abs_le.mpr ⟨hb1, hb2⟩) (abs_le.mpr ⟨hk1, hk2⟩)
              (abs_nonneg k) (by positivity)
          have hc_abs : |c| ≤ (N : ℤ) ^ 2 := abs_le.mpr ⟨hc1, hc2⟩
          have htri : |c - b * k| ≤ |c| + |b * k| := by
            simpa [sub_eq_add_neg] using abs_add_le c (-(b * k))
          dsimp [M]; linarith
        let u : ℕ := (b + (M : ℤ)).toNat
        let v : ℕ := ((c - b * k) + (M : ℤ)).toNat
        have hu : (u : ℤ) = b + (M : ℤ) := Int.toNat_of_nonneg (by linarith [(abs_le.mp hb_abs).1])
        have hv : (v : ℤ) = (c - b * k) + (M : ℤ) :=
          Int.toNat_of_nonneg (by linarith [(abs_le.mp hd_abs).1])
        have hu_le : u ≤ 2 * M := by linarith [(abs_le.mp hb_abs).2]
        have hv_le : v ≤ 2 * M := by linarith [(abs_le.mp hd_abs).2]
        let A₀ : ℕ := 3 ^ u * 2 ^ v
        let B₀ : ℕ := 3 ^ (2 * M - u) * 2 ^ (2 * M - v)
        have hB₀ : 0 < B₀ :=
          Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
            (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
        have hAB₀ : A₀ * B₀ = 6 ^ (2 * M) := by
          calc (3 ^ u * 2 ^ v) * (3 ^ (2 * M - u) * 2 ^ (2 * M - v))
              = (3 ^ u * 3 ^ (2 * M - u)) * (2 ^ v * 2 ^ (2 * M - v)) := by ring
            _ = 3 ^ (u + (2 * M - u)) * 2 ^ (v + (2 * M - v)) := by rw [← pow_add, ← pow_add]
            _ = 3 ^ (2 * M) * 2 ^ (2 * M) := by
                rw [Nat.add_sub_of_le hu_le, Nat.add_sub_of_le hv_le]
            _ = (3 * 2) ^ (2 * M) := (Nat.mul_pow 3 2 (2 * M)).symm
        have h6r : 0 < 6 ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by decide))
        refine ⟨fun bin => ⟨(bin.1 / B₀) % (6 ^ r), Nat.mod_lt _ h6r⟩, hk_shift, fun x => ?_⟩
        apply Fin.ext
        have hact_k : solenoidAct (Heisenberg3.V ^ b * Heisenberg3.U ^ a * Heisenberg3.Z ^ c) x k =
            (perm3 ^ b) ((perm2 ^ (c - b * k)) (x (k - a))) := by
          rw [solenoidAct_eq, heisenberg3_VUZ_eq]
          have hexp : (c - b * a) - b * (k - a) = c - b * k := by ring
          dsimp
          rw [hexp]
        have hval : (((perm3 ^ b) ((perm2 ^ (c - b * k)) (x (k - a)))).1 m) =
            (A₀ : ℕ) • (x (k - a)).1 (m + M) := by
          let t' := (perm3 ^ b) ((perm2 ^ (c - b * k)) (x (k - a)))
          have heq_t' : (perm3 ^ M) ((perm2 ^ M) t') = (perm3 ^ u) ((perm2 ^ v) (x (k - a))) := by
            change (perm3 ^ (M : ℤ)) ((perm2 ^ (M : ℤ))
              ((perm3 ^ b) ((perm2 ^ (c - b * k)) (x (k - a))))) =
              (perm3 ^ (u : ℤ)) ((perm2 ^ (v : ℤ)) (x (k - a)))
            rw [perm23_zpow_comm (M : ℤ) b, perm3_zpow_add, perm2_zpow_add]
            have hu' : (M : ℤ) + b = (u : ℤ) := by omega
            have hv' : (M : ℤ) + (c - b * k) = (v : ℤ) := by omega
            rw [hu', hv']
          calc t'.1 m = (6 ^ M : ℕ) • t'.1 (m + M) := (solenoid_pow6_smul t' m M).symm
            _ = ((perm3 ^ M) ((perm2 ^ M) t')).1 (m + M) := by
                rw [perm32_npow_apply M M t' (m + M), ← Nat.mul_pow 3 2 M]
            _ = ((perm3 ^ u) ((perm2 ^ v) (x (k - a)))).1 (m + M) := by rw [heq_t']
            _ = (A₀ : ℕ) • (x (k - a)).1 (m + M) := perm32_npow_apply u v (x (k - a)) (m + M)
        rw [hact_k, hval, torusBin_nsmul_eq hB₀ hAB₀]
        rfl
      choose fk hks hfk_eq using hk_factor
      exact ⟨fun w => ψ (fun k => fk k (w ⟨k.1 - a, hks k⟩)), fun x => by
        congr 1; funext k; exact hfk_eq k x⟩
    choose π_g hπ_g using hg_factor
    exact ⟨fun w g => π_g g w, fun x => funext fun g => hπ_g g x⟩
  obtain ⟨π, hπ⟩ := hfactors
  have hle1 : shannonEntropy μ (joinOver S (Heisenberg3.folnerBox N)
      (fun x => ψ (cylMap K m r x))) ≤ shannonEntropy μ Ψ := by
    classical
    exact shannonEntropy_le_of_factors μ _ Ψ hΨ_meas π hπ
  have hle2 : shannonEntropy μ Ψ ≤
      Real.log (Fintype.card (↥(Finset.Icc (-((K + N : ℕ) : ℤ)) ((K + N : ℕ) : ℤ)) →
        Fin (6 ^ (r + 2 * M)))) :=
    shannonEntropy_le_log_card μ Ψ hΨ_meas
  have hcard : Fintype.card (↥(Finset.Icc (-((K + N : ℕ) : ℤ)) ((K + N : ℕ) : ℤ)) →
      Fin (6 ^ (r + 2 * M))) = 6 ^ ((2 * (K + N) + 1) * (r + 2 * M)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
    have hlen : (((K + N : ℕ) : ℤ) + 1 - -((K + N : ℕ) : ℤ)).toNat = 2 * (K + N) + 1 := by omega
    rw [hlen, ← pow_mul, mul_comm]
  rw [hcard, Nat.cast_pow, Real.log_pow] at hle2
  have hle : shannonEntropy μ (joinOver S (Heisenberg3.folnerBox N)
      (fun x => ψ (cylMap K m r x))) ≤
      (((2 * (K + N) + 1) * (r + 2 * M) : ℕ) : ℝ) * Real.log 6 :=
    hle1.trans hle2
  dsimp only [M] at hle
  push_cast at hle ⊢
  linarith

theorem shannonEntropy_fintype_congr {X α : Type*} [MeasurableSpace X]
    (i₁ i₂ : Fintype α) (μ : Measure X) (P : X → α) :
    @shannonEntropy X α _ i₁ μ P = @shannonEntropy X α _ i₂ μ P := by
  cases Subsingleton.elim i₁ i₂
  rfl

theorem discCondEntropy_fintype_congr {X α β : Type*} [MeasurableSpace X]
    (iα₁ iα₂ : Fintype α) (iβ₁ iβ₂ : Fintype β) (μ : Measure X) (P : X → α) (Q : X → β) :
    @discCondEntropy X α β _ iα₁ iβ₁ μ P Q = @discCondEntropy X α β _ iα₂ iβ₂ μ P Q := by
  cases Subsingleton.elim iα₁ iα₂
  cases Subsingleton.elim iβ₁ iβ₂
  rfl

theorem measurableSet_joinOver_singleton {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (F : Finset G) {n : ℕ}
    {p : X → Fin n} (hp : Measurable p) (a : F → Fin n) :
    MeasurableSet ((joinOver S F p) ⁻¹' {a}) := by
  have heq : (joinOver S F p) ⁻¹' {a} = ⋂ g : F, (fun x => p (S.act g.1 x)) ⁻¹' {a g} := by
    ext x
    simp [joinOver, funext_iff]
  rw [heq]
  have _ : Countable F := Finite.to_countable
  exact MeasurableSet.iInter fun g =>
    (hp.comp (S.mp g.1).measurable) (measurableSet_singleton (a g))

theorem tendsto_folner_poly_bound (K r : ℕ) :
    Tendsto (fun N : ℕ =>
      (((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6) /
        ((N : ℝ) ^ 4)) atTop (𝓝 0) := by
  let C : ℝ := ((2 * K + 3 : ℕ) : ℝ) * ((r + 2 * K + 2 : ℕ) : ℝ) * Real.log 6
  have h0 : Tendsto (fun N : ℕ => C * ((N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hnonneg : 0 ≤ (((2 * (K + N) + 1 : ℕ) : ℝ) *
      ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6) / ((N : ℝ) ^ 4) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hf1_nat : 2 * (K + N) + 1 ≤ (2 * K + 3) * N := by nlinarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hNN2 : N ≤ N ^ 2 := by nlinarith
  have hrN2 : r ≤ r * N ^ 2 := by simpa using Nat.mul_le_mul_left r hN2
  have hKN2 : N * K ≤ K * N ^ 2 := by
    rw [mul_comm N K]
    exact Nat.mul_le_mul_left K hNN2
  have hf2_nat : r + 2 * (N ^ 2 + N * K) ≤ (r + 2 * K + 2) * N ^ 2 := by
    calc r + 2 * (N ^ 2 + N * K) = r + 2 * N ^ 2 + 2 * (N * K) := by ring
      _ ≤ r * N ^ 2 + 2 * N ^ 2 + 2 * (K * N ^ 2) := by linarith
      _ = (r + 2 * K + 2) * N ^ 2 := by ring
  have hprod_nat : (2 * (K + N) + 1) * (r + 2 * (N ^ 2 + N * K)) ≤
      (2 * K + 3) * (r + 2 * K + 2) * N ^ 3 := by
    calc (2 * (K + N) + 1) * (r + 2 * (N ^ 2 + N * K))
        ≤ ((2 * K + 3) * N) * ((r + 2 * K + 2) * N ^ 2) := Nat.mul_le_mul hf1_nat hf2_nat
      _ = (2 * K + 3) * (r + 2 * K + 2) * N ^ 3 := by ring
  have hprod_real : ((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) ≤
      ((2 * K + 3 : ℕ) : ℝ) * ((r + 2 * K + 2 : ℕ) : ℝ) * ((N : ℝ) ^ 3) := by
    exact_mod_cast hprod_nat
  have hnum : ((2 * (K + N) + 1 : ℕ) : ℝ) *
      ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6 ≤ C * ((N : ℝ) ^ 3) := by
    dsimp [C]
    calc ((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6
        ≤ (((2 * K + 3 : ℕ) : ℝ) * ((r + 2 * K + 2 : ℕ) : ℝ) * ((N : ℝ) ^ 3)) * Real.log 6 :=
          mul_le_mul_of_nonneg_right hprod_real hlog6
      _ = (((2 * K + 3 : ℕ) : ℝ) * ((r + 2 * K + 2 : ℕ) : ℝ) * Real.log 6) * ((N : ℝ) ^ 3) := by
          ring
  calc (((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6) /
          ((N : ℝ) ^ 4)
      ≤ (C * ((N : ℝ) ^ 3)) / ((N : ℝ) ^ 4) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = C * ((N : ℝ)⁻¹) := by field_simp

theorem measurable_comp_cylMap {K m r n : ℕ}
    (ψ : (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r)) → Fin n) :
    Measurable (fun x => ψ (cylMap K m r x)) := by
  classical
  intro s _
  have heq : (fun x => ψ (cylMap K m r x)) ⁻¹' s =
      ⋃ w ∈ (Finset.univ.filter fun w => ψ w ∈ s),
        (⋂ k : ↥(Finset.Icc (-(K : ℤ)) (K : ℤ)),
          (fun x : ℤ → Solenoid6 => torusBin r ((x k.1).1 m)) ⁻¹' {w k}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨cylMap K m r x, hx, fun _ => rfl⟩,
      fun ⟨w, hw, hwk⟩ => by
        have hcw : cylMap K m r x = w := funext hwk
        rwa [hcw]⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun w _ => ?_
  have _ : Countable ↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) := Finite.to_countable
  exact MeasurableSet.iInter fun k => by
    have hcont : Continuous (fun x : ℤ → Solenoid6 => (x k.1).1 m) :=
      ((continuous_apply m).comp continuous_subtypeVal).comp (continuous_apply k.1)
    exact ((measurable_torusBin r).comp hcont.measurable) (measurableSet_singleton (w k))

open scoped Classical in
theorem shannonEntropy_joinOver_div_card_le {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ)
    {n : ℕ} (p q : X → Fin n) (hp : Measurable p) (hq : Measurable q)
    (F : Finset G) (hcard_pos : (0 : ℝ) < (F.card : ℝ)) :
    (F.card : ℝ)⁻¹ * shannonEntropy μ (joinOver S F p) ≤
      (F.card : ℝ)⁻¹ * shannonEntropy μ (joinOver S F q) + discCondEntropy μ p q := by
  have _ := S.isProb
  have hmp_join : ∀ a, MeasurableSet ((joinOver S F p) ⁻¹' {a}) :=
    measurableSet_joinOver_singleton S F hp
  have hmq_join : ∀ b, MeasurableSet ((joinOver S F q) ⁻¹' {b}) :=
    measurableSet_joinOver_singleton S F hq
  have hcond_join : discCondEntropy μ (joinOver S F p) (joinOver S F q) ≤
      (F.card : ℝ) * discCondEntropy μ p q :=
    discCondEntropy_joinOver_le S p q hp hq F
  have hjoin_le : shannonEntropy μ (joinOver S F p) ≤
      shannonEntropy μ (joinOver S F q) + (F.card : ℝ) * discCondEntropy μ p q :=
    (shannonEntropy_le_add_discCondEntropy μ _ _ hmp_join hmq_join).trans
      (add_le_add le_rfl hcond_join)
  calc (F.card : ℝ)⁻¹ * shannonEntropy μ (joinOver S F p)
      ≤ (F.card : ℝ)⁻¹ * (shannonEntropy μ (joinOver S F q) + (F.card : ℝ) * discCondEntropy μ p q) :=
        mul_le_mul_of_nonneg_left hjoin_le (inv_nonneg.mpr hcard_pos.le)
    _ = (F.card : ℝ)⁻¹ * shannonEntropy μ (joinOver S F q) + discCondEntropy μ p q := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

theorem shannonEntropy_le_trans_fintype_congr {X α : Type*} [MeasurableSpace X]
    (i₁ i₂ i₃ i₄ : Fintype α) (μ : Measure X) (P Q : X → α)
    {c d B : ℝ} (hc : 0 ≤ c)
    (h1 : c * @shannonEntropy X α _ i₂ μ P ≤ c * @shannonEntropy X α _ i₃ μ Q + d)
    (h2 : @shannonEntropy X α _ i₄ μ Q ≤ B) :
    c * @shannonEntropy X α _ i₁ μ P ≤ c * B + d := by
  cases Subsingleton.elim i₁ i₂
  cases Subsingleton.elim i₃ i₄
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hc) le_rfl)

theorem folnerBox_shannonEntropy_div_le (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    {n K : ℕ} (m : ℕ) {r N : ℕ} (hN1 : 1 ≤ N)
    (p : (ℤ → Solenoid6) → Fin n) (hp : Measurable p)
    (ψ : (↥(Finset.Icc (-(K : ℤ)) (K : ℤ)) → Fin (6 ^ r)) → Fin n) :
    ((Heisenberg3.folnerBox N).card : ℝ)⁻¹ *
      shannonEntropy (Measure.infinitePi (fun _ : ℤ => ν))
        (joinOver (solenoidMPSystemOfHaar ν) (Heisenberg3.folnerBox N) p) ≤
      (((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6) /
        ((N : ℝ) ^ 4) +
      discCondEntropy (Measure.infinitePi (fun _ : ℤ => ν)) p (fun x => ψ (cylMap K m r x)) := by
  let μ := Measure.infinitePi (fun _ : ℤ => ν)
  let S := solenoidMPSystemOfHaar ν
  let q : (ℤ → Solenoid6) → Fin n := fun x => ψ (cylMap K m r x)
  have hq : Measurable q := measurable_comp_cylMap ψ
  have hcard_ge : ((N : ℝ) ^ 4) ≤ ((Heisenberg3.folnerBox N).card : ℝ) :=
    folnerBox_card_ge_pow4 hN1
  have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos (by exact_mod_cast hN1) 4
  have hcard_pos : (0 : ℝ) < ((Heisenberg3.folnerBox N).card : ℝ) :=
    lt_of_lt_of_le hN4_pos hcard_ge
  have hd := shannonEntropy_joinOver_div_card_le S p q hp hq (Heisenberg3.folnerBox N) hcard_pos
  have hq_bound := shannonEntropy_joinOver_folnerBox_cyl_le ν (m := m) hN1 ψ
  have hdiv_le : ((Heisenberg3.folnerBox N).card : ℝ)⁻¹ *
      shannonEntropy μ (joinOver S (Heisenberg3.folnerBox N) p) ≤
      ((Heisenberg3.folnerBox N).card : ℝ)⁻¹ *
        (((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6) +
        discCondEntropy μ p q :=
    shannonEntropy_le_trans_fintype_congr _ _ _ _ μ _ _ (inv_nonneg.mpr hcard_pos.le) hd hq_bound
  have hnum_nonneg : 0 ≤ ((2 * (K + N) + 1 : ℕ) : ℝ) *
      ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg (by norm_num))
  have hq_div : ((Heisenberg3.folnerBox N).card : ℝ)⁻¹ *
      (((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6) ≤
      (((2 * (K + N) + 1 : ℕ) : ℝ) * ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6) /
        ((N : ℝ) ^ 4) := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hnum_nonneg hN4_pos hcard_ge
  exact hdiv_le.trans (add_le_add hq_div le_rfl)

theorem tendsto_folnerBox_shannonEntropy_div_zero (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    {n : ℕ} (p : (ℤ → Solenoid6) → Fin n) (hp : Measurable p) :
    Tendsto (fun N : ℕ =>
      ((Heisenberg3.folnerBox N).card : ℝ)⁻¹ *
        shannonEntropy (Measure.infinitePi (fun _ : ℤ => ν))
          (joinOver (solenoidMPSystemOfHaar ν) (Heisenberg3.folnerBox N) p)) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso; exact Fin.elim0 (p (fun _ => 0))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_discCondEntropy_lt n (half_pos hε)
  obtain ⟨K, m, r, ψ, hψ_close⟩ := approx_partition_by_cyl ν hn p hp hδpos
  have hcond_lt : discCondEntropy (Measure.infinitePi (fun _ : ℤ => ν)) p
      (fun x => ψ (cylMap K m r x)) < ε / 2 :=
    hδ _ p _ hp (measurable_comp_cylMap ψ) hψ_close
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_folner_poly_bound K r)) (ε / 2) (half_pos hε)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right 1 N₀) hN
  have hnonneg : 0 ≤ ((Heisenberg3.folnerBox N).card : ℝ)⁻¹ *
      shannonEntropy (Measure.infinitePi (fun _ : ℤ => ν))
        (joinOver (solenoidMPSystemOfHaar ν) (Heisenberg3.folnerBox N) p) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (shannonEntropy_nonneg (Measure.infinitePi (fun _ : ℤ => ν)) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hbound := folnerBox_shannonEntropy_div_le ν m hN1 p hp ψ
  have hpoly_lt := hN₀ N hNN₀
  rw [Real.dist_eq, sub_zero] at hpoly_lt
  have hpoly_lt' : (((2 * (K + N) + 1 : ℕ) : ℝ) *
      ((r + 2 * (N ^ 2 + N * K) : ℕ) : ℝ) * Real.log 6) / ((N : ℝ) ^ 4) < ε / 2 :=
    (le_abs_self _).trans_lt hpoly_lt
  linarith

theorem folnerPartitionEntropy_solenoid_eq_zero (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    {n : ℕ} (p : (ℤ → Solenoid6) → Fin n) (hp : Measurable p) :
    folnerPartitionEntropy (solenoidMPSystemOfHaar ν) Heisenberg3.folnerBox p = 0 := by
  have htend := tendsto_folnerBox_shannonEntropy_div_zero ν p hp
  unfold folnerPartitionEntropy
  refine Tendsto.limsup_eq (htend.congr fun N => ?_)
  exact congrArg (((Heisenberg3.folnerBox N).card : ℝ)⁻¹ * ·)
    (shannonEntropy_fintype_congr _ _ _ _)

theorem continuous_solenoidAct (g : Heisenberg3) : Continuous (solenoidAct g) := by
  refine continuous_pi fun k => ?_
  have heq : (fun x : ℤ → Solenoid6 => solenoidAct g x k) =
      fun x => solenoidContAut (g.c - g.b * (k - g.a)) g.b (x (k - g.a)) := rfl
  rw [heq]
  exact (solenoidContAut _ _).continuous.comp (continuous_apply (k - g.a))

theorem solenoidAct_add (g : Heisenberg3) (x y : ℤ → Solenoid6) :
    solenoidAct g (x + y) = solenoidAct g x + solenoidAct g y := by
  funext k
  exact (solenoidContAut (g.c - g.b * (k - g.a)) g.b).map_add (x (k - g.a)) (y (k - g.a))

/-- Theorem 7(a) for any probability additive Haar measure `ν` on `Solenoid6`
(including continuity and additivity of `solenoidAct g`). -/
theorem thm_solenoid_a_of_haarProb (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    ∃ S : MPSystem Heisenberg3 (ℤ → Solenoid6) (Measure.infinitePi (fun _ : ℤ => ν)),
      (∀ g x, S.act g x = solenoidAct g x) ∧
      (∀ g : Heisenberg3, Continuous (solenoidAct g) ∧
        ∀ x y : ℤ → Solenoid6, solenoidAct g (x + y) = solenoidAct g x + solenoidAct g y) ∧
      (∀ g : Heisenberg3, (∀ x, S.act g x = x) → g = 1) ∧
      systemFolnerEntropy S Heisenberg3.folnerBox = 0 := by
  refine ⟨solenoidMPSystemOfHaar ν, fun _ _ => rfl,
    fun g => ⟨continuous_solenoidAct g, solenoidAct_add g⟩, solenoidAct_faithful, ?_⟩
  unfold systemFolnerEntropy
  refine le_antisymm (iSup_le fun n => iSup_le fun p => iSup_le fun hp => ?_) zero_le
  rw [folnerPartitionEntropy_solenoid_eq_zero ν p hp]
  simp

/-- Normalized probability Haar measure `addHaarMeasure ⊤` on compact `Solenoid6`. -/
def solenoidNormHaar : Measure Solenoid6 :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts Solenoid6)

instance instIsAddHaarSolenoidNormHaar : solenoidNormHaar.IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

instance instIsProbSolenoidNormHaar : IsProbabilityMeasure solenoidNormHaar :=
  ⟨Measure.addHaarMeasure_self⟩

/-- Normalized product Haar probability measure on `ℤ → Solenoid6`. -/
def solenoidNormProductMeasure : Measure (ℤ → Solenoid6) :=
  Measure.infinitePi (fun _ : ℤ => solenoidNormHaar)

/-- Unconditional Theorem 7(a) on `solenoidNormProductMeasure`. -/
theorem thm_solenoid_a_normalized :
    ∃ S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidNormProductMeasure,
      (∀ g x, S.act g x = solenoidAct g x) ∧
      (∀ g : Heisenberg3, Continuous (solenoidAct g) ∧
        ∀ x y : ℤ → Solenoid6, solenoidAct g (x + y) = solenoidAct g x + solenoidAct g y) ∧
      (∀ g : Heisenberg3, (∀ x, S.act g x = x) → g = 1) ∧
      systemFolnerEntropy S Heisenberg3.folnerBox = 0 :=
  thm_solenoid_a_of_haarProb solenoidNormHaar

/-- Witness that `Solenoid6` admits proper `PositiveCompacts` whose associated `addHaarMeasure`
has total mass strictly greater than `1` (explaining why `addHaarMeasure ⊤` rather than
`addHaarMeasure (Classical.arbitrary _)` is required for unconditional probability normalization). -/
theorem exists_positiveCompacts_not_isProbabilityMeasure_addHaarMeasure :
    ∃ K : TopologicalSpace.PositiveCompacts Solenoid6,
      ¬ IsProbabilityMeasure (Measure.addHaarMeasure K) := by
  have hne : (0 : Solenoid6) ≠ solenoidRay (1 / 6) :=
    (solenoidRay_ne_zero_of_Ioo (by norm_num) (by norm_num)).symm
  obtain ⟨U, V, hUo, hVo, h0U, hptV, hdisj⟩ := t2_separation hne
  let K : TopologicalSpace.PositiveCompacts Solenoid6 :=
    ⟨⟨Vᶜ, hVo.isClosed_compl.isCompact⟩,
      ⟨0, interior_maximal hdisj.subset_compl_right hUo h0U⟩⟩
  refine ⟨K, fun hProb => ?_⟩
  have _ : (Measure.addHaarMeasure K).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_addHaarMeasure K
  have hK1 : Measure.addHaarMeasure K (Vᶜ) = 1 := Measure.addHaarMeasure_self
  have hVpos : 0 < Measure.addHaarMeasure K V :=
    hVo.measure_pos (Measure.addHaarMeasure K) ⟨solenoidRay (1 / 6), hptV⟩
  have huniv : Measure.addHaarMeasure K Set.univ = 1 := hProb.measure_univ
  have hsplit : Measure.addHaarMeasure K (Vᶜ ∪ V) =
      Measure.addHaarMeasure K (Vᶜ) + Measure.addHaarMeasure K V :=
    measure_union disjoint_compl_left hVo.measurableSet
  rw [Set.compl_union_self, huniv, hK1] at hsplit
  have hVreal_pos : 0 < (Measure.addHaarMeasure K V).toReal :=
    ENNReal.toReal_pos hVpos.ne' (measure_ne_top (Measure.addHaarMeasure K) V)
  have hr := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top (Measure.addHaarMeasure K) V),
    ENNReal.toReal_one] at hr
  linarith

/-! ## Section 3: Part (b) — Centralizer structure and explicit trivial-tail covariant filtrations -/

/-- Integer binomial coefficient `q(q - 1) / 2`. -/
def binom2 (q : ℤ) : ℤ :=
  (q * (q - 1)) / 2

theorem two_mul_binom2 (q : ℤ) : 2 * binom2 q = q * (q - 1) := by
  have hdvd : (2 : ℤ) ∣ q * (q - 1) := by
    rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  exact Int.mul_ediv_cancel' hdvd

@[simp] theorem binom2_zero : binom2 0 = 0 := by decide
@[simp] theorem binom2_one : binom2 1 = 0 := by decide

theorem binom2_add (q₁ q₂ : ℤ) : binom2 (q₁ + q₂) = binom2 q₁ + binom2 q₂ + q₁ * q₂ := by
  suffices 2 * binom2 (q₁ + q₂) = 2 * (binom2 q₁ + binom2 q₂ + q₁ * q₂) by omega
  rw [mul_add, mul_add, two_mul_binom2, two_mul_binom2, two_mul_binom2]
  ring

def homHeisAB (a₀ b₀ : ℤ) : Multiplicative ℤ →* Heisenberg3 where
  toFun x := ⟨Multiplicative.toAdd x * a₀, Multiplicative.toAdd x * b₀,
    -(a₀ * b₀ * binom2 (Multiplicative.toAdd x))⟩
  map_one' := by
    apply Heisenberg3.ext
    · change Multiplicative.toAdd (1 : Multiplicative ℤ) * a₀ = 0; simp
    · change Multiplicative.toAdd (1 : Multiplicative ℤ) * b₀ = 0; simp
    · change -(a₀ * b₀ * binom2 (Multiplicative.toAdd (1 : Multiplicative ℤ))) = 0; simp
  map_mul' x y := by
    apply Heisenberg3.ext
    · change Multiplicative.toAdd (x * y) * a₀ =
        Multiplicative.toAdd x * a₀ + Multiplicative.toAdd y * a₀
      rw [toAdd_mul]; ring
    · change Multiplicative.toAdd (x * y) * b₀ =
        Multiplicative.toAdd x * b₀ + Multiplicative.toAdd y * b₀
      rw [toAdd_mul]; ring
    · change -(a₀ * b₀ * binom2 (Multiplicative.toAdd (x * y))) =
        -(a₀ * b₀ * binom2 (Multiplicative.toAdd x)) +
          -(a₀ * b₀ * binom2 (Multiplicative.toAdd y)) -
          (Multiplicative.toAdd x * b₀) * (Multiplicative.toAdd y * a₀)
      rw [toAdd_mul, binom2_add]; ring

theorem heisAB_zpow (a₀ b₀ q : ℤ) :
    (⟨a₀, b₀, 0⟩ : Heisenberg3) ^ q = ⟨q * a₀, q * b₀, -(a₀ * b₀ * binom2 q)⟩ := by
  have h1 : homHeisAB a₀ b₀ (Multiplicative.ofAdd 1) = ⟨a₀, b₀, 0⟩ := by
    apply Heisenberg3.ext <;> simp [homHeisAB]
  rw [← h1, ← (homHeisAB a₀ b₀).map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
  rfl

theorem heisAB_Z_eq (a₀ b₀ q r : ℤ) :
    (⟨a₀, b₀, 0⟩ : Heisenberg3) ^ q * Heisenberg3.Z ^ r =
      ⟨q * a₀, q * b₀, r - a₀ * b₀ * binom2 q⟩ := by
  rw [heisAB_zpow, heisenberg3_Z_zpow]
  apply Heisenberg3.ext
  · change q * a₀ + 0 = q * a₀; ring
  · change q * b₀ + 0 = q * b₀; ring
  · change -(a₀ * b₀ * binom2 q) + r - (q * b₀) * 0 = r - a₀ * b₀ * binom2 q; ring

theorem mem_subVZ_iff (g : Heisenberg3) : g ∈ Heisenberg3.subVZ ↔ g.a = 0 := by
  constructor
  · intro hg
    let H0 : Subgroup Heisenberg3 :=
      { carrier := {x | x.a = 0}
        one_mem' := rfl
        mul_mem' := fun {x y} hx hy => by
          change x.a = 0 at hx; change y.a = 0 at hy; change x.a + y.a = 0; omega
        inv_mem' := fun {x} hx => by
          change x.a = 0 at hx; change -x.a = 0; omega }
    have hle : Heisenberg3.subVZ ≤ H0 := by
      unfold Heisenberg3.subVZ
      rw [Subgroup.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · rfl
      · rcases Set.mem_singleton_iff.mp hx' with rfl
        rfl
    exact hle hg
  · intro ha
    have heq' : Heisenberg3.V ^ g.b * Heisenberg3.Z ^ g.c = g := by
      rw [heisenberg3_V_zpow, heisenberg3_Z_zpow]
      apply Heisenberg3.ext
      · change (0 : ℤ) + 0 = g.a; omega
      · change g.b + 0 = g.b; ring
      · change 0 + g.c - g.b * 0 = g.c; ring
    rw [← heq']
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl rfl)) g.b)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr rfl)) g.c)

theorem centralizer_gcd_ne_zero {T : Heisenberg3} (ha : T.a ≠ 0) :
    (Int.gcd T.a T.b : ℤ) ≠ 0 := by
  exact_mod_cast Int.gcd_ne_zero_left ha

theorem centralizer_a0_ne_zero {T : Heisenberg3} (ha : T.a ≠ 0) :
    T.a / (Int.gcd T.a T.b : ℤ) ≠ 0 := by
  intro h0
  have hdvd : (Int.gcd T.a T.b : ℤ) ∣ T.a := Int.gcd_dvd_left T.a T.b
  have hTa : T.a = (T.a / (Int.gcd T.a T.b : ℤ)) * (Int.gcd T.a T.b : ℤ) :=
    (Int.ediv_mul_cancel hdvd).symm
  rw [h0, zero_mul] at hTa
  exact ha hTa

abbrev heisGcd (T : Heisenberg3) : ℤ := (Int.gcd T.a T.b : ℤ)
abbrev heisA0 (T : Heisenberg3) : ℤ := T.a / heisGcd T
abbrev heisB0 (T : Heisenberg3) : ℤ := T.b / heisGcd T
abbrev heisT0 (T : Heisenberg3) : Heisenberg3 := ⟨heisA0 T, heisB0 T, 0⟩

theorem mem_centralizer_heis_iff {T : Heisenberg3} (ha : T.a ≠ 0) (g : Heisenberg3) :
    g ∈ Subgroup.centralizer ({T} : Set Heisenberg3) ↔
      g = (heisT0 T) ^ (g.a / heisA0 T) *
        Heisenberg3.Z ^ (g.c + heisA0 T * heisB0 T * binom2 (g.a / heisA0 T)) := by
  let g₀ : ℤ := heisGcd T
  let a₀ : ℤ := heisA0 T
  let b₀ : ℤ := heisB0 T
  have hg₀ : g₀ ≠ 0 := centralizer_gcd_ne_zero ha
  have ha₀ : a₀ ≠ 0 := centralizer_a0_ne_zero ha
  have hTa : T.a = a₀ * g₀ := (Int.ediv_mul_cancel (Int.gcd_dvd_left T.a T.b)).symm
  have hTb : T.b = b₀ * g₀ := (Int.ediv_mul_cancel (Int.gcd_dvd_right T.a T.b)).symm
  constructor
  · intro hg
    have hcomm : T * g = g * T := Subgroup.mem_centralizer_iff.mp hg T rfl
    have hc_eq : (T * g).c = (g * T).c := congrArg Heisenberg3.c hcomm
    change T.c + g.c - T.b * g.a = g.c + T.c - g.b * T.a at hc_eq
    have hrel : T.b * g.a = g.b * T.a := by linarith
    rw [hTa, hTb] at hrel
    have hrel0 : b₀ * g.a = g.b * a₀ := by
      apply mul_right_cancel₀ hg₀
      calc (b₀ * g.a) * g₀ = b₀ * g₀ * g.a := by ring
        _ = g.b * (a₀ * g₀) := hrel
        _ = (g.b * a₀) * g₀ := by ring
    have hbez : g₀ = T.a * Int.gcdA T.a T.b + T.b * Int.gcdB T.a T.b :=
      Int.gcd_eq_gcd_ab T.a T.b
    have hbez0 : a₀ * Int.gcdA T.a T.b + b₀ * Int.gcdB T.a T.b = 1 := by
      apply mul_right_cancel₀ hg₀
      calc (a₀ * Int.gcdA T.a T.b + b₀ * Int.gcdB T.a T.b) * g₀
          = (a₀ * g₀) * Int.gcdA T.a T.b + (b₀ * g₀) * Int.gcdB T.a T.b := by ring
        _ = T.a * Int.gcdA T.a T.b + T.b * Int.gcdB T.a T.b := by rw [← hTa, ← hTb]
        _ = g₀ := hbez.symm
        _ = 1 * g₀ := (one_mul g₀).symm
    let q₀ : ℤ := g.a * Int.gcdA T.a T.b + g.b * Int.gcdB T.a T.b
    have hga : g.a = q₀ * a₀ := by
      calc g.a = g.a * (a₀ * Int.gcdA T.a T.b + b₀ * Int.gcdB T.a T.b) := by rw [hbez0, mul_one]
        _ = a₀ * (g.a * Int.gcdA T.a T.b) + (b₀ * g.a) * Int.gcdB T.a T.b := by ring
        _ = a₀ * (g.a * Int.gcdA T.a T.b) + (g.b * a₀) * Int.gcdB T.a T.b := by rw [hrel0]
        _ = q₀ * a₀ := by dsimp [q₀]; ring
    have hgb : g.b = q₀ * b₀ := by
      apply mul_right_cancel₀ ha₀
      calc g.b * a₀ = b₀ * g.a := hrel0.symm
        _ = b₀ * (q₀ * a₀) := by rw [hga]
        _ = (q₀ * b₀) * a₀ := by ring
    have hq_div : g.a / a₀ = q₀ := by
      rw [hga, Int.mul_ediv_cancel _ ha₀]
    change g = (⟨a₀, b₀, 0⟩ : Heisenberg3) ^ (g.a / a₀) *
      Heisenberg3.Z ^ (g.c + a₀ * b₀ * binom2 (g.a / a₀))
    rw [hq_div, heisAB_Z_eq]
    apply Heisenberg3.ext
    · exact hga
    · exact hgb
    · dsimp; ring
  · intro hdecomp
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, hdecomp, heisAB_Z_eq]
    apply Heisenberg3.ext
    · change T.a + (g.a / a₀) * a₀ = (g.a / a₀) * a₀ + T.a; ring
    · change T.b + (g.a / a₀) * b₀ = (g.a / a₀) * b₀ + T.b; ring
    · change T.c + (g.c + a₀ * b₀ * binom2 (g.a / a₀) - a₀ * b₀ * binom2 (g.a / a₀)) -
          T.b * ((g.a / a₀) * a₀) =
        (g.c + a₀ * b₀ * binom2 (g.a / a₀) - a₀ * b₀ * binom2 (g.a / a₀)) + T.c -
          ((g.a / a₀) * b₀) * T.a
      rw [hTa, hTb]; ring

theorem centralizer_heis_eq_closure {T : Heisenberg3} (ha : T.a ≠ 0) :
    Subgroup.centralizer ({T} : Set Heisenberg3) = Subgroup.closure {heisT0 T, Heisenberg3.Z} := by
  let a₀ : ℤ := heisA0 T
  have ha₀ : a₀ ≠ 0 := centralizer_a0_ne_zero ha
  apply le_antisymm
  · intro g hg
    rw [(mem_centralizer_heis_iff ha g).mp hg]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl rfl)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr rfl)) _)
  · rw [Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hT0 | hx'
    · rw [hT0]
      apply (mem_centralizer_heis_iff ha (heisT0 T)).mpr
      have hdiv1 : (heisT0 T).a / heisA0 T = 1 := Int.ediv_self ha₀
      rw [hdiv1, zpow_one, show (heisT0 T).c = 0 from rfl, binom2_one, mul_zero, add_zero,
        zpow_zero, mul_one]
    · rw [Set.mem_singleton_iff.mp hx']
      apply (mem_centralizer_heis_iff ha Heisenberg3.Z).mpr
      have hdiv0 : Heisenberg3.Z.a / heisA0 T = 0 := Int.zero_ediv a₀
      rw [hdiv0, zpow_zero, one_mul, show Heisenberg3.Z.c = 1 from rfl, binom2_zero, mul_zero,
        add_zero, zpow_one]

/-- Explicit homomorphism `φ : C_{H_3(ℤ)}(T) → ℤ` with `φ(T₀) = lam` and `φ(Z) = -1`. -/
def centralizerIntHom (T : Heisenberg3) (ha : T.a ≠ 0) (lam : ℤ) :
    IntHom (Subgroup.centralizer ({T} : Set Heisenberg3)) :=
  let a₀ : ℤ := heisA0 T
  let b₀ : ℤ := heisB0 T
  { toFun := fun g =>
      Multiplicative.ofAdd
        ((g.1.a / a₀) * lam - (g.1.c + a₀ * b₀ * binom2 (g.1.a / a₀)))
    map_one' := by
      have ha0 : (1 : Heisenberg3).a = 0 := rfl
      have hc0 : (1 : Heisenberg3).c = 0 := rfl
      change Multiplicative.ofAdd (((1 : Heisenberg3).a / a₀) * lam -
        ((1 : Heisenberg3).c + a₀ * b₀ * binom2 ((1 : Heisenberg3).a / a₀))) = 1
      rw [ha0, hc0, Int.zero_ediv, binom2_zero, zero_mul, mul_zero, add_zero, sub_zero]
      rfl
    map_mul' := fun g₁ g₂ => by
      have ha₀ : a₀ ≠ 0 := centralizer_a0_ne_zero ha
      let q₁ : ℤ := g₁.1.a / a₀
      let r₁ : ℤ := g₁.1.c + a₀ * b₀ * binom2 q₁
      let q₂ : ℤ := g₂.1.a / a₀
      let r₂ : ℤ := g₂.1.c + a₀ * b₀ * binom2 q₂
      have hg₁ : g₁.1 = (⟨a₀, b₀, 0⟩ : Heisenberg3) ^ q₁ * Heisenberg3.Z ^ r₁ :=
        (mem_centralizer_heis_iff ha g₁.1).mp g₁.2
      have hg₂ : g₂.1 = (⟨a₀, b₀, 0⟩ : Heisenberg3) ^ q₂ * Heisenberg3.Z ^ r₂ :=
        (mem_centralizer_heis_iff ha g₂.1).mp g₂.2
      have hprod : g₁.1 * g₂.1 =
          ⟨(q₁ + q₂) * a₀, (q₁ + q₂) * b₀, (r₁ + r₂) - a₀ * b₀ * binom2 (q₁ + q₂)⟩ := by
        rw [hg₁, hg₂, heisAB_Z_eq, heisAB_Z_eq]
        apply Heisenberg3.ext
        · change q₁ * a₀ + q₂ * a₀ = (q₁ + q₂) * a₀; ring
        · change q₁ * b₀ + q₂ * b₀ = (q₁ + q₂) * b₀; ring
        · change (r₁ - a₀ * b₀ * binom2 q₁) + (r₂ - a₀ * b₀ * binom2 q₂) -
              (q₁ * b₀) * (q₂ * a₀) =
            (r₁ + r₂) - a₀ * b₀ * binom2 (q₁ + q₂)
          rw [binom2_add]; ring
      have ha_prod : (g₁ * g₂).1.a / a₀ = q₁ + q₂ := by
        change (g₁.1 * g₂.1).a / a₀ = q₁ + q₂
        rw [hprod]
        exact Int.mul_ediv_cancel (q₁ + q₂) ha₀
      have hc_prod : (g₁ * g₂).1.c + a₀ * b₀ * binom2 ((g₁ * g₂).1.a / a₀) = r₁ + r₂ := by
        rw [ha_prod]
        change (g₁.1 * g₂.1).c + a₀ * b₀ * binom2 (q₁ + q₂) = r₁ + r₂
        rw [hprod]; dsimp; ring
      change Multiplicative.ofAdd (((g₁ * g₂).1.a / a₀) * lam -
          ((g₁ * g₂).1.c + a₀ * b₀ * binom2 ((g₁ * g₂).1.a / a₀))) =
        Multiplicative.ofAdd (q₁ * lam - r₁) * Multiplicative.ofAdd (q₂ * lam - r₂)
      rw [hc_prod, ha_prod, ← ofAdd_add]
      congr 1; ring }

theorem evalInt_centralizerIntHom {T : Heisenberg3} (ha : T.a ≠ 0) (lam : ℤ)
    (g : Subgroup.centralizer ({T} : Set Heisenberg3)) :
    evalInt (centralizerIntHom T ha lam) g =
      (g.1.a / heisA0 T) * lam - (g.1.c + heisA0 T * heisB0 T * binom2 (g.1.a / heisA0 T)) := rfl

/-- Quadratic integer valuation profile `κ(k)` satisfying `κ(k' + a₀) - κ(k') = b₀ k' - lam`. -/
def kappaShift (a₀ b₀ lam k : ℤ) : ℤ :=
  b₀ * a₀ * binom2 (k / a₀) + (b₀ * (k % a₀) - lam) * (k / a₀)

theorem kappaShift_step {a₀ : ℤ} (ha₀ : a₀ ≠ 0) (b₀ lam k' : ℤ) :
    kappaShift a₀ b₀ lam (k' + a₀) - kappaShift a₀ b₀ lam k' = b₀ * k' - lam := by
  have hmod : (k' + a₀) % a₀ = k' % a₀ := Int.add_emod_right k' a₀
  have h1 := Int.mul_ediv_add_emod (k' + a₀) a₀
  have h2 := Int.mul_ediv_add_emod k' a₀
  have hdiv : (k' + a₀) / a₀ = k' / a₀ + 1 := by
    rw [hmod] at h1
    have h3 : a₀ * ((k' + a₀) / a₀) = a₀ * (k' / a₀ + 1) := by linarith
    exact mul_left_cancel₀ ha₀ h3
  unfold kappaShift
  rw [hdiv, hmod, binom2_add, binom2_one]
  calc b₀ * a₀ * (binom2 (k' / a₀) + 0 + k' / a₀ * 1) +
          (b₀ * (k' % a₀) - lam) * (k' / a₀ + 1) -
        (b₀ * a₀ * binom2 (k' / a₀) + (b₀ * (k' % a₀) - lam) * (k' / a₀))
      = b₀ * (a₀ * (k' / a₀) + k' % a₀) - lam := by ring
    _ = b₀ * k' - lam := by rw [h2]

/-- Dyadic factor generating projections `π₂(κ, m, k, s)(x) = (α_2^{κ(k)-m} α_3^s (x_k))_0`. -/
def projDyadic (κ : ℤ → ℤ) (m k s : ℤ) (x : ℤ → Solenoid6) : AddCircle (1 : ℝ) :=
  (((perm2 ^ (κ k - m)) ((perm3 ^ s) (x k))).1 0)

/-- Dyadic sub-σ-algebra `ℱ_m` generated by `projDyadic κ m k s` for `k, s ∈ ℤ`. -/
def dyadicF (κ : ℤ → ℤ) (m : ℤ) : MeasurableSpace (ℤ → Solenoid6) :=
  ⨆ (k : ℤ) (s : ℤ), MeasurableSpace.comap (projDyadic κ m k s) inferInstance

/-- Triadic factor generating projections `π₃(m, k, s)(x) = (α_3^{-m} α_2^s (x_k))_0`. -/
def projTriadic (m k s : ℤ) (x : ℤ → Solenoid6) : AddCircle (1 : ℝ) :=
  (((perm3 ^ (-m)) ((perm2 ^ s) (x k))).1 0)

/-- Triadic sub-σ-algebra `ℱ_m` generated by `projTriadic m k s` for `k, s ∈ ℤ`. -/
def triadicF (m : ℤ) : MeasurableSpace (ℤ → Solenoid6) :=
  ⨆ (k : ℤ) (s : ℤ), MeasurableSpace.comap (projTriadic m k s) inferInstance

theorem continuous_projDyadic (κ : ℤ → ℤ) (m k s : ℤ) :
    Continuous (projDyadic κ m k s) := by
  have heq : projDyadic κ m k s =
      fun x : ℤ → Solenoid6 => ((solenoidContAut (κ k - m) s (x k)).1 0) := by
    funext x
    unfold projDyadic
    rw [solenoidContAut_apply, perm23_zpow_comm]
  rw [heq]
  exact ((continuous_apply 0).comp continuous_subtypeVal).comp
    ((solenoidContAut (κ k - m) s).continuous.comp (continuous_apply k))

theorem continuous_projTriadic (m k s : ℤ) :
    Continuous (projTriadic m k s) := by
  have heq : projTriadic m k s =
      fun x : ℤ → Solenoid6 => ((solenoidContAut s (-m) (x k)).1 0) := rfl
  rw [heq]
  exact ((continuous_apply 0).comp continuous_subtypeVal).comp
    ((solenoidContAut s (-m)).continuous.comp (continuous_apply k))

theorem dyadicF_le_ambient (κ : ℤ → ℤ) (m : ℤ) :
    dyadicF κ m ≤ (inferInstance : MeasurableSpace (ℤ → Solenoid6)) :=
  iSup₂_le fun k s => (continuous_projDyadic κ m k s).measurable.comap_le

theorem triadicF_le_ambient (m : ℤ) :
    triadicF m ≤ (inferInstance : MeasurableSpace (ℤ → Solenoid6)) :=
  iSup₂_le fun k s => (continuous_projTriadic m k s).measurable.comap_le

theorem dyadicF_mono (κ : ℤ → ℤ) : Monotone (dyadicF κ) := by
  refine monotone_int_of_le_succ fun m => iSup₂_le fun k s => ?_
  have hcomp : projDyadic κ m k s =
      (fun θ : AddCircle (1 : ℝ) => (2 : ℕ) • θ) ∘ projDyadic κ (m + 1) k s := by
    funext x
    unfold projDyadic
    have hexp : κ k - m = (1 : ℤ) + (κ k - (m + 1)) := by omega
    rw [hexp, ← perm2_zpow_add, zpow_one]
    rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact le_iSup₂_of_le k s (MeasurableSpace.comap_mono (continuous_nsmul 2).measurable.comap_le)

theorem triadicF_mono : Monotone triadicF := by
  refine monotone_int_of_le_succ fun m => iSup₂_le fun k s => ?_
  have hcomp : projTriadic m k s =
      (fun θ : AddCircle (1 : ℝ) => (3 : ℕ) • θ) ∘ projTriadic (m + 1) k s := by
    funext x
    unfold projTriadic
    have hexp : -m = (1 : ℤ) + -(m + 1) := by omega
    rw [hexp, ← perm3_zpow_add, zpow_one]
    rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact le_iSup₂_of_le k s (MeasurableSpace.comap_mono (continuous_nsmul 3).measurable.comap_le)

theorem iSup_dyadicF (κ : ℤ → ℤ) :
    (⨆ m : ℤ, dyadicF κ m) = (inferInstance : MeasurableSpace (ℤ → Solenoid6)) := by
  apply le_antisymm (iSup_le (dyadicF_le_ambient κ))
  change MeasurableSpace.pi ≤ _
  refine iSup_le fun k => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  have hsol_ms : (Subtype.instMeasurableSpace : MeasurableSpace Solenoid6) =
      ⨆ j : ℕ, MeasurableSpace.comap (fun t : Solenoid6 => t.1 j) inferInstance := by
    change MeasurableSpace.comap Subtype.val MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_congr fun j => by rw [MeasurableSpace.comap_comp]; rfl
  refine le_trans (le_of_eq hsol_ms) (iSup_le fun j => ?_)
  rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
  have heq : ((fun t : Solenoid6 => t.1 j) ∘ (fun x : ℤ → Solenoid6 => x k)) =
      projDyadic κ (κ k + (j : ℤ)) k (-(j : ℤ)) := by
    funext x
    unfold projDyadic
    have hexp : κ k - (κ k + (j : ℤ)) = -(j : ℤ) := by omega
    rw [hexp, perm23_neg_npow_apply j (x k) 0, Nat.zero_add]
    rfl
  rw [heq]
  exact le_iSup_of_le (κ k + (j : ℤ)) (le_iSup₂_of_le k (-(j : ℤ)) le_rfl)

theorem iSup_triadicF :
    (⨆ m : ℤ, triadicF m) = (inferInstance : MeasurableSpace (ℤ → Solenoid6)) := by
  apply le_antisymm (iSup_le triadicF_le_ambient)
  change MeasurableSpace.pi ≤ _
  refine iSup_le fun k => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  have hsol_ms : (Subtype.instMeasurableSpace : MeasurableSpace Solenoid6) =
      ⨆ j : ℕ, MeasurableSpace.comap (fun t : Solenoid6 => t.1 j) inferInstance := by
    change MeasurableSpace.comap Subtype.val MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_congr fun j => by rw [MeasurableSpace.comap_comp]; rfl
  refine le_trans (le_of_eq hsol_ms) (iSup_le fun j => ?_)
  rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
  have heq : ((fun t : Solenoid6 => t.1 j) ∘ (fun x : ℤ → Solenoid6 => x k)) =
      projTriadic (j : ℤ) k (-(j : ℤ)) := by
    funext x
    unfold projTriadic
    rw [← perm23_zpow_comm (-(j : ℤ)) (-(j : ℤ)), perm23_neg_npow_apply j (x k) 0, Nat.zero_add]
    rfl
  rw [heq]
  exact le_iSup_of_le (j : ℤ) (le_iSup₂_of_le k (-(j : ℤ)) le_rfl)

theorem sigmaAlgebraEqAE_of_eq {X : Type*} {mX : MeasurableSpace X} (μ : @Measure X mX)
    {m₁ m₂ : MeasurableSpace X} (h : m₁ = m₂) :
    SigmaAlgebraEqAE μ m₁ m₂ :=
  ⟨fun s hs => ⟨s, h ▸ hs, by simp⟩,
   fun s hs => ⟨s, h.symm ▸ hs, by simp⟩⟩

theorem comap_Zc_dyadicF (κ : ℤ → ℤ) (c m : ℤ) :
    MeasurableSpace.comap (solenoidAct ⟨0, 0, c⟩) (dyadicF κ m) = dyadicF κ (m - c) := by
  unfold dyadicF
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_congr fun k => iSup_congr fun s => ?_
  have heq : projDyadic κ m k s ∘ solenoidAct ⟨0, 0, c⟩ = projDyadic κ (m - c) k s := by
    funext x
    change (((perm2 ^ (κ k - m)) ((perm3 ^ s)
      ((perm3 ^ (0 : ℤ)) ((perm2 ^ (c - 0 * (k - 0))) (x (k - 0)))))).1 0) =
      (((perm2 ^ (κ k - (m - c))) ((perm3 ^ s) (x k))).1 0)
    rw [zpow_zero, Equiv.Perm.one_apply, sub_zero, zero_mul, sub_zero,
      ← perm23_zpow_comm c s, perm2_zpow_add]
    have hexp : (κ k - m) + c = κ k - (m - c) := by omega
    rw [hexp]
  rw [heq]

theorem comap_T0_dyadicF {a₀ : ℤ} (ha₀ : a₀ ≠ 0) (b₀ lam m : ℤ) :
    MeasurableSpace.comap (solenoidAct ⟨a₀, b₀, 0⟩) (dyadicF (kappaShift a₀ b₀ lam) m) =
      dyadicF (kappaShift a₀ b₀ lam) (m + lam) := by
  let κ := kappaShift a₀ b₀ lam
  change MeasurableSpace.comap (solenoidAct ⟨a₀, b₀, 0⟩) (dyadicF κ m) = dyadicF κ (m + lam)
  unfold dyadicF
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  have hcomp : ∀ k s : ℤ,
      projDyadic κ m k s ∘ solenoidAct ⟨a₀, b₀, 0⟩ =
        projDyadic κ (m + lam) (k - a₀) (s + b₀) := by
    intro k s
    funext x
    change (((perm2 ^ (κ k - m)) ((perm3 ^ s)
      ((perm3 ^ b₀) ((perm2 ^ ((0 : ℤ) - b₀ * (k - a₀))) (x (k - a₀)))))).1 0) =
      (((perm2 ^ (κ (k - a₀) - (m + lam))) ((perm3 ^ (s + b₀)) (x (k - a₀)))).1 0)
    rw [zero_sub, perm3_zpow_add, ← perm23_zpow_comm (- (b₀ * (k - a₀))) (s + b₀),
      perm2_zpow_add]
    have hstep := kappaShift_step ha₀ b₀ lam (k - a₀)
    have hk_eq : (k - a₀) + a₀ = k := sub_add_cancel k a₀
    rw [hk_eq] at hstep
    have hexp : (κ k - m) + -(b₀ * (k - a₀)) = κ (k - a₀) - (m + lam) := by
      dsimp only [κ]; linarith
    rw [hexp]
  simp_rw [hcomp]
  apply le_antisymm
  · exact iSup₂_le fun k s => le_iSup₂_of_le (k - a₀) (s + b₀) le_rfl
  · refine iSup₂_le fun k' s' => ?_
    have hk' : (k' + a₀) - a₀ = k' := add_sub_cancel_right k' a₀
    have hs' : (s' - b₀) + b₀ = s' := sub_add_cancel s' b₀
    exact le_iSup₂_of_le (k' + a₀) (s' - b₀) (by rw [hk', hs'])

theorem comap_VZ_triadicF (b c m : ℤ) :
    MeasurableSpace.comap (solenoidAct ⟨0, b, c⟩) (triadicF m) = triadicF (m - b) := by
  unfold triadicF
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  have hcomp : ∀ k s : ℤ,
      projTriadic m k s ∘ solenoidAct ⟨0, b, c⟩ =
        projTriadic (m - b) k (s + (c - b * k)) := by
    intro k s
    funext x
    change (((perm3 ^ (-m)) ((perm2 ^ s)
      ((perm3 ^ b) ((perm2 ^ (c - b * (k - 0))) (x (k - 0)))))).1 0) =
      (((perm3 ^ (-(m - b))) ((perm2 ^ (s + (c - b * k))) (x k))).1 0)
    rw [sub_zero, perm23_zpow_comm s b, perm2_zpow_add, perm3_zpow_add]
    have hexp : -m + b = -(m - b) := by omega
    rw [hexp]
  simp_rw [hcomp]
  apply le_antisymm
  · exact iSup₂_le fun k s => le_iSup₂_of_le k (s + (c - b * k)) le_rfl
  · refine iSup₂_le fun k s' => ?_
    have hs' : (s' - (c - b * k)) + (c - b * k) = s' := sub_add_cancel s' _
    exact le_iSup₂_of_le k (s' - (c - b * k)) (by rw [hs'])

theorem comap_filtration_of_closure {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {H : Subgroup G} {gens : Set G} (hH : H = Subgroup.closure gens)
    (φ : IntHom H) (F : ℤ → MeasurableSpace X)
    (hgens : ∀ (g : G) (hg : g ∈ H), g ∈ gens →
      ∀ m : ℤ, MeasurableSpace.comap (S.act g) (F m) = F (m + evalInt φ ⟨g, hg⟩)) :
    ∀ (g : H) (m : ℤ), MeasurableSpace.comap (S.act g.1) (F m) = F (m + evalInt φ g) := by
  let Hgood : Subgroup H :=
    { carrier := {g : H | ∀ m : ℤ, MeasurableSpace.comap (S.act g.1) (F m) = F (m + evalInt φ g)}
      one_mem' := fun m => by
        have h1 : S.act 1 = id := funext S.act_one
        have hφ : evalInt φ 1 = 0 := by unfold evalInt; rw [map_one, toAdd_one]
        rw [Subgroup.coe_one, h1, MeasurableSpace.comap_id, hφ, add_zero]
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ m => by
        have hmul : S.act (g₁.1 * g₂.1) = S.act g₁.1 ∘ S.act g₂.1 :=
          funext (S.act_mul g₁.1 g₂.1)
        have hφ : evalInt φ (g₁ * g₂) = evalInt φ g₁ + evalInt φ g₂ := by
          unfold evalInt; rw [map_mul, toAdd_mul]
        rw [Subgroup.coe_mul, hmul, ← MeasurableSpace.comap_comp, hg₁ m,
          hg₂ (m + evalInt φ g₁), hφ, add_assoc]
      inv_mem' := fun {g} hg m => by
        have hinv : S.act g.1 ∘ S.act (g.1⁻¹) = id := by
          funext x; simp [← S.act_mul, S.act_one]
        have hφ : evalInt φ g⁻¹ = -evalInt φ g := by
          unfold evalInt; rw [map_inv, toAdd_inv]
        have h1 := hg (m - evalInt φ g)
        rw [sub_add_cancel] at h1
        have h2 := congrArg (MeasurableSpace.comap (S.act g.1⁻¹)) h1
        rw [MeasurableSpace.comap_comp, hinv, MeasurableSpace.comap_id] at h2
        rw [Subgroup.coe_inv, hφ, ← sub_eq_add_neg, ← h2] }
  have hle : H ≤ Hgood.map H.subtype := by
    conv_lhs => rw [hH]
    rw [Subgroup.closure_le]
    intro x hx
    have hxH : x ∈ H := hH ▸ Subgroup.subset_closure hx
    exact ⟨⟨x, hxH⟩, hgens x hxH hx, rfl⟩
  intro g m
  obtain ⟨g', hg', hval⟩ := hle g.2
  have heq : g' = g := Subtype.ext hval
  rw [← heq]
  exact hg' m

/-! ### Torsion shifts and triviality of `ℱ_{-∞}` -/

theorem perm3_neg_npow_apply :
    ∀ (r : ℕ) (t : Solenoid6) (i : ℕ),
      ((perm3 ^ (-(r : ℤ))) t).1 i = (2 ^ r : ℕ) • t.1 (i + r)
  | 0, t, i => by simp
  | r + 1, t, i => by
      have h1 : (-(↑(r + 1) : ℤ)) = -(r : ℤ) + (-1 : ℤ) := by omega
      rw [h1, zpow_add, Equiv.Perm.mul_apply, perm3_neg_npow_apply r _ i, zpow_neg_one]
      change (2 ^ r : ℕ) • ((2 : ℕ) • t.1 ((i + r) + 1)) = (2 ^ (r + 1) : ℕ) • t.1 (i + (r + 1))
      rw [← mul_smul, ← pow_succ, Nat.add_assoc]

theorem perm2_neg_npow_apply :
    ∀ (r : ℕ) (t : Solenoid6) (i : ℕ),
      ((perm2 ^ (-(r : ℤ))) t).1 i = (3 ^ r : ℕ) • t.1 (i + r)
  | 0, t, i => by simp
  | r + 1, t, i => by
      have h1 : (-(↑(r + 1) : ℤ)) = -(r : ℤ) + (-1 : ℤ) := by omega
      rw [h1, zpow_add, Equiv.Perm.mul_apply, perm2_neg_npow_apply r _ i, zpow_neg_one]
      change (3 ^ r : ℕ) • ((3 : ℕ) • t.1 ((i + r) + 1)) = (3 ^ (r + 1) : ℕ) • t.1 (i + (r + 1))
      rw [← mul_smul, ← pow_succ, Nat.add_assoc]

theorem prime_pow_dvd_of_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) {d : ℤ}
    (hnd : ¬ ((p : ℤ) ∣ d)) :
    ∀ (m : ℕ) {n : ℤ}, ((p : ℤ) ^ m) ∣ n * d → ((p : ℤ) ^ m) ∣ n
  | 0, n, _ => by simp
  | m + 1, n, hdvd => by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp1 : (p : ℤ) ∣ n * d :=
        dvd_trans ⟨(p : ℤ) ^ m, by rw [pow_succ, mul_comm]⟩ hdvd
      have hpn : (p : ℤ) ∣ n := (hp_int.dvd_or_dvd hp1).resolve_right hnd
      rcases hpn with ⟨n', rfl⟩
      have hdvd' : (p : ℤ) * ((p : ℤ) ^ m) ∣ (p : ℤ) * (n' * d) := by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hdvd
      have hm' : ((p : ℤ) ^ m) ∣ n' * d :=
        (mul_dvd_mul_iff_left hp_int.ne_zero).mp hdvd'
      have ih := prime_pow_dvd_of_mul_not_dvd hp hnd m hm'
      rw [pow_succ, mul_comm _ (p : ℤ)]
      exact mul_dvd_mul_left (p : ℤ) ih

/-- Sequence of odd integers `d_j` satisfying `3 * d_{j+1} ≡ d_j (mod 2^{L+j})`. -/
def oddLiftSeq (L : ℕ) : ℕ → ℤ
  | 0 => 1
  | j + 1 => oddLiftSeq L j * Int.gcdA 3 ((2 ^ (L + j) : ℕ) : ℤ)

theorem oddLiftSeq_step (L j : ℕ) :
    3 * oddLiftSeq L (j + 1) - oddLiftSeq L j =
      -(oddLiftSeq L j * Int.gcdB 3 ((2 ^ (L + j) : ℕ) : ℤ)) * ((2 ^ (L + j) : ℕ) : ℤ) := by
  have hcop : Nat.Coprime 3 (2 ^ (L + j)) := Nat.Coprime.pow_right (L + j) (by decide)
  have hgcd : (Int.gcd (3 : ℤ) ((2 ^ (L + j) : ℕ) : ℤ) : ℤ) = 1 := by
    change (Nat.gcd 3 (2 ^ (L + j)) : ℤ) = 1
    exact_mod_cast hcop.gcd_eq_one
  have hbez := Int.gcd_eq_gcd_ab (3 : ℤ) ((2 ^ (L + j) : ℕ) : ℤ)
  rw [hgcd] at hbez
  dsimp [oddLiftSeq]
  calc 3 * (oddLiftSeq L j * Int.gcdA 3 ((2 ^ (L + j) : ℕ) : ℤ)) - oddLiftSeq L j
      = oddLiftSeq L j * (3 * Int.gcdA 3 ((2 ^ (L + j) : ℕ) : ℤ) - 1) := by ring
    _ = oddLiftSeq L j * (-(((2 ^ (L + j) : ℕ) : ℤ) * Int.gcdB 3 ((2 ^ (L + j) : ℕ) : ℤ))) := by
        congr 1; linarith
    _ = -(oddLiftSeq L j * Int.gcdB 3 ((2 ^ (L + j) : ℕ) : ℤ)) * ((2 ^ (L + j) : ℕ) : ℤ) := by
        ring

theorem not_two_dvd_oddLiftSeq {L : ℕ} (hL : 1 ≤ L) :
    ∀ j : ℕ, ¬ ((2 : ℤ) ∣ oddLiftSeq L j)
  | 0 => by change ¬ ((2 : ℤ) ∣ 1); decide
  | j + 1 => fun hdvd => by
      have hstep := oddLiftSeq_step L j
      have h2pow : (2 : ℤ) ∣ ((2 ^ (L + j) : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self (2 : ℤ) (by omega)
      have hdiff : (2 : ℤ) ∣ 3 * oddLiftSeq L (j + 1) - oddLiftSeq L j := by
        rw [hstep]
        exact dvd_mul_of_dvd_right h2pow _
      have h3d : (2 : ℤ) ∣ 3 * oddLiftSeq L (j + 1) := dvd_mul_of_dvd_right hdvd 3
      have hprev : (2 : ℤ) ∣ oddLiftSeq L j := by
        have := dvd_sub h3d hdiff
        simpa using this
      exact not_two_dvd_oddLiftSeq hL j hprev

/-- Nonzero `2`-power torsion element in `Solenoid6` lying in `Ker₂(L)`. -/
def dyadicTorsionElem (L : ℕ) : Solenoid6 :=
  ⟨fun j => (((oddLiftSeq L j : ℝ) / (2 : ℝ) ^ (L + j) : ℝ) : AddCircle (1 : ℝ)), fun j => by
    have hsub : (((6 : ℝ) * ((oddLiftSeq L (j + 1) : ℝ) / (2 : ℝ) ^ (L + (j + 1))) -
        ((oddLiftSeq L j : ℝ) / (2 : ℝ) ^ (L + j)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      refine ⟨-(oddLiftSeq L j * Int.gcdB 3 ((2 ^ (L + j) : ℕ) : ℤ)), ?_⟩
      rw [zsmul_eq_mul, mul_one]
      have h2ne : ((2 : ℝ) ^ (L + j)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hstep_r : (3 : ℝ) * (oddLiftSeq L (j + 1) : ℝ) - (oddLiftSeq L j : ℝ) =
          ((- (oddLiftSeq L j * Int.gcdB 3 ((2 ^ (L + j) : ℕ) : ℤ)) : ℤ) : ℝ) *
            ((2 : ℝ) ^ (L + j)) := by
        have hs := congrArg (Int.cast : ℤ → ℝ) (oddLiftSeq_step L j)
        push_cast at hs ⊢
        exact hs
      have hpow1 : (2 : ℝ) ^ (L + (j + 1)) = (2 : ℝ) ^ (L + j) * 2 := by
        rw [← Nat.add_assoc, pow_succ]
      rw [hpow1]
      apply mul_right_cancel₀ h2ne
      calc (-(oddLiftSeq L j * Int.gcdB 3 ((2 ^ (L + j) : ℕ) : ℤ)) : ℤ) * (2 : ℝ) ^ (L + j)
          = (3 : ℝ) * (oddLiftSeq L (j + 1) : ℝ) - (oddLiftSeq L j : ℝ) := hstep_r.symm
        _ = (6 * ((oddLiftSeq L (j + 1) : ℝ) / ((2 : ℝ) ^ (L + j) * 2)) -
              (oddLiftSeq L j : ℝ) / (2 : ℝ) ^ (L + j)) * (2 : ℝ) ^ (L + j) := by
            field_simp; ring
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    exact sub_eq_zero.mp (by rwa [← AddCircle.coe_sub])⟩

theorem dyadicTorsionElem_ker (L : ℕ) (s : ℤ) :
    (((perm2 ^ (L : ℤ)) ((perm3 ^ s) (dyadicTorsionElem L))).1 0) = 0 := by
  cases s with
  | ofNat r =>
      change (((perm2 ^ L) ((perm3 ^ r) (dyadicTorsionElem L))).1 0) = 0
      rw [show (perm2 ^ L) ((perm3 ^ r) (dyadicTorsionElem L)) =
          (perm3 ^ r) ((perm2 ^ L) (dyadicTorsionElem L)) from
        perm23_zpow_comm (L : ℤ) (r : ℤ) _]
      rw [perm32_npow_apply r L (dyadicTorsionElem L) 0, mul_smul]
      have h0 : (2 ^ L : ℕ) • (dyadicTorsionElem L).1 0 = 0 := by
        dsimp [dyadicTorsionElem]
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
        have h2 : ((2 : ℝ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
        push_cast
        rw [mul_div_cancel₀ _ h2, AddCircle.coe_eq_zero_iff]
        exact ⟨oddLiftSeq L 0, by simp⟩
      rw [h0, smul_zero]
  | negSucc r =>
      have hs : Int.negSucc r = -((r + 1 : ℕ) : ℤ) := rfl
      rw [hs]
      change (((perm2 ^ L) ((perm3 ^ (-((r + 1 : ℕ) : ℤ))) (dyadicTorsionElem L))).1 0) = 0
      rw [perm2_npow_apply L _ 0, perm3_neg_npow_apply (r + 1) (dyadicTorsionElem L) 0,
        Nat.zero_add, ← mul_smul, ← pow_add]
      dsimp [dyadicTorsionElem]
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      have h2 : ((2 : ℝ) ^ (L + (r + 1))) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      rw [mul_div_cancel₀ _ h2, AddCircle.coe_eq_zero_iff]
      exact ⟨oddLiftSeq L (r + 1), by simp⟩

theorem fourier_dyadicTorsionElem_ne_one {j₀ : ℕ} {n₀ : ℤ} (hn₀ : n₀ ≠ 0) :
    ∃ L : ℕ, 1 ≤ L ∧ AddCircle.fourier n₀ ((dyadicTorsionElem L).1 j₀) ≠ 1 := by
  let L : ℕ := n₀.natAbs + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 n₀.natAbs
  refine ⟨L, hL, ?_⟩
  intro h1
  rw [AddCircle.fourier_apply] at h1
  have hcircle : AddCircle.toCircle (n₀ • (dyadicTorsionElem L).1 j₀) =
      AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
    rw [AddCircle.toCircle_zero]
    exact Subtype.ext h1
  have hzero : n₀ • (dyadicTorsionElem L).1 j₀ = 0 :=
    AddCircle.injective_toCircle one_ne_zero hcircle
  dsimp [dyadicTorsionElem] at hzero
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hzero
  rcases hzero with ⟨m, hm⟩
  rw [zsmul_eq_mul, mul_one] at hm
  have h2ne : ((2 : ℝ) ^ (L + j₀)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hint_r : ((n₀ * oddLiftSeq L j₀ : ℤ) : ℝ) = ((m * (2 : ℤ) ^ (L + j₀) : ℤ) : ℝ) := by
    push_cast
    calc (n₀ : ℝ) * (oddLiftSeq L j₀ : ℝ)
        = ((n₀ : ℝ) * ((oddLiftSeq L j₀ : ℝ) / (2 : ℝ) ^ (L + j₀))) * (2 : ℝ) ^ (L + j₀) := by
          field_simp
      _ = (m : ℝ) * (2 : ℝ) ^ (L + j₀) := by rw [← hm]
  have hint : n₀ * oddLiftSeq L j₀ = m * (2 : ℤ) ^ (L + j₀) := by exact_mod_cast hint_r
  have hdvd_prod : ((2 : ℤ) ^ (L + j₀)) ∣ n₀ * oddLiftSeq L j₀ := ⟨m, by rw [hint, mul_comm]⟩
  have hdvd_n0 : ((2 : ℤ) ^ (L + j₀)) ∣ n₀ :=
    prime_pow_dvd_of_mul_not_dvd Nat.prime_two (not_two_dvd_oddLiftSeq hL j₀) (L + j₀) hdvd_prod
  have hnat_dvd : 2 ^ (L + j₀) ∣ n₀.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd_n0
    simpa using this
  have hle : 2 ^ (L + j₀) ≤ n₀.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn₀) hnat_dvd
  have hgt : n₀.natAbs < 2 ^ (L + j₀) := by
    calc n₀.natAbs < L + j₀ := by dsimp [L]; omega
      _ < 2 ^ (L + j₀) := Nat.lt_two_pow_self
  omega

/-- Sequence of integers `d_j` coprime to `3` satisfying `2 * d_{j+1} ≡ d_j (mod 3^{L+j})`. -/
def not3LiftSeq (L : ℕ) : ℕ → ℤ
  | 0 => 1
  | j + 1 => not3LiftSeq L j * Int.gcdA 2 ((3 ^ (L + j) : ℕ) : ℤ)

theorem not3LiftSeq_step (L j : ℕ) :
    2 * not3LiftSeq L (j + 1) - not3LiftSeq L j =
      -(not3LiftSeq L j * Int.gcdB 2 ((3 ^ (L + j) : ℕ) : ℤ)) * ((3 ^ (L + j) : ℕ) : ℤ) := by
  have hcop : Nat.Coprime 2 (3 ^ (L + j)) := Nat.Coprime.pow_right (L + j) (by decide)
  have hgcd : (Int.gcd (2 : ℤ) ((3 ^ (L + j) : ℕ) : ℤ) : ℤ) = 1 := by
    change (Nat.gcd 2 (3 ^ (L + j)) : ℤ) = 1
    exact_mod_cast hcop.gcd_eq_one
  have hbez := Int.gcd_eq_gcd_ab (2 : ℤ) ((3 ^ (L + j) : ℕ) : ℤ)
  rw [hgcd] at hbez
  dsimp [not3LiftSeq]
  calc 2 * (not3LiftSeq L j * Int.gcdA 2 ((3 ^ (L + j) : ℕ) : ℤ)) - not3LiftSeq L j
      = not3LiftSeq L j * (2 * Int.gcdA 2 ((3 ^ (L + j) : ℕ) : ℤ) - 1) := by ring
    _ = not3LiftSeq L j * (-(((3 ^ (L + j) : ℕ) : ℤ) * Int.gcdB 2 ((3 ^ (L + j) : ℕ) : ℤ))) := by
        congr 1; linarith
    _ = -(not3LiftSeq L j * Int.gcdB 2 ((3 ^ (L + j) : ℕ) : ℤ)) * ((3 ^ (L + j) : ℕ) : ℤ) := by
        ring

theorem not_three_dvd_not3LiftSeq {L : ℕ} (hL : 1 ≤ L) :
    ∀ j : ℕ, ¬ ((3 : ℤ) ∣ not3LiftSeq L j)
  | 0 => by change ¬ ((3 : ℤ) ∣ 1); decide
  | j + 1 => fun hdvd => by
      have hstep := not3LiftSeq_step L j
      have h3pow : (3 : ℤ) ∣ ((3 ^ (L + j) : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self (3 : ℤ) (by omega)
      have hdiff : (3 : ℤ) ∣ 2 * not3LiftSeq L (j + 1) - not3LiftSeq L j := by
        rw [hstep]
        exact dvd_mul_of_dvd_right h3pow _
      have h2d : (3 : ℤ) ∣ 2 * not3LiftSeq L (j + 1) := dvd_mul_of_dvd_right hdvd 2
      have hprev : (3 : ℤ) ∣ not3LiftSeq L j := by
        have := dvd_sub h2d hdiff
        simpa using this
      exact not_three_dvd_not3LiftSeq hL j hprev

/-- Nonzero `3`-power torsion element in `Solenoid6` lying in `Ker₃(L)`. -/
def triadicTorsionElem (L : ℕ) : Solenoid6 :=
  ⟨fun j => (((not3LiftSeq L j : ℝ) / (3 : ℝ) ^ (L + j) : ℝ) : AddCircle (1 : ℝ)), fun j => by
    have hsub : (((6 : ℝ) * ((not3LiftSeq L (j + 1) : ℝ) / (3 : ℝ) ^ (L + (j + 1))) -
        ((not3LiftSeq L j : ℝ) / (3 : ℝ) ^ (L + j)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      refine ⟨-(not3LiftSeq L j * Int.gcdB 2 ((3 ^ (L + j) : ℕ) : ℤ)), ?_⟩
      rw [zsmul_eq_mul, mul_one]
      have h3ne : ((3 : ℝ) ^ (L + j)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hstep_r : (2 : ℝ) * (not3LiftSeq L (j + 1) : ℝ) - (not3LiftSeq L j : ℝ) =
          ((- (not3LiftSeq L j * Int.gcdB 2 ((3 ^ (L + j) : ℕ) : ℤ)) : ℤ) : ℝ) *
            ((3 : ℝ) ^ (L + j)) := by
        have hs := congrArg (Int.cast : ℤ → ℝ) (not3LiftSeq_step L j)
        push_cast at hs ⊢
        exact hs
      have hpow1 : (3 : ℝ) ^ (L + (j + 1)) = (3 : ℝ) ^ (L + j) * 3 := by
        rw [← Nat.add_assoc, pow_succ]
      rw [hpow1]
      apply mul_right_cancel₀ h3ne
      calc (-(not3LiftSeq L j * Int.gcdB 2 ((3 ^ (L + j) : ℕ) : ℤ)) : ℤ) * (3 : ℝ) ^ (L + j)
          = (2 : ℝ) * (not3LiftSeq L (j + 1) : ℝ) - (not3LiftSeq L j : ℝ) := hstep_r.symm
        _ = (6 * ((not3LiftSeq L (j + 1) : ℝ) / ((3 : ℝ) ^ (L + j) * 3)) -
              (not3LiftSeq L j : ℝ) / (3 : ℝ) ^ (L + j)) * (3 : ℝ) ^ (L + j) := by
            field_simp; ring
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    exact sub_eq_zero.mp (by rwa [← AddCircle.coe_sub])⟩

theorem triadicTorsionElem_ker (L : ℕ) (s : ℤ) :
    (((perm3 ^ (L : ℤ)) ((perm2 ^ s) (triadicTorsionElem L))).1 0) = 0 := by
  cases s with
  | ofNat r =>
      change (((perm3 ^ L) ((perm2 ^ r) (triadicTorsionElem L))).1 0) = 0
      rw [perm32_npow_apply L r (triadicTorsionElem L) 0, mul_comm, mul_smul]
      have h0 : (3 ^ L : ℕ) • (triadicTorsionElem L).1 0 = 0 := by
        dsimp [triadicTorsionElem]
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
        have h3 : ((3 : ℝ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
        push_cast
        rw [mul_div_cancel₀ _ h3, AddCircle.coe_eq_zero_iff]
        exact ⟨not3LiftSeq L 0, by simp⟩
      rw [h0, smul_zero]
  | negSucc r =>
      have hs : Int.negSucc r = -((r + 1 : ℕ) : ℤ) := rfl
      rw [hs]
      change (((perm3 ^ L) ((perm2 ^ (-((r + 1 : ℕ) : ℤ))) (triadicTorsionElem L))).1 0) = 0
      rw [perm3_npow_apply L _ 0, perm2_neg_npow_apply (r + 1) (triadicTorsionElem L) 0,
        Nat.zero_add, ← mul_smul, ← pow_add]
      dsimp [triadicTorsionElem]
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      have h3 : ((3 : ℝ) ^ (L + (r + 1))) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      rw [mul_div_cancel₀ _ h3, AddCircle.coe_eq_zero_iff]
      exact ⟨not3LiftSeq L (r + 1), by simp⟩

theorem nat_lt_three_pow_self : ∀ n : ℕ, n < 3 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_lt_three_pow_self n
      rw [pow_succ]
      omega

theorem fourier_triadicTorsionElem_ne_one {j₀ : ℕ} {n₀ : ℤ} (hn₀ : n₀ ≠ 0) :
    ∃ L : ℕ, 1 ≤ L ∧ AddCircle.fourier n₀ ((triadicTorsionElem L).1 j₀) ≠ 1 := by
  let L : ℕ := n₀.natAbs + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 n₀.natAbs
  refine ⟨L, hL, ?_⟩
  intro h1
  rw [AddCircle.fourier_apply] at h1
  have hcircle : AddCircle.toCircle (n₀ • (triadicTorsionElem L).1 j₀) =
      AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
    rw [AddCircle.toCircle_zero]
    exact Subtype.ext h1
  have hzero : n₀ • (triadicTorsionElem L).1 j₀ = 0 :=
    AddCircle.injective_toCircle one_ne_zero hcircle
  dsimp [triadicTorsionElem] at hzero
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hzero
  rcases hzero with ⟨m, hm⟩
  rw [zsmul_eq_mul, mul_one] at hm
  have h3ne : ((3 : ℝ) ^ (L + j₀)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hint_r : ((n₀ * not3LiftSeq L j₀ : ℤ) : ℝ) = ((m * (3 : ℤ) ^ (L + j₀) : ℤ) : ℝ) := by
    push_cast
    calc (n₀ : ℝ) * (not3LiftSeq L j₀ : ℝ)
        = ((n₀ : ℝ) * ((not3LiftSeq L j₀ : ℝ) / (3 : ℝ) ^ (L + j₀))) * (3 : ℝ) ^ (L + j₀) := by
          field_simp
      _ = (m : ℝ) * (3 : ℝ) ^ (L + j₀) := by rw [← hm]
  have hint : n₀ * not3LiftSeq L j₀ = m * (3 : ℤ) ^ (L + j₀) := by exact_mod_cast hint_r
  have hdvd_prod : ((3 : ℤ) ^ (L + j₀)) ∣ n₀ * not3LiftSeq L j₀ := ⟨m, by rw [hint, mul_comm]⟩
  have hdvd_n0 : ((3 : ℤ) ^ (L + j₀)) ∣ n₀ :=
    prime_pow_dvd_of_mul_not_dvd Nat.prime_three (not_three_dvd_not3LiftSeq hL j₀) (L + j₀)
      hdvd_prod
  have hnat_dvd : 3 ^ (L + j₀) ∣ n₀.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd_n0
    simpa using this
  have hle : 3 ^ (L + j₀) ≤ n₀.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn₀) hnat_dvd
  have hgt : n₀.natAbs < 3 ^ (L + j₀) := by
    calc n₀.natAbs < L + j₀ := by dsimp [L]; omega
      _ < 3 ^ (L + j₀) := nat_lt_three_pow_self (L + j₀)
  omega

/-- The σ-algebra of sets strictly invariant under a map `τ : X → X`. -/
def invMeasurableSpace {X : Type*} (τ : X → X) : MeasurableSpace X where
  MeasurableSet' E := τ ⁻¹' E = E
  measurableSet_empty := rfl
  measurableSet_compl E hE := by change (τ ⁻¹' E)ᶜ = Eᶜ; rw [hE]
  measurableSet_iUnion f hf := by
    rw [Set.preimage_iUnion]
    exact iUnion_congr hf

theorem preimage_eq_of_comap_inv {X : Type*} {m : MeasurableSpace X} {τ : X → X}
    (h : m ≤ invMeasurableSpace τ) {E : Set X} (hE : m.MeasurableSet' E) :
    τ ⁻¹' E = E :=
  h E hE

theorem dyadicF_inv_single (κ : ℤ → ℤ) (k₀ : ℤ) (L : ℕ) :
    dyadicF κ (κ k₀ - (L : ℤ)) ≤
      invMeasurableSpace (fun x : ℤ → Solenoid6 => x + Pi.single k₀ (dyadicTorsionElem L)) := by
  refine iSup₂_le fun k s => ?_
  rintro _ ⟨U, _, rfl⟩
  change (fun x : ℤ → Solenoid6 => projDyadic κ (κ k₀ - (L : ℤ)) k s
    (x + Pi.single k₀ (dyadicTorsionElem L))) ⁻¹' U =
    (projDyadic κ (κ k₀ - (L : ℤ)) k s) ⁻¹' U
  congr 1
  funext x
  unfold projDyadic
  change (((perm2 ^ (κ k - (κ k₀ - (L : ℤ)))) ((perm3 ^ s)
    (x k + (Pi.single k₀ (dyadicTorsionElem L) : ℤ → Solenoid6) k))).1 0) = _
  by_cases hkk₀ : k = k₀
  · subst hkk₀
    rw [Pi.single_eq_same, addEquiv_zpow_map_add solenoidAlpha3,
      addEquiv_zpow_map_add solenoidAlpha2]
    have hexp : κ k - (κ k - (L : ℤ)) = (L : ℤ) := by omega
    rw [hexp]
    change (((perm2 ^ (L : ℤ)) ((perm3 ^ s) (x k))).1 0) +
        (((perm2 ^ (L : ℤ)) ((perm3 ^ s) (dyadicTorsionElem L))).1 0) = _
    rw [dyadicTorsionElem_ker L s, add_zero]
  · rw [Pi.single_eq_of_ne hkk₀, add_zero]

theorem triadicF_inv_single (k₀ : ℤ) (L : ℕ) :
    triadicF (-(L : ℤ)) ≤
      invMeasurableSpace (fun x : ℤ → Solenoid6 => x + Pi.single k₀ (triadicTorsionElem L)) := by
  refine iSup₂_le fun k s => ?_
  rintro _ ⟨U, _, rfl⟩
  change (fun x : ℤ → Solenoid6 => projTriadic (-(L : ℤ)) k s
    (x + Pi.single k₀ (triadicTorsionElem L))) ⁻¹' U =
    (projTriadic (-(L : ℤ)) k s) ⁻¹' U
  congr 1
  funext x
  unfold projTriadic
  rw [neg_neg]
  change (((perm3 ^ (L : ℤ)) ((perm2 ^ s)
    (x k + (Pi.single k₀ (triadicTorsionElem L) : ℤ → Solenoid6) k))).1 0) = _
  by_cases hkk₀ : k = k₀
  · subst hkk₀
    rw [Pi.single_eq_same, addEquiv_zpow_map_add solenoidAlpha2,
      addEquiv_zpow_map_add solenoidAlpha3]
    change (((perm3 ^ (L : ℤ)) ((perm2 ^ s) (x k))).1 0) +
        (((perm3 ^ (L : ℤ)) ((perm2 ^ s) (triadicTorsionElem L))).1 0) = _
    rw [triadicTorsionElem_ker L s, add_zero]
  · rw [Pi.single_eq_of_ne hkk₀, add_zero]

/-! ### Character star-subalgebra and Stone–Weierstrass trivial-tail engine -/

theorem fourier_add_arg (n : ℤ) (θ₁ θ₂ : AddCircle (1 : ℝ)) :
    AddCircle.fourier n (θ₁ + θ₂) = AddCircle.fourier n θ₁ * AddCircle.fourier n θ₂ := by
  simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_nsmul_arg (n : ℤ) (d : ℕ) (θ : AddCircle (1 : ℝ)) :
    AddCircle.fourier n (d • θ) = AddCircle.fourier (n * (d : ℤ)) θ := by
  simp only [AddCircle.fourier_apply]
  congr 2
  rw [← natCast_zsmul, ← mul_zsmul]

theorem continuous_finset_prod_of {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
      simp_rw [Finset.prod_insert hat]
      exact (hf a (Finset.mem_insert_self a t)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite product of torus characters on `ℤ → Solenoid6`, with one level `j k` per coordinate `k`. -/
def solChar (I : Finset ℤ) (j : ℤ → ℕ) (n : ℤ → ℤ) : C(ℤ → Solenoid6, ℂ) where
  toFun x := ∏ k ∈ I, AddCircle.fourier (n k) ((x k).1 (j k))
  continuous_toFun := continuous_finset_prod_of I _ fun k _ =>
    (AddCircle.fourier (n k)).continuous.comp
      (((continuous_apply (j k)).comp continuous_subtypeVal).comp (continuous_apply k))

def solCharSet : Set C(ℤ → Solenoid6, ℂ) :=
  {f | ∃ (I : Finset ℤ) (j : ℤ → ℕ) (n : ℤ → ℤ), f = solChar I j n}

theorem one_mem_solCharSet : (1 : C(ℤ → Solenoid6, ℂ)) ∈ solCharSet :=
  ⟨∅, fun _ => 0, fun _ => 0, by ext x; simp [solChar]⟩

theorem star_mem_solCharSet {f : C(ℤ → Solenoid6, ℂ)} (hf : f ∈ solCharSet) :
    star f ∈ solCharSet := by
  rcases hf with ⟨I, j, n, rfl⟩
  refine ⟨I, j, fun k => -n k, ?_⟩
  ext x
  simp only [ContinuousMap.star_apply, solChar, ContinuousMap.coe_mk, RCLike.star_def,
    map_prod, AddCircle.fourier_neg]

theorem mul_mem_solCharSet {f g : C(ℤ → Solenoid6, ℂ)}
    (hf : f ∈ solCharSet) (hg : g ∈ solCharSet) : f * g ∈ solCharSet := by
  classical
  rcases hf with ⟨I₁, j₁, n₁, rfl⟩
  rcases hg with ⟨I₂, j₂, n₂, rfl⟩
  let I := I₁ ∪ I₂
  let J : ℤ → ℕ := fun k => max (j₁ k) (j₂ k)
  let N₁ : ℤ → ℤ := fun k => if k ∈ I₁ then n₁ k * ((6 ^ (J k - j₁ k) : ℕ) : ℤ) else 0
  let N₂ : ℤ → ℤ := fun k => if k ∈ I₂ then n₂ k * ((6 ^ (J k - j₂ k) : ℕ) : ℤ) else 0
  refine ⟨I, J, fun k => N₁ k + N₂ k, ?_⟩
  ext x
  change (solChar I₁ j₁ n₁ x) * (solChar I₂ j₂ n₂ x) = solChar I J (fun k => N₁ k + N₂ k) x
  dsimp only [solChar, ContinuousMap.coe_mk]
  have h1 : ∏ k ∈ I₁, AddCircle.fourier (n₁ k) ((x k).1 (j₁ k)) =
      ∏ k ∈ I, AddCircle.fourier (N₁ k) ((x k).1 (J k)) := by
    rw [← Finset.prod_subset Finset.subset_union_left]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hsol : (x k).1 (j₁ k) = (6 ^ (J k - j₁ k) : ℕ) • (x k).1 (J k) := by
        have h := solenoid_pow6_smul (x k) (j₁ k) (J k - j₁ k)
        rw [Nat.add_sub_of_le (le_max_left _ _)] at h
        exact h.symm
      dsimp only [N₁]
      simp only [hk, ↓reduceIte, hsol, fourier_nsmul_arg]
    · intro k _ hk_not
      dsimp only [N₁]
      simp only [hk_not, ↓reduceIte, AddCircle.fourier_zero]
  have h2 : ∏ k ∈ I₂, AddCircle.fourier (n₂ k) ((x k).1 (j₂ k)) =
      ∏ k ∈ I, AddCircle.fourier (N₂ k) ((x k).1 (J k)) := by
    rw [← Finset.prod_subset Finset.subset_union_right]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hsol : (x k).1 (j₂ k) = (6 ^ (J k - j₂ k) : ℕ) • (x k).1 (J k) := by
        have h := solenoid_pow6_smul (x k) (j₂ k) (J k - j₂ k)
        rw [Nat.add_sub_of_le (le_max_right _ _)] at h
        exact h.symm
      dsimp only [N₂]
      simp only [hk, ↓reduceIte, hsol, fourier_nsmul_arg]
    · intro k _ hk_not
      dsimp only [N₂]
      simp only [hk_not, ↓reduceIte, AddCircle.fourier_zero]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => (AddCircle.fourier_add).symm

/-- The `StarSubalgebra` of `C(ℤ → Solenoid6, ℂ)` spanned by `solCharSet`. -/
def solCharStarSubalgebra : StarSubalgebra ℂ C(ℤ → Solenoid6, ℂ) where
  carrier := (Submodule.span ℂ solCharSet : Set C(ℤ → Solenoid6, ℂ))
  mul_mem' {a b} ha hb := by
    refine Submodule.span_induction (p := fun a _ => a * b ∈ Submodule.span ℂ solCharSet)
      (fun f hf => ?_) (by simp)
      (fun u₁ u₂ _ _ ih₁ ih₂ => by rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
      (fun c u _ ih => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) ha
    refine Submodule.span_induction (p := fun b _ => f * b ∈ Submodule.span ℂ solCharSet)
      (fun g hg => Submodule.subset_span (mul_mem_solCharSet hf hg)) (by simp)
      (fun v₁ v₂ _ _ ih₁ ih₂ => by rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂)
      (fun c v _ ih => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih) hb
  one_mem' := Submodule.subset_span one_mem_solCharSet
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span one_mem_solCharSet)
  star_mem' {a} ha := by
    refine Submodule.span_induction (p := fun a _ => star a ∈ Submodule.span ℂ solCharSet)
      (fun f hf => Submodule.subset_span (star_mem_solCharSet hf))
      (by rw [star_zero]; exact Submodule.zero_mem _)
      (fun u₁ u₂ _ _ ih₁ ih₂ => by rw [star_add]; exact Submodule.add_mem _ ih₁ ih₂)
      (fun c u _ ih => by rw [star_smul]; exact Submodule.smul_mem _ (star c) ih) ha

theorem solCharStarSubalgebra_separatesPoints :
    solCharStarSubalgebra.SeparatesPoints := by
  intro x y hxy
  have hex_k : ∃ k : ℤ, x k ≠ y k := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  rcases hex_k with ⟨k, hxk⟩
  have hex_j : ∃ j₀ : ℕ, (x k).1 j₀ ≠ (y k).1 j₀ := by
    by_contra hall
    push Not at hall
    exact hxk (Subtype.ext (funext hall))
  rcases hex_j with ⟨j₀, hxj⟩
  let P : C(ℤ → Solenoid6, ℂ) := solChar {k} (fun _ => j₀) (fun _ => 1)
  have hP_mem : P ∈ solCharStarSubalgebra :=
    Submodule.subset_span ⟨{k}, fun _ => j₀, fun _ => 1, rfl⟩
  refine ⟨P, ⟨P, hP_mem, rfl⟩, ?_⟩
  intro heq
  change solChar {k} (fun _ => j₀) (fun _ => 1) x =
    solChar {k} (fun _ => j₀) (fun _ => 1) y at heq
  simp only [solChar, ContinuousMap.coe_mk, Finset.prod_singleton, AddCircle.fourier_one] at heq
  exact hxj (AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq))

theorem measurePreserving_add_right_infinitePi (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] (y : ℤ → Solenoid6) :
    MeasurePreserving (fun x : ℤ → Solenoid6 => x + y)
      (Measure.infinitePi (fun _ : ℤ => ν)) (Measure.infinitePi (fun _ : ℤ => ν)) := by
  have hm : ∀ k : ℤ, Measurable (fun t : Solenoid6 => t + y k) :=
    fun k => (continuous_add_const (y k)).measurable
  refine ⟨measurable_pi_iff.mpr fun k => (hm k).comp (measurable_pi_apply k), ?_⟩
  change (Measure.infinitePi (fun _ : ℤ => ν)).map (fun x k => x k + y k) = _
  rw [Measure.infinitePi_map_pi _ hm]
  congr 1; funext k
  exact (measurePreserving_add_right ν (y k)).map_eq

theorem solChar_translate_single {I : Finset ℤ} {j : ℤ → ℕ} {n : ℤ → ℤ}
    {k₀ : ℤ} (hk₀ : k₀ ∈ I) (t : Solenoid6) (x : ℤ → Solenoid6) :
    solChar I j n (x + Pi.single k₀ t) =
      solChar I j n x * AddCircle.fourier (n k₀) (t.1 (j k₀)) := by
  classical
  let y : ℤ → Solenoid6 := Pi.single k₀ t
  change solChar I j n (x + y) = solChar I j n x * AddCircle.fourier (n k₀) (t.1 (j k₀))
  dsimp only [solChar, ContinuousMap.coe_mk]
  rw [← Finset.mul_prod_erase I _ hk₀,
    ← Finset.mul_prod_erase I (fun k => AddCircle.fourier (n k) ((x k).1 (j k))) hk₀]
  have herase : ∏ k ∈ I.erase k₀,
      AddCircle.fourier (n k) (((x + y) k).1 (j k)) =
      ∏ k ∈ I.erase k₀, AddCircle.fourier (n k) ((x k).1 (j k)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
    change AddCircle.fourier (n k) ((x k + y k).1 (j k)) = _
    dsimp only [y]
    rw [Pi.single_eq_of_ne hne, add_zero]
  rw [herase]
  change AddCircle.fourier (n k₀) ((x k₀).1 (j k₀) + (y k₀).1 (j k₀)) * _ = _
  dsimp only [y]
  rw [Pi.single_eq_same, fourier_add_arg]
  ring

theorem integral_indicator_solChar_eq_zero (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    {E : Set (ℤ → Solenoid6)} {I : Finset ℤ} {j : ℤ → ℕ} {n : ℤ → ℤ}
    {k₀ : ℤ} (hk₀ : k₀ ∈ I) {t : Solenoid6}
    (hE_inv : (fun x : ℤ → Solenoid6 => x + Pi.single k₀ t) ⁻¹' E = E)
    (hζ : AddCircle.fourier (n k₀) (t.1 (j k₀)) ≠ 1) :
    ∫ x, E.indicator (solChar I j n) x ∂(Measure.infinitePi (fun _ : ℤ => ν)) = 0 := by
  let μ := Measure.infinitePi (fun _ : ℤ => ν)
  let y : ℤ → Solenoid6 := Pi.single k₀ t
  let ζ : ℂ := AddCircle.fourier (n k₀) (t.1 (j k₀))
  have hmp := measurePreserving_add_right_infinitePi ν y
  have hcomp_eq : ∀ x : ℤ → Solenoid6,
      E.indicator (solChar I j n) (x + y) = E.indicator (solChar I j n) x * ζ := by
    intro x
    have hx_iff : x + y ∈ E ↔ x ∈ E := by
      change x ∈ (fun z => z + y) ⁻¹' E ↔ x ∈ E
      rw [hE_inv]
    by_cases hx : x ∈ E
    · have hxy : x + y ∈ E := hx_iff.mpr hx
      rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hx]
      exact solChar_translate_single hk₀ t x
    · have hxy : x + y ∉ E := fun h => hx (hx_iff.mp h)
      rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hx, zero_mul]
  have hint_shift : ∫ x, E.indicator (solChar I j n) (x + y) ∂μ =
      ∫ x, E.indicator (solChar I j n) x ∂μ :=
    hmp.integral_comp (Homeomorph.addRight y).measurableEmbedding (E.indicator (solChar I j n))
  have hint_mul : ∫ x, E.indicator (solChar I j n) (x + y) ∂μ =
      (∫ x, E.indicator (solChar I j n) x ∂μ) * ζ := by
    simp_rw [hcomp_eq, integral_mul_const]
  have heq : (∫ x, E.indicator (solChar I j n) x ∂μ) * (1 - ζ) = 0 := by
    rw [mul_sub, mul_one, ← hint_mul, hint_shift, sub_self]
  exact (mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hζ.symm)

theorem isTrivial_of_torsion_shifts (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (𝒢 : MeasurableSpace (ℤ → Solenoid6))
    (h𝒢_le : 𝒢 ≤ MeasurableSpace.pi)
    (hshift : ∀ (E : Set (ℤ → Solenoid6)), 𝒢.MeasurableSet' E →
      ∀ (k₀ : ℤ) (j₀ : ℕ) {n₀ : ℤ}, n₀ ≠ 0 →
        ∃ t : Solenoid6,
          (fun x : ℤ → Solenoid6 => x + Pi.single k₀ t) ⁻¹' E = E ∧
          AddCircle.fourier n₀ (t.1 j₀) ≠ 1) :
    IsTrivialSigmaAlgebraAE (Measure.infinitePi (fun _ : ℤ => ν)) 𝒢 := by
  let _ : MeasurableSpace (ℤ → Solenoid6) := MeasurableSpace.pi
  let μ : Measure (ℤ → Solenoid6) := Measure.infinitePi (fun _ : ℤ => ν)
  have _ : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ => ν)))
  intro E hE𝒢
  have hEm : MeasurableSet E := h𝒢_le E hE𝒢
  let μ₁ : Measure (ℤ → Solenoid6) := μ.restrict E
  have _ : IsFiniteMeasure μ₁ := inferInstanceAs (IsFiniteMeasure (μ.restrict E))
  let μ₂ : Measure (ℤ → Solenoid6) := (μ E) • μ
  have _ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    simp only [μ₂, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact lt_of_le_of_lt ((measure_mono (Set.subset_univ E)).trans_eq measure_univ)
      ENNReal.one_lt_top
  have hchar_eq : ∀ f ∈ solCharSet,
      ∫ x, f x ∂μ₁ = ((μ E).toReal : ℂ) * ∫ x, f x ∂μ := by
    rintro _ ⟨I, j, n, rfl⟩
    by_cases hall0 : ∀ k ∈ I, n k = 0
    · have hconst : ∀ x : ℤ → Solenoid6, solChar I j n x = 1 := fun x => by
        dsimp only [solChar, ContinuousMap.coe_mk]
        exact Finset.prod_eq_one fun k hk => by rw [hall0 k hk, AddCircle.fourier_zero]
      simp_rw [hconst]
      rw [integral_const, integral_const, measureReal_def, measureReal_def]
      dsimp only [μ₁]
      rw [Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one, one_smul,
        Complex.real_smul, mul_one]
    · push Not at hall0
      rcases hall0 with ⟨k₀, hk₀, hnk₀⟩
      obtain ⟨t, hE_inv, hζ⟩ := hshift E hE𝒢 k₀ (j k₀) hnk₀
      have h1 : ∫ x, solChar I j n x ∂μ₁ = 0 := by
        rw [← integral_indicator hEm]
        exact integral_indicator_solChar_eq_zero ν hk₀ hE_inv hζ
      have h2 : ∫ x, solChar I j n x ∂μ = 0 := by
        have huniv := integral_indicator_solChar_eq_zero ν (E := Set.univ) hk₀ rfl hζ
        simpa using huniv
      rw [h1, h2, mul_zero]
  have hspan_eq : ∀ P ∈ solCharStarSubalgebra,
      ∫ x, P x ∂μ₁ = ((μ E).toReal : ℂ) * ∫ x, P x ∂μ := by
    intro P hP
    refine Submodule.span_induction
      (p := fun P _ => ∫ x, P x ∂μ₁ = ((μ E).toReal : ℂ) * ∫ x, P x ∂μ)
      hchar_eq (by simp)
      (fun u v _ _ ihu ihv => by
        have hu₁ : Integrable (fun x => u x) μ₁ :=
          (BoundedContinuousFunction.mkOfCompact u).integrable μ₁
        have hv₁ : Integrable (fun x => v x) μ₁ :=
          (BoundedContinuousFunction.mkOfCompact v).integrable μ₁
        have hu : Integrable (fun x => u x) μ :=
          (BoundedContinuousFunction.mkOfCompact u).integrable μ
        have hv : Integrable (fun x => v x) μ :=
          (BoundedContinuousFunction.mkOfCompact v).integrable μ
        change ∫ x, (u x + v x) ∂μ₁ = ((μ E).toReal : ℂ) * ∫ x, (u x + v x) ∂μ
        rw [integral_add hu₁ hv₁, integral_add hu hv, ihu, ihv, mul_add])
      (fun c u _ ihu => by
        change ∫ x, (c * u x) ∂μ₁ = ((μ E).toReal : ℂ) * ∫ x, (c * u x) ∂μ
        rw [integral_const_mul, integral_const_mul, ihu]
        ring) hP
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    solCharStarSubalgebra solCharStarSubalgebra_separatesPoints
  have hmu_eq : μ₁ = μ₂ := by
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    have hμ₂_int : ∫ x, F x ∂μ₂ = (μ E).toReal * ∫ x, F x ∂μ := by
      dsimp [μ₂]
      rw [integral_smul_measure, smul_eq_mul]
    rw [hμ₂_int]
    apply eq_of_abs_sub_le_all
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let Fc : C(ℤ → Solenoid6, ℂ) := ⟨fun x => (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
    have hFc_cl : Fc ∈ closure (solCharStarSubalgebra : Set C(ℤ → Solenoid6, ℂ)) := by
      have htop : Fc ∈ (⊤ : StarSubalgebra ℂ C(ℤ → Solenoid6, ℂ)) := trivial
      rw [← hdense] at htop
      exact htop
    obtain ⟨P, hP_mem, hdist⟩ := Metric.mem_closure_iff.mp hFc_cl δ hδ
    have hpt : ∀ x : ℤ → Solenoid6, |F x - (P x).re| ≤ δ := fun x => by
      have h1 : |(Fc x - P x).re| ≤ ‖Fc x - P x‖ := Complex.abs_re_le_norm (Fc x - P x)
      have h2 : ‖Fc x - P x‖ ≤ ‖Fc - P‖ := ContinuousMap.norm_coe_le_norm (Fc - P) x
      have h3 : ‖Fc - P‖ < δ := by rwa [← dist_eq_norm]
      simpa [Fc] using (h1.trans h2).trans h3.le
    let Pre : C(ℤ → Solenoid6, ℝ) := ⟨fun x => (P x).re, Complex.continuous_re.comp P.continuous⟩
    have hint1 : Integrable (fun x => P x) μ₁ :=
      (BoundedContinuousFunction.mkOfCompact P).integrable μ₁
    have hint2 : Integrable (fun x => P x) μ :=
      (BoundedContinuousFunction.mkOfCompact P).integrable μ
    have hPre_eq : ∫ x, (P x).re ∂μ₁ = (μ E).toReal * ∫ x, (P x).re ∂μ := by
      have hPc := congrArg Complex.re (hspan_eq P hP_mem)
      have hre1 : (∫ x, P x ∂μ₁).re = ∫ x, (P x).re ∂μ₁ := by
        simpa using ((RCLike.reCLM (K := ℂ)).integral_comp_comm hint1).symm
      have hre2 : (∫ x, P x ∂μ).re = ∫ x, (P x).re ∂μ := by
        simpa using ((RCLike.reCLM (K := ℂ)).integral_comp_comm hint2).symm
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hre1, hre2] at hPc
      exact hPc
    have hF_int₁ : Integrable (fun x => F x) μ₁ := F.integrable μ₁
    have hP_int₁ : Integrable (fun x => (P x).re) μ₁ :=
      (BoundedContinuousFunction.mkOfCompact Pre).integrable μ₁
    have hF_int : Integrable (fun x => F x) μ := F.integrable μ
    have hP_int : Integrable (fun x => (P x).re) μ :=
      (BoundedContinuousFunction.mkOfCompact Pre).integrable μ
    have herr₁ : |∫ x, F x ∂μ₁ - ∫ x, (P x).re ∂μ₁| ≤ δ := by
      rw [← integral_sub hF_int₁ hP_int₁, ← Real.norm_eq_abs]
      calc ‖∫ x, (F x - (P x).re) ∂μ₁‖
          ≤ ∫ x, ‖F x - (P x).re‖ ∂μ₁ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, δ ∂μ₁ := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const δ)
              (ae_of_all _ fun x => by dsimp only; rw [Real.norm_eq_abs]; exact hpt x)
        _ = (μ E).toReal * δ := by
            simp [μ₁, integral_const, measureReal_def, mul_comm]
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
            ((ENNReal.toReal_le_toReal (measure_ne_top μ E) ENNReal.one_ne_top).mpr
              ((measure_mono (Set.subset_univ E)).trans_eq measure_univ) |>.trans_eq
                ENNReal.toReal_one) hδ.le
        _ = δ := one_mul δ
    have herr₂ : |∫ x, F x ∂μ - ∫ x, (P x).re ∂μ| ≤ δ := by
      rw [← integral_sub hF_int hP_int, ← Real.norm_eq_abs]
      calc ‖∫ x, (F x - (P x).re) ∂μ‖
          ≤ ∫ x, ‖F x - (P x).re‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, δ ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const δ)
              (ae_of_all _ fun x => by dsimp only; rw [Real.norm_eq_abs]; exact hpt x)
        _ = δ := by simp [integral_const, measureReal_def, measure_univ]
    have hc_le1 : (μ E).toReal ≤ 1 :=
      (ENNReal.toReal_le_toReal (measure_ne_top μ E) ENNReal.one_ne_top).mpr
        ((measure_mono (Set.subset_univ E)).trans_eq measure_univ) |>.trans_eq ENNReal.toReal_one
    have hsplit : ∫ x, F x ∂μ₁ - (μ E).toReal * ∫ x, F x ∂μ =
        (∫ x, F x ∂μ₁ - ∫ x, (P x).re ∂μ₁) -
          (μ E).toReal * (∫ x, F x ∂μ - ∫ x, (P x).re ∂μ) := by
      linarith [hPre_eq]
    rw [hsplit]
    calc |(∫ x, F x ∂μ₁ - ∫ x, (P x).re ∂μ₁) -
            (μ E).toReal * (∫ x, F x ∂μ - ∫ x, (P x).re ∂μ)|
        ≤ |∫ x, F x ∂μ₁ - ∫ x, (P x).re ∂μ₁| +
            |(μ E).toReal * (∫ x, F x ∂μ - ∫ x, (P x).re ∂μ)| := abs_sub _ _
      _ = |∫ x, F x ∂μ₁ - ∫ x, (P x).re ∂μ₁| +
            (μ E).toReal * |∫ x, F x ∂μ - ∫ x, (P x).re ∂μ| := by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ δ + 1 * δ := add_le_add herr₁
          (mul_le_mul hc_le1 herr₂ (abs_nonneg _) zero_le_one)
      _ = ε := by dsimp [δ]; ring
  have hEE : μ₁ E = μ₂ E := congrArg (fun ν' => ν' E) hmu_eq
  simp only [μ₁, μ₂, Measure.restrict_apply hEm, Set.inter_self, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hEE
  by_cases hE0 : μ E = 0
  · exact Or.inl hE0
  · right
    have hE1 : μ E = 1 := (ENNReal.mul_eq_left hE0 (measure_ne_top μ E)).mp hEE.symm
    have hcompl : μ Eᶜ = μ Set.univ - μ E := measure_compl hEm (measure_ne_top μ E)
    rw [hcompl, measure_univ, hE1, tsub_self]

theorem isTrivial_dyadicF_neg_infty (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] (κ : ℤ → ℤ) :
    IsTrivialSigmaAlgebraAE (Measure.infinitePi (fun _ : ℤ => ν)) (⨅ m : ℤ, dyadicF κ m) := by
  refine isTrivial_of_torsion_shifts ν (⨅ m : ℤ, dyadicF κ m)
    (iInf_le_of_le 0 (dyadicF_le_ambient κ 0)) fun E hE k₀ j₀ {n₀} hn₀ => ?_
  obtain ⟨L, _, hfourier⟩ := fourier_dyadicTorsionElem_ne_one (j₀ := j₀) hn₀
  have hEm : (dyadicF κ (κ k₀ - (L : ℤ))).MeasurableSet' E :=
    (iInf_le (dyadicF κ) (κ k₀ - (L : ℤ))) E hE
  exact ⟨dyadicTorsionElem L,
    preimage_eq_of_comap_inv (dyadicF_inv_single κ k₀ L) hEm, hfourier⟩

theorem isTrivial_triadicF_neg_infty (ν : Measure Solenoid6)
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    IsTrivialSigmaAlgebraAE (Measure.infinitePi (fun _ : ℤ => ν)) (⨅ m : ℤ, triadicF m) := by
  refine isTrivial_of_torsion_shifts ν (⨅ m : ℤ, triadicF m)
    (iInf_le_of_le 0 (triadicF_le_ambient 0)) fun E hE k₀ j₀ {n₀} hn₀ => ?_
  obtain ⟨L, _, hfourier⟩ := fourier_triadicTorsionElem_ne_one (j₀ := j₀) hn₀
  have hEm : (triadicF (-(L : ℤ))).MeasurableSet' E :=
    (iInf_le triadicF (-(L : ℤ))) E hE
  exact ⟨triadicTorsionElem L,
    preimage_eq_of_comap_inv (triadicF_inv_single k₀ L) hEm, hfourier⟩

/-- Bundled `C_{H_3(ℤ)}(T)`-covariant filtration for `T.a ≠ 0` and any `lam ∈ ℤ`
(with `F_infty = inferInstance` on the nose). -/
def centralizerCovariantFiltration
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    (T : Heisenberg3) (ha : T.a ≠ 0) (lam : ℤ) :
    CovariantFiltration S (Subgroup.centralizer ({T} : Set Heisenberg3))
      (centralizerIntHom T ha lam) :=
  let g₀ : ℤ := (Int.gcd T.a T.b : ℤ)
  let a₀ : ℤ := T.a / g₀
  let b₀ : ℤ := T.b / g₀
  let T₀ : Heisenberg3 := ⟨a₀, b₀, 0⟩
  let κ : ℤ → ℤ := kappaShift a₀ b₀ lam
  { F := dyadicF κ
    le_ambient := dyadicF_le_ambient κ
    mono := dyadicF_mono κ
    covariant := fun g m => by
      have ha₀ : a₀ ≠ 0 := centralizer_a0_ne_zero ha
      have hH : Subgroup.centralizer ({T} : Set Heisenberg3) =
          Subgroup.closure {T₀, Heisenberg3.Z} := centralizer_heis_eq_closure ha
      refine sigmaAlgebraEqAE_of_eq solenoidProductMeasure ?_
      refine comap_filtration_of_closure S hH (centralizerIntHom T ha lam) (dyadicF κ) ?_ g m
      intro x hx hmem m'
      have hact_eq : S.act x = solenoidAct x := funext (hS x)
      rw [hact_eq]
      rcases Set.mem_insert_iff.mp hmem with hxT0 | hmem'
      · subst x
        have hφT0 : evalInt (centralizerIntHom T ha lam) ⟨T₀, hx⟩ = lam := by
          rw [evalInt_centralizerIntHom]
          change (a₀ / a₀) * lam - (0 + a₀ * b₀ * binom2 (a₀ / a₀)) = lam
          rw [Int.ediv_self ha₀, one_mul, binom2_one, mul_zero, add_zero, sub_zero]
        rw [hφT0]
        exact comap_T0_dyadicF ha₀ b₀ lam m'
      · have hxZ : x = Heisenberg3.Z := Set.mem_singleton_iff.mp hmem'
        subst x
        have hφZ : evalInt (centralizerIntHom T ha lam) ⟨Heisenberg3.Z, hx⟩ = -1 := by
          rw [evalInt_centralizerIntHom]
          change ((0 : ℤ) / a₀) * lam - (1 + a₀ * b₀ * binom2 ((0 : ℤ) / a₀)) = -1
          rw [Int.zero_ediv, zero_mul, binom2_zero, mul_zero, add_zero, zero_sub]
        rw [hφZ, ← sub_eq_add_neg]
        exact comap_Zc_dyadicF κ 1 m' }

theorem centralizerCovariantFiltration_F_infty
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    (T : Heisenberg3) (ha : T.a ≠ 0) (lam : ℤ) :
    (centralizerCovariantFiltration S hS T ha lam).F_infty =
      (inferInstance : MeasurableSpace (ℤ → Solenoid6)) :=
  iSup_dyadicF _

theorem centralizerCovariantFiltration_F_neg_infty_trivial
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    (T : Heisenberg3) (ha : T.a ≠ 0) (lam : ℤ) :
    IsTrivialSigmaAlgebraAE solenoidProductMeasure
      (centralizerCovariantFiltration S hS T ha lam).F_neg_infty := by
  exact isTrivial_dyadicF_neg_infty solenoidNormHaar _

/-- Explicit `IntHom` on `⟨T⟩` for `T ∈ subVZ \ {1}`. -/
def subVZIntHom (T : Heisenberg3) (hVZ : T ∈ Heisenberg3.subVZ) :
    IntHom (Subgroup.zpowers T) :=
  if T.b = 0 then
    { toFun := fun g => Multiplicative.ofAdd (-g.1.c)
      map_one' := by change Multiplicative.ofAdd (-(0 : ℤ)) = 1; simp
      map_mul' := fun g₁ g₂ => by
        have hg₁_VZ : g₁.1 ∈ Heisenberg3.subVZ :=
          (Subgroup.zpowers_le.mpr hVZ) g₁.2
        have hg₂_VZ : g₂.1 ∈ Heisenberg3.subVZ :=
          (Subgroup.zpowers_le.mpr hVZ) g₂.2
        have ha₂ : g₂.1.a = 0 := (mem_subVZ_iff g₂.1).mp hg₂_VZ
        change Multiplicative.ofAdd (-(g₁.1.c + g₂.1.c - g₁.1.b * g₂.1.a)) =
          Multiplicative.ofAdd (-g₁.1.c) * Multiplicative.ofAdd (-g₂.1.c)
        rw [ha₂, mul_zero, sub_zero, ← ofAdd_add]
        congr 1; ring }
  else
    { toFun := fun g => Multiplicative.ofAdd (-g.1.b)
      map_one' := by change Multiplicative.ofAdd (-(0 : ℤ)) = 1; simp
      map_mul' := fun g₁ g₂ => by
        change Multiplicative.ofAdd (-(g₁.1.b + g₂.1.b)) =
          Multiplicative.ofAdd (-g₁.1.b) * Multiplicative.ofAdd (-g₂.1.b)
        rw [← ofAdd_add]
        congr 1; ring }

theorem evalInt_subVZIntHom_ne_zero {T : Heisenberg3}
    (hVZ : T ∈ Heisenberg3.subVZ) (hne : T ≠ 1) :
    evalInt (subVZIntHom T hVZ) ⟨T, Subgroup.mem_zpowers T⟩ ≠ 0 := by
  have ha0 : T.a = 0 := (mem_subVZ_iff T).mp hVZ
  unfold subVZIntHom
  split_ifs with hb0
  · change -T.c ≠ 0
    intro hc
    have hc0 : T.c = 0 := by omega
    apply hne
    ext <;> [exact ha0; exact hb0; exact hc0]
  · change -T.b ≠ 0
    omega

/-- Bundled `⟨T⟩`-covariant filtration for `T ∈ subVZ \ {1}`
(with `F_infty = inferInstance` on the nose). -/
def subVZCovariantFiltration
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    (T : Heisenberg3) (hVZ : T ∈ Heisenberg3.subVZ) :
    CovariantFiltration S (Subgroup.zpowers T) (subVZIntHom T hVZ) :=
  if hb0 : T.b = 0 then
    { F := dyadicF (fun _ => 0)
      le_ambient := dyadicF_le_ambient (fun _ => 0)
      mono := dyadicF_mono (fun _ => 0)
      covariant := fun g m => by
        have ha0 : T.a = 0 := (mem_subVZ_iff T).mp hVZ
        have hTeq : T = ⟨0, 0, T.c⟩ := by ext <;> [exact ha0; exact hb0; rfl]
        have hH : Subgroup.zpowers T = Subgroup.closure {T} := Subgroup.zpowers_eq_closure T
        refine sigmaAlgebraEqAE_of_eq solenoidProductMeasure ?_
        refine comap_filtration_of_closure S hH (subVZIntHom T hVZ) (dyadicF (fun _ => 0))
          ?_ g m
        intro x hx hmem m'
        have hxT : x = T := Set.mem_singleton_iff.mp hmem
        subst x
        have hact_eq : S.act T = solenoidAct T := funext (hS T)
        have hφ : evalInt (subVZIntHom T hVZ) ⟨T, hx⟩ = -T.c := by
          unfold subVZIntHom; simp only [hb0, ↓reduceIte]; rfl
        rw [hact_eq, hφ, ← sub_eq_add_neg]
        conv_lhs => rw [hTeq]
        exact comap_Zc_dyadicF (fun _ => 0) T.c m' }
  else
    { F := triadicF
      le_ambient := triadicF_le_ambient
      mono := triadicF_mono
      covariant := fun g m => by
        have ha0 : T.a = 0 := (mem_subVZ_iff T).mp hVZ
        have hTeq : T = ⟨0, T.b, T.c⟩ := by ext <;> [exact ha0; rfl; rfl]
        have hH : Subgroup.zpowers T = Subgroup.closure {T} := Subgroup.zpowers_eq_closure T
        refine sigmaAlgebraEqAE_of_eq solenoidProductMeasure ?_
        refine comap_filtration_of_closure S hH (subVZIntHom T hVZ) triadicF ?_ g m
        intro x hx hmem m'
        have hxT : x = T := Set.mem_singleton_iff.mp hmem
        subst x
        have hact_eq : S.act T = solenoidAct T := funext (hS T)
        have hφ : evalInt (subVZIntHom T hVZ) ⟨T, hx⟩ = -T.b := by
          unfold subVZIntHom; simp only [hb0, ↓reduceIte]; rfl
        rw [hact_eq, hφ, ← sub_eq_add_neg]
        conv_lhs => rw [hTeq]
        exact comap_VZ_triadicF T.b T.c m' }

theorem subVZCovariantFiltration_F_infty
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    (T : Heisenberg3) (hVZ : T ∈ Heisenberg3.subVZ) :
    (subVZCovariantFiltration S hS T hVZ).F_infty =
      (inferInstance : MeasurableSpace (ℤ → Solenoid6)) := by
  unfold subVZCovariantFiltration CovariantFiltration.F_infty
  split_ifs
  · exact iSup_dyadicF (fun _ => 0)
  · exact iSup_triadicF

theorem subVZCovariantFiltration_F_neg_infty_trivial
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    (T : Heisenberg3) (hVZ : T ∈ Heisenberg3.subVZ) :
    IsTrivialSigmaAlgebraAE solenoidProductMeasure
      (subVZCovariantFiltration S hS T hVZ).F_neg_infty := by
  unfold subVZCovariantFiltration CovariantFiltration.F_neg_infty
  split_ifs
  · exact isTrivial_dyadicF_neg_infty solenoidNormHaar (fun _ => 0)
  · exact isTrivial_triadicF_neg_infty solenoidNormHaar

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
        IsTrivialSigmaAlgebraAE solenoidProductMeasure fil.F_neg_infty) := by
  refine ⟨fun T ha => ?_, fun T hVZ hne => ?_⟩
  · intro g₀ T₀
    have hH : Subgroup.centralizer ({T} : Set Heisenberg3) =
        Subgroup.closure {T₀, Heisenberg3.Z} := centralizer_heis_eq_closure ha
    refine ⟨hH, fun lam => ?_⟩
    let φ := centralizerIntHom T ha lam
    let fil := centralizerCovariantFiltration S hS T ha lam
    have hT₀ : T₀ ∈ Subgroup.centralizer ({T} : Set Heisenberg3) :=
      hH ▸ Subgroup.subset_closure (Or.inl rfl)
    have hZ : Heisenberg3.Z ∈ Subgroup.centralizer ({T} : Set Heisenberg3) :=
      hH ▸ Subgroup.subset_closure (Or.inr rfl)
    have ha₀ : T.a / g₀ ≠ 0 := centralizer_a0_ne_zero ha
    refine ⟨φ, fil, ⟨hT₀, ?_⟩, ⟨hZ, ?_⟩,
      sigmaAlgebraEqAE_of_eq solenoidProductMeasure
        (centralizerCovariantFiltration_F_infty S hS T ha lam),
      centralizerCovariantFiltration_F_neg_infty_trivial S hS T ha lam⟩
    · rw [evalInt_centralizerIntHom]
      change ((T.a / g₀) / (T.a / g₀)) * lam -
        (0 + (T.a / g₀) * (T.b / g₀) * binom2 ((T.a / g₀) / (T.a / g₀))) = lam
      rw [Int.ediv_self ha₀, one_mul, binom2_one, mul_zero, add_zero, sub_zero]
    · rw [evalInt_centralizerIntHom]
      change ((0 : ℤ) / (T.a / g₀)) * lam -
        (1 + (T.a / g₀) * (T.b / g₀) * binom2 ((0 : ℤ) / (T.a / g₀))) = -1
      rw [Int.zero_ediv, zero_mul, binom2_zero, mul_zero, add_zero, zero_sub]
  · exact ⟨subVZIntHom T hVZ, subVZCovariantFiltration S hS T hVZ,
      evalInt_subVZIntHom_ne_zero hVZ hne,
      sigmaAlgebraEqAE_of_eq solenoidProductMeasure
        (subVZCovariantFiltration_F_infty S hS T hVZ),
      subVZCovariantFiltration_F_neg_infty_trivial S hS T hVZ⟩

/-! ## Section 4: Part (c) — Multilinear expansion and unconditional simultaneous nilsequence convergence -/

theorem condExp_eq_zero_of_isTrivial {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    (hTriv : IsTrivialSigmaAlgebraAE μ m) {f : X → ℂ}
    (hf : Integrable f μ) (hmean : ∫ x, f x ∂μ = 0) :
    μ[f | m] =ᵐ[μ] 0 := by
  let _ : MeasurableSpace X := m₀
  have _ : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  simp only [integral_zero]
  rcases hTriv s hs with hs0 | hsc0
  · rw [Measure.restrict_eq_zero.mpr hs0, integral_zero_measure]
  · rw [setIntegral_congr_set (ae_eq_univ.mpr hsc0), setIntegral_univ, hmean]

/-- Restrict an `H₂`-covariant `φ`-filtration to a subgroup `H₁ ≤ H₂`. -/
def restrictCovariantFiltration {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    {S : MPSystem G X μ} {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂)
    (φ : IntHom H₂) (fil : CovariantFiltration S H₂ φ) :
    CovariantFiltration S H₁ (φ.comp (Subgroup.inclusion hle)) where
  F := fil.F
  le_ambient := fil.le_ambient
  mono := fil.mono
  covariant g m := fil.covariant ⟨g.1, hle g.2⟩ m

theorem centralizerIntHom_ne_zero_of_gt {T : Heisenberg3} (ha : T.a ≠ 0)
    {g : Subgroup.centralizer ({T} : Set Heisenberg3)} (hg1 : g.1 ≠ 1)
    {lam : ℤ} (hlam : |g.1.c + (T.a / (Int.gcd T.a T.b : ℤ)) * (T.b / (Int.gcd T.a T.b : ℤ)) *
        binom2 (g.1.a / (T.a / (Int.gcd T.a T.b : ℤ)))| < lam) :
    evalInt (centralizerIntHom T ha lam) g ≠ 0 := by
  let g₀ : ℤ := (Int.gcd T.a T.b : ℤ)
  let a₀ : ℤ := T.a / g₀
  let b₀ : ℤ := T.b / g₀
  let q : ℤ := g.1.a / a₀
  let r : ℤ := g.1.c + a₀ * b₀ * binom2 q
  change |r| < lam at hlam
  rw [evalInt_centralizerIntHom]
  change q * lam - r ≠ 0
  by_cases hq0 : q = 0
  · rw [hq0, zero_mul, zero_sub, neg_ne_zero]
    intro hr0
    apply hg1
    have hdecomp := (mem_centralizer_heis_iff ha g.1).mp g.2
    change g.1 = (⟨a₀, b₀, 0⟩ : Heisenberg3) ^ q * Heisenberg3.Z ^ r at hdecomp
    rw [hq0, hr0, zpow_zero, zpow_zero, mul_one] at hdecomp
    exact hdecomp
  · intro heq
    have hqr : q * lam = r := sub_eq_zero.mp heq
    have hlam_pos : 0 < lam := lt_of_le_of_lt (abs_nonneg r) hlam
    have hq_abs : 1 ≤ |q| := Int.one_le_abs hq0
    have habs : lam ≤ |q * lam| := by
      rw [abs_mul, abs_of_pos hlam_pos]
      nlinarith
    rw [hqr] at habs
    linarith

theorem subgroupH_UV_one_le_zpowers (U : Heisenberg3) :
    subgroupH_UV 2 U 1 ≤ Subgroup.zpowers U := by
  unfold subgroupH_UV
  rw [Subgroup.closure_le]
  intro x hx
  rcases hx with hU | ⟨h, rfl⟩
  · rw [Set.mem_singleton_iff.mp hU]
    exact Subgroup.mem_zpowers U
  · unfold terminalEngelShift
    have hcomm : Commute U (1 : Heisenberg3) := Commute.one_right U
    simp only [hcomm, ↓reduceDIte, inv_one, mul_one]
    exact Subgroup.zpow_mem (Subgroup.zpowers U) (Subgroup.mem_zpowers U) _

theorem weightedErgAvg_add (N : ℕ) (w a b : ℤ → ℂ) :
    weightedErgAvg N w (fun n => a n + b n) = weightedErgAvg N w a + weightedErgAvg N w b := by
  unfold weightedErgAvg
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

theorem weightedErgAvg_finset_sum {ι : Type*} (s : Finset ι) (N : ℕ) (w : ℤ → ℂ)
    (a : ι → ℤ → ℂ) :
    weightedErgAvg N w (fun n => ∑ i ∈ s, a i n) = ∑ i ∈ s, weightedErgAvg N w (a i) := by
  unfold weightedErgAvg
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem weightedErgAvg_const_mul (N : ℕ) (w : ℤ → ℂ) (c : ℂ) (a : ℤ → ℂ) :
    weightedErgAvg N w (fun n => c * a n) = c * weightedErgAvg N w a := by
  unfold weightedErgAvg
  have h1 : ∀ n : ℤ, w n * (c * a n) = c * (w n * a n) := fun n => by ring
  simp_rw [h1, ← Finset.mul_sum]
  ring

theorem weightedErgAvg_const (N : ℕ) (w : ℤ → ℂ) (c : ℂ) :
    weightedErgAvg N w (fun _ => c) = c * ergAvg N w := by
  have h := weightedErgAvg_const_mul N w c (fun _ => 1)
  simpa [weightedErgAvg, ergAvg] using h

theorem single_orbit_nilseq_vanish_of
    (hHalfI : ∀ {c : ℕ} {G X : Type} [Group G] [MeasurableSpace X] {μ : Measure X},
      IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
      (U V : G), U ≠ 1 → U ≠ V →
      ∀ (φ : IntHom (subgroupH_UV c U V)), IsTransverseCaseI c U V φ →
      ∀ (fil : CovariantFiltration S (subgroupH_UV c U V) φ)
      (f₁ f₂ : X → ℂ), Measurable[fil.F_infty] f₁ → Measurable f₂ →
      (∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) →
      (μ[f₁ | fil.F_neg_infty] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
          atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
          Tendsto (fun N => weightedErgAvg N ψ
            (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)))
    (hHK : HostKraNilsequenceCriterion)
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    (U : Heisenberg3) (hU : U ≠ 1)
    (g : (ℤ → Solenoid6) → ℂ) (hgm : Measurable g) (hgb : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C)
    (hg0 : ∫ y, g y ∂solenoidProductMeasure = 0) :
    ∀ᵐ x ∂solenoidProductMeasure, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      Tendsto (fun N => weightedErgAvg N ψ (fun n => g (S.act (U ^ n) x))) atTop (𝓝 0) := by
  have _ := S.isProb
  rcases hgb with ⟨Cg, hCg⟩
  have hg_int : Integrable g solenoidProductMeasure :=
    Integrable.of_bound hgm.aestronglyMeasurable Cg (ae_of_all _ hCg)
  have hterm1 : terminalEngelShift 2 U 1 (fun _ => (1 : ℤ)) = U := by
    unfold terminalEngelShift
    have hcomm : Commute U (1 : Heisenberg3) := Commute.one_right U
    simp only [hcomm, ↓reduceDIte, inv_one, mul_one, zpow_one]
  by_cases ha : U.a = 0
  · have hVZ : U ∈ Heisenberg3.subVZ := (mem_subVZ_iff U).mpr ha
    have hle : subgroupH_UV 2 U 1 ≤ Subgroup.zpowers U := subgroupH_UV_one_le_zpowers U
    let φ₀ := subVZIntHom U hVZ
    let fil₀ := subVZCovariantFiltration S hS U hVZ
    let φ := φ₀.comp (Subgroup.inclusion hle)
    let fil := restrictCovariantFiltration hle φ₀ fil₀
    have hφU : evalInt φ ⟨U, Subgroup.subset_closure (Or.inl rfl)⟩ ≠ 0 :=
      evalInt_subVZIntHom_ne_zero hVZ hU
    have hφ_trans : IsTransverseCaseI 2 U 1 φ := by
      refine ⟨hφU, ⟨fun _ => 1, ?_⟩⟩
      have heq_sub : (⟨terminalEngelShift 2 U 1 (fun _ => 1),
          Subgroup.subset_closure (Or.inr ⟨fun _ => 1, rfl⟩)⟩ : subgroupH_UV 2 U 1) =
          ⟨U, Subgroup.subset_closure (Or.inl rfl)⟩ := Subtype.ext hterm1
      rwa [heq_sub]
    have hFinf : fil.F_infty = (inferInstance : MeasurableSpace (ℤ → Solenoid6)) :=
      subVZCovariantFiltration_F_infty S hS U hVZ
    have hgm_inf : Measurable[fil.F_infty] g := by rw [hFinf]; exact hgm
    have hcond0 : solenoidProductMeasure[g | fil.F_neg_infty] =ᵐ[solenoidProductMeasure] 0 :=
      condExp_eq_zero_of_isTrivial solenoidProductMeasure
        (iInf_le_of_le 0 (fil.le_ambient 0))
        (subVZCovariantFiltration_F_neg_infty_trivial S hS U hVZ) hg_int hg0
    have hres := (hHalfI Witnesses.heisenberg3_isNilpotentOfStep2 S U 1 hU hU φ hφ_trans fil
      g (fun _ => 1) hgm_inf measurable_const ⟨Cg, hCg⟩ ⟨1, fun _ => by simp⟩ hcond0).2.1 hHK
    filter_upwards [hres] with x hx d₀ ψ hψ
    simpa [one_pow, S.act_one, mul_one] using hx d₀ ψ hψ
  · have hU_cent : U ∈ Subgroup.centralizer ({U} : Set Heisenberg3) :=
      Subgroup.mem_centralizer_iff.mpr fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]
    have hle : subgroupH_UV 2 U 1 ≤ Subgroup.centralizer ({U} : Set Heisenberg3) :=
      le_trans (subgroupH_UV_one_le_zpowers U) (Subgroup.zpowers_le.mpr hU_cent)
    let g₀ : ℤ := (Int.gcd U.a U.b : ℤ)
    let a₀ : ℤ := U.a / g₀
    let b₀ : ℤ := U.b / g₀
    let lam : ℤ := |U.c + a₀ * b₀ * binom2 (U.a / a₀)| + 1
    let φ₀ := centralizerIntHom U ha lam
    let fil₀ := centralizerCovariantFiltration S hS U ha lam
    let φ := φ₀.comp (Subgroup.inclusion hle)
    let fil := restrictCovariantFiltration hle φ₀ fil₀
    have hφU : evalInt φ ⟨U, Subgroup.subset_closure (Or.inl rfl)⟩ ≠ 0 :=
      centralizerIntHom_ne_zero_of_gt ha (g := ⟨U, hU_cent⟩) hU (by dsimp [lam, a₀, b₀, g₀]; omega)
    have hφ_trans : IsTransverseCaseI 2 U 1 φ := by
      refine ⟨hφU, ⟨fun _ => 1, ?_⟩⟩
      have heq_sub : (⟨terminalEngelShift 2 U 1 (fun _ => 1),
          Subgroup.subset_closure (Or.inr ⟨fun _ => 1, rfl⟩)⟩ : subgroupH_UV 2 U 1) =
          ⟨U, Subgroup.subset_closure (Or.inl rfl)⟩ := Subtype.ext hterm1
      rwa [heq_sub]
    have hFinf : fil.F_infty = (inferInstance : MeasurableSpace (ℤ → Solenoid6)) :=
      centralizerCovariantFiltration_F_infty S hS U ha lam
    have hgm_inf : Measurable[fil.F_infty] g := by rw [hFinf]; exact hgm
    have hcond0 : solenoidProductMeasure[g | fil.F_neg_infty] =ᵐ[solenoidProductMeasure] 0 :=
      condExp_eq_zero_of_isTrivial solenoidProductMeasure
        (iInf_le_of_le 0 (fil.le_ambient 0))
        (centralizerCovariantFiltration_F_neg_infty_trivial S hS U ha lam) hg_int hg0
    have hres := (hHalfI Witnesses.heisenberg3_isNilpotentOfStep2 S U 1 hU hU φ hφ_trans fil
      g (fun _ => 1) hgm_inf measurable_const ⟨Cg, hCg⟩ ⟨1, fun _ => by simp⟩ hcond0).2.1 hHK
    filter_upwards [hres] with x hx d₀ ψ hψ
    simpa [one_pow, S.act_one, mul_one] using hx d₀ ψ hψ

theorem multi_orbit_caseII_nilseq_vanish_of
    (hHalfII : ∀ {G X : Type} [Group G] [MeasurableSpace X] {μ : Measure X},
      IsNilpotentOfStep 2 G → ∀ (S : MPSystem G X μ)
      {k : ℕ}, 2 ≤ k → ∀ (T : Fin k → G), Function.Injective T →
      ∀ (l : Fin k), T l ≠ 1 →
      ∀ (H : Subgroup G), (H = Subgroup.centralizer ({T l} : Set G) ∨
        ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧
          H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G)))) →
      ∀ (φ : IntHom H), IsTransverseCaseII T l H φ →
      ∀ (fil : CovariantFiltration S H φ)
      (f : Fin k → X → ℂ), Measurable[fil.F_infty] (f l) → (∀ m, Measurable (f m)) →
      (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
      (μ[f l | fil.F_neg_infty] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0)))
    (hHK : HostKraNilsequenceCriterion)
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → Heisenberg3)
    (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (l : Fin k) (hal : (T l).a ≠ 0)
    (f' : Fin k → (ℤ → Solenoid6) → ℂ)
    (hf'm : ∀ m, Measurable (f' m)) (hf'b : ∀ m, ∃ C : ℝ, ∀ x, ‖f' m x‖ ≤ C)
    (hf'l0 : ∫ y, f' l y ∂solenoidProductMeasure = 0) :
    ∀ᵐ x ∂solenoidProductMeasure, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
      Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f' x)) atTop (𝓝 0) := by
  have _ := S.isProb
  let H := Subgroup.centralizer ({T l} : Set Heisenberg3)
  let g₀ : ℤ := (Int.gcd (T l).a (T l).b : ℤ)
  let a₀ : ℤ := (T l).a / g₀
  let b₀ : ℤ := (T l).b / g₀
  let rVal : Heisenberg3 → ℤ := fun x => |x.c + a₀ * b₀ * binom2 (x.a / a₀)|
  let lam : ℤ := 1 + rVal (T l) +
    ∑ m : Fin k, (rVal (T l * (T m)⁻¹) + rVal ⁅T l, T m⁆)
  have hsum_nonneg : 0 ≤ ∑ m : Fin k, (rVal (T l * (T m)⁻¹) + rVal ⁅T l, T m⁆) :=
    Finset.sum_nonneg fun m _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  let φ := centralizerIntHom (T l) hal lam
  let fil := centralizerCovariantFiltration S hS (T l) hal lam
  have hTl_H : T l ∈ H :=
    Subgroup.mem_centralizer_iff.mpr fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]
  have hφ_trans : IsTransverseCaseII T l H φ := by
    refine ⟨⟨hTl_H, ?_⟩, fun m hml hcomm => ?_, fun m _ hncomm => ?_⟩
    · refine centralizerIntHom_ne_zero_of_gt hal (g := ⟨T l, hTl_H⟩) (hTne l) ?_
      change rVal (T l) < lam
      dsimp [lam]
      linarith
    · have hTm_H : T m ∈ H :=
        Subgroup.mem_centralizer_iff.mpr fun x hx => by
          rw [Set.mem_singleton_iff.mp hx]; exact hcomm
      have hdiff_H : T l * (T m)⁻¹ ∈ H := H.mul_mem hTl_H (H.inv_mem hTm_H)
      have hdiff_ne : T l * (T m)⁻¹ ≠ 1 :=
        fun heq => hml (hTinj (mul_inv_eq_one.mp heq).symm)
      refine ⟨hdiff_H, centralizerIntHom_ne_zero_of_gt hal
        (g := ⟨T l * (T m)⁻¹, hdiff_H⟩) hdiff_ne ?_⟩
      change rVal (T l * (T m)⁻¹) < lam
      have hle_sum : rVal (T l * (T m)⁻¹) ≤
          ∑ j : Fin k, (rVal (T l * (T j)⁻¹) + rVal ⁅T l, T j⁆) := by
        have hterm_le : rVal (T l * (T m)⁻¹) ≤ rVal (T l * (T m)⁻¹) + rVal ⁅T l, T m⁆ :=
          le_add_of_nonneg_right (abs_nonneg _)
        exact hterm_le.trans (Finset.single_le_sum
          (f := fun j : Fin k => rVal (T l * (T j)⁻¹) + rVal ⁅T l, T j⁆)
          (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ m))
      have hrTl : 0 ≤ rVal (T l) := abs_nonneg _
      dsimp [lam]
      linarith
    · have hcm_Z : ⁅T l, T m⁆ ∈ Subgroup.center Heisenberg3 :=
        Witnesses.heisenberg3_commutator_mem_center (T l) (T m)
      have hcm_H : ⁅T l, T m⁆ ∈ H :=
        Subgroup.mem_centralizer_iff.mpr fun x hx => by
          rw [Set.mem_singleton_iff.mp hx]
          exact Subgroup.mem_center_iff.mp hcm_Z (T l)
      have hcm_ne : ⁅T l, T m⁆ ≠ 1 :=
        fun heq => hncomm (commutatorElement_eq_one_iff_commute.mp heq)
      refine ⟨hcm_H, centralizerIntHom_ne_zero_of_gt hal
        (g := ⟨⁅T l, T m⁆, hcm_H⟩) hcm_ne ?_⟩
      change rVal ⁅T l, T m⁆ < lam
      have hle_sum : rVal ⁅T l, T m⁆ ≤
          ∑ j : Fin k, (rVal (T l * (T j)⁻¹) + rVal ⁅T l, T j⁆) := by
        have hterm_le : rVal ⁅T l, T m⁆ ≤ rVal (T l * (T m)⁻¹) + rVal ⁅T l, T m⁆ :=
          le_add_of_nonneg_left (abs_nonneg _)
        exact hterm_le.trans (Finset.single_le_sum
          (f := fun j : Fin k => rVal (T l * (T j)⁻¹) + rVal ⁅T l, T j⁆)
          (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ m))
      have hrTl : 0 ≤ rVal (T l) := abs_nonneg _
      dsimp [lam]
      linarith
  have hFinf : fil.F_infty = (inferInstance : MeasurableSpace (ℤ → Solenoid6)) :=
    centralizerCovariantFiltration_F_infty S hS (T l) hal lam
  have hflm_inf : Measurable[fil.F_infty] (f' l) := by
    rw [hFinf]
    exact hf'm l
  rcases hf'b l with ⟨Cl, hCl⟩
  have hfl_int : Integrable (f' l) solenoidProductMeasure :=
    Integrable.of_bound (hf'm l).aestronglyMeasurable Cl (ae_of_all _ hCl)
  have hfl_cond0 : solenoidProductMeasure[f' l | fil.F_neg_infty] =ᵐ[solenoidProductMeasure] 0 :=
    condExp_eq_zero_of_isTrivial solenoidProductMeasure
      (iInf_le_of_le 0 (fil.le_ambient 0))
      (centralizerCovariantFiltration_F_neg_infty_trivial S hS (T l) hal lam) hfl_int hf'l0
  exact (hHalfII Witnesses.heisenberg3_isNilpotentOfStep2 S hk T hTinj l (hTne l)
    H (Or.inl rfl) φ hφ_trans fil f' hflm_inf hf'm hf'b hfl_cond0).2.1 hHK

/-- Theorem 7(c): Unconditional simultaneous-nilsequence convergence (eq. (14)) on the zero-entropy
solenoid action for all pairwise distinct `T_1, ..., T_k ∈ H_3(ℤ) \ {1}` with at most one in `⟨V, Z⟩`
(parameterized by Theorem 5(b) Cases I and II alongside `[HK]` and `[Leibman]`). -/
theorem ae_ball_finset {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {P : ι → X → Prop} (h : ∀ i ∈ s, ∀ᵐ x ∂μ, P i x) :
    ∀ᵐ x ∂μ, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ae_of_all _ fun _ _ hi => False.elim (Finset.notMem_empty _ hi)
  | @insert a t hat ih =>
      filter_upwards [h a (Finset.mem_insert_self a t),
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)] with x hxa hxt i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact hxa
      · exact hxt i hit

theorem tendsto_sum_zero_of {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    (h : ∀ i ∈ s, Tendsto (a i) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ i ∈ s, a i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
      simp_rw [Finset.sum_insert hit]
      simpa using (h i (Finset.mem_insert_self i t)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem thm_solenoid_c_of
    (hHalfI : ∀ {c : ℕ} {G X : Type} [Group G] [MeasurableSpace X] {μ : Measure X},
      IsNilpotentOfStep c G → ∀ (S : MPSystem G X μ)
      (U V : G), U ≠ 1 → U ≠ V →
      ∀ (φ : IntHom (subgroupH_UV c U V)), IsTransverseCaseI c U V φ →
      ∀ (fil : CovariantFiltration S (subgroupH_UV c U V) φ)
      (f₁ f₂ : X → ℂ), Measurable[fil.F_infty] f₁ → Measurable f₂ →
      (∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) →
      (μ[f₁ | fil.F_neg_infty] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
          atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
          Tendsto (fun N => weightedErgAvg N ψ
            (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)))
    (hHalfII : ∀ {G X : Type} [Group G] [MeasurableSpace X] {μ : Measure X},
      IsNilpotentOfStep 2 G → ∀ (S : MPSystem G X μ)
      {k : ℕ}, 2 ≤ k → ∀ (T : Fin k → G), Function.Injective T →
      ∀ (l : Fin k), T l ≠ 1 →
      ∀ (H : Subgroup G), (H = Subgroup.centralizer ({T l} : Set G) ∨
        ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧
          H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G)))) →
      ∀ (φ : IntHom H), IsTransverseCaseII T l H φ →
      ∀ (fil : CovariantFiltration S H φ)
      (f : Fin k → X → ℂ), Measurable[fil.F_infty] (f l) → (∀ m, Measurable (f m)) →
      (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
      (μ[f l | fil.F_neg_infty] =ᵐ[μ] 0) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0)))
    (hHK : HostKraNilsequenceCriterion) (hLeib : LeibmanNilsequenceLimit)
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
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂solenoidProductMeasure) * L)) := by
  classical
  have _ := S.isProb
  let μ := solenoidProductMeasure
  let c : Fin k → ℂ := fun m => ∫ y, f m y ∂μ
  let d : Fin k → (ℤ → Solenoid6) → ℂ := fun m x => f m x - c m
  let ft : Finset (Fin k) → Fin k → (ℤ → Solenoid6) → ℂ :=
    fun t m => if m ∈ t then d m else fun _ => c m
  have hdm : ∀ m, Measurable (d m) := fun m => (hfm m).sub measurable_const
  have hdb : ∀ m, ∃ C : ℝ, ∀ x, ‖d m x‖ ≤ C := fun m => by
    rcases hfb m with ⟨Cm, hCm⟩
    exact ⟨Cm + ‖c m‖, fun x => (norm_sub_le _ _).trans (add_le_add (hCm x) le_rfl)⟩
  have hd0 : ∀ m, ∫ y, d m y ∂μ = 0 := fun m => by
    rcases hfb m with ⟨Cm, hCm⟩
    have hint : Integrable (f m) μ :=
      Integrable.of_bound (hfm m).aestronglyMeasurable Cm (ae_of_all _ hCm)
    dsimp [d, c]
    rw [integral_sub hint (integrable_const _), integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have hft_m : ∀ (t : Finset (Fin k)) (m : Fin k), Measurable (ft t m) := fun t m => by
    dsimp [ft]; split_ifs <;> [exact hdm m; exact measurable_const]
  have hft_b : ∀ (t : Finset (Fin k)) (m : Fin k), ∃ C : ℝ, ∀ x, ‖ft t m x‖ ≤ C := fun t m => by
    dsimp [ft]; split_ifs
    · exact hdb m
    · exact ⟨‖c m‖, fun _ => le_rfl⟩
  have hexpand : ∀ (x : ℤ → Solenoid6) (n : ℤ),
      orbitProd S T f x n =
        ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset, orbitProd S T (ft t) x n := by
    intro x n
    unfold orbitProd
    have hsplit : ∀ m : Fin k, f m (S.act ((T m) ^ n) x) =
        d m (S.act ((T m) ^ n) x) + c m := fun m => (sub_add_cancel _ _).symm
    simp_rw [hsplit, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [← Finset.prod_sdiff (Finset.subset_univ t), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun m hm => ?_
      dsimp only [ft]; simp only [hm, ↓reduceIte]
    · refine Finset.prod_congr rfl fun m hm => ?_
      have hnot : m ∉ t := (Finset.mem_sdiff.mp hm).2
      dsimp only [ft]; simp only [hnot, ↓reduceIte]
  have hvanish_nonempty : ∀ t ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
      ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T (ft t) x)) atTop (𝓝 0) := by
    intro t ht
    have ht_ne : t.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase ht)
    by_cases hex_nonVZ : ∃ l ∈ t, (T l).a ≠ 0
    · rcases hex_nonVZ with ⟨l, hlt, hal⟩
      have hftl0 : ∫ y, ft t l y ∂μ = 0 := by
        dsimp only [ft]; simp only [hlt, ↓reduceIte]; exact hd0 l
      by_cases hk2 : 2 ≤ k
      · exact multi_orbit_caseII_nilseq_vanish_of hHalfII hHK S hS hk2 T hTinj hTne
          l hal (ft t) (hft_m t) (hft_b t) hftl0
      · have hk1 : k = 1 := by omega
        subst hk1
        have hl0 : l = 0 := Fin.ext (by omega)
        subst hl0
        have hsingle : ∀ x n, orbitProd S T (ft t) x n = d 0 (S.act ((T 0) ^ n) x) := by
          intro x n
          unfold orbitProd
          rw [Fin.prod_univ_one]
          dsimp only [ft]; simp only [hlt, ↓reduceIte]
        have hres := single_orbit_nilseq_vanish_of hHalfI hHK S hS (T 0) (hTne 0)
          (d 0) (hdm 0) (hdb 0) (hd0 0)
        filter_upwards [hres] with x hx d₀ ψ hψ
        have heq_seq : orbitProd S T (ft t) x = fun n => d 0 (S.act ((T 0) ^ n) x) :=
          funext (hsingle x)
        rw [heq_seq]
        exact hx d₀ ψ hψ
    · push Not at hex_nonVZ
      rcases ht_ne with ⟨l, hlt⟩
      have ht_eq : t = {l} := by
        ext m
        simp only [Finset.mem_singleton]
        constructor
        · intro hmt
          exact hVZ m l ((mem_subVZ_iff (T m)).mpr (hex_nonVZ m hmt))
            ((mem_subVZ_iff (T l)).mpr (hex_nonVZ l hlt))
        · rintro rfl; exact hlt
      let C_rest : ℂ := ∏ m ∈ Finset.univ.erase l, c m
      have hsingle : ∀ x n,
          orbitProd S T (ft t) x n = C_rest * d l (S.act ((T l) ^ n) x) := by
        intro x n
        unfold orbitProd
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun m hm => ?_
          have hne : m ≠ l := Finset.ne_of_mem_erase hm
          have hnot : m ∉ t := by rw [ht_eq, Finset.mem_singleton]; exact hne
          dsimp only [ft]; simp only [hnot, ↓reduceIte]
        · dsimp only [ft]; simp only [hlt, ↓reduceIte]
      have hres := single_orbit_nilseq_vanish_of hHalfI hHK S hS (T l) (hTne l)
        (d l) (hdm l) (hdb l) (hd0 l)
      filter_upwards [hres] with x hx d₀ ψ hψ
      have heq_seq : orbitProd S T (ft t) x =
          fun n => C_rest * d l (S.act ((T l) ^ n) x) := funext (hsingle x)
      rw [heq_seq]
      simp_rw [weightedErgAvg_const_mul]
      simpa using (hx d₀ ψ hψ).const_mul C_rest
  have hae_all : ∀ᵐ x ∂μ,
      ∀ t ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T (ft t) x)) atTop (𝓝 0) :=
    ae_ball_finset _ hvanish_nonempty
  filter_upwards [hae_all] with x hx d₀ ψ hψ
  obtain ⟨L, hL⟩ := hLeib d₀ ψ hψ
  refine ⟨L, hL, ?_⟩
  have hsum_eq : ∀ N : ℕ,
      weightedErgAvg N ψ (orbitProd S T f x) =
        ((∏ m : Fin k, c m) * ergAvg N ψ) +
          ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
            weightedErgAvg N ψ (orbitProd S T (ft t) x) := by
    intro N
    have hseq : orbitProd S T f x =
        fun n => ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset, orbitProd S T (ft t) x n :=
      funext (hexpand x)
    rw [hseq, weightedErgAvg_finset_sum,
      ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Finset.univ)]
    congr 1
    have hempty : orbitProd S T (ft ∅) x = fun _ => ∏ m : Fin k, c m := by
      funext n; unfold orbitProd; simp [ft]
    rw [hempty, weightedErgAvg_const]
  simp_rw [hsum_eq]
  have h0_sum : Tendsto (fun N : ℕ =>
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        weightedErgAvg N ψ (orbitProd S T (ft t) x)) atTop (𝓝 0) :=
    tendsto_sum_zero_of ((Finset.univ : Finset (Fin k)).powerset.erase ∅)
      (fun t N => weightedErgAvg N ψ (orbitProd S T (ft t) x))
      (fun t ht => hx t ht d₀ ψ hψ)
  simpa using (hL.const_mul (∏ m : Fin k, c m)).add h0_sum

end NilpotentGowers.Proofs.Solenoid
