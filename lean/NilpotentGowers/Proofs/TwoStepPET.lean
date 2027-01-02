-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import NilpotentGowers.Defs
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal commutatorElement

namespace NilpotentGowers.Proofs.TwoStepPET

/-! ## Section 1: Binomial exponent `binom2`, 2-step nilpotent identities, and polynomial words -/

/-- Integer binomial coefficient `n * (n - 1) / 2`. -/
def binom2 (n : ℤ) : ℤ :=
  (n * (n - 1)) / 2

lemma two_mul_binom2 (n : ℤ) : 2 * binom2 n = n * (n - 1) := by
  unfold binom2
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  · have h : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]

@[simp] lemma binom2_zero : binom2 0 = 0 := by decide
@[simp] lemma binom2_one : binom2 1 = 0 := by decide
@[simp] lemma binom2_two : binom2 2 = 1 := by decide

lemma binom2_add_one (n : ℤ) : binom2 (n + 1) = binom2 n + n := by
  have h1 := two_mul_binom2 (n + 1)
  have h2 := two_mul_binom2 n
  linarith

lemma binom2_add (n h : ℤ) : binom2 (n + h) = binom2 n + n * h + binom2 h := by
  have h1 := two_mul_binom2 (n + h)
  have h2 := two_mul_binom2 n
  have h3 := two_mul_binom2 h
  linarith

/-- In a `2`-step nilpotent group, every commutator lies in the center. -/
lemma comm_mem_center {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b : G) :
    ⁅a, b⁆ ∈ Subgroup.center G := by
  have hbot : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2 = ⊥ := hG.2
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
    Subgroup.lowerCentralSeries_zero] at hbot
  have hab : ⁅a, b⁆ ∈ (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  rw [Subgroup.mem_center_iff]
  intro g
  have hcomm : ⁅⁅a, b⁆, g⁆ ∈ (⊥ : Subgroup G) := by
    rw [← hbot]
    exact Subgroup.commutator_mem_commutator hab (Subgroup.mem_top g)
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcomm
  exact hcomm.eq.symm

lemma center_commute {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    Commute z g :=
  (Subgroup.mem_center_iff.mp hz g).symm

lemma mul_comm_commutator {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b : G) :
    a * b = b * a * ⁅a, b⁆ := by
  have hc := center_commute (comm_mem_center hG a b) (b * a)
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = ⁅a, b⁆ * (b * a) := rfl
    _ = b * a * ⁅a, b⁆ := hc.eq

lemma comm_mul_left {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b c : G) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have hbc : b * c * b⁻¹ = ⁅b, c⁆ * c := by
    change b * c * b⁻¹ = (b * c * b⁻¹ * c⁻¹) * c
    group
  have hca := (center_commute (comm_mem_center hG b c) a).symm
  have hcab := center_commute (comm_mem_center hG b c) ⁅a, c⁆
  calc ⁅a * b, c⁆ = a * (b * c * b⁻¹) * a⁻¹ * c⁻¹ := by
        change (a * b) * c * (a * b)⁻¹ * c⁻¹ = _
        group
    _ = a * (⁅b, c⁆ * c) * a⁻¹ * c⁻¹ := by rw [hbc]
    _ = (a * ⁅b, c⁆) * c * a⁻¹ * c⁻¹ := by group
    _ = (⁅b, c⁆ * a) * c * a⁻¹ * c⁻¹ := by rw [hca.eq]
    _ = ⁅b, c⁆ * (a * c * a⁻¹ * c⁻¹) := by group
    _ = ⁅b, c⁆ * ⁅a, c⁆ := rfl
    _ = ⁅a, c⁆ * ⁅b, c⁆ := hcab.eq

lemma comm_mul_right {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have h1 : ⁅b * c, a⁆ = ⁅b, a⁆ * ⁅c, a⁆ := comm_mul_left hG b c a
  have h2 := congrArg Inv.inv h1
  rw [commutatorElement_inv, mul_inv_rev, commutatorElement_inv, commutatorElement_inv] at h2
  rw [h2]
  exact (center_commute (comm_mem_center hG a c) ⁅a, b⁆).eq

def commLeftHom {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (b : G) : G →* G where
  toFun a := ⁅a, b⁆
  map_one' := commutatorElement_one_left b
  map_mul' x y := comm_mul_left hG x y b

def commRightHom {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a : G) : G →* G where
  toFun b := ⁅a, b⁆
  map_one' := commutatorElement_one_right a
  map_mul' x y := comm_mul_right hG a x y

lemma comm_zpow_left {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b : G) (n : ℤ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n :=
  map_zpow (commLeftHom hG b) a n

lemma comm_zpow_right {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b : G) (n : ℤ) :
    ⁅a, b ^ n⁆ = ⁅a, b⁆ ^ n :=
  map_zpow (commRightHom hG a) b n

lemma comm_inv_left {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b : G) :
    ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ :=
  map_inv (commLeftHom hG b) a

lemma comm_inv_right {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b : G) :
    ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ :=
  map_inv (commRightHom hG a) b

lemma comm_inv_inv {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b : G) :
    ⁅a⁻¹, b⁻¹⁆ = ⁅a, b⁆ := by
  rw [comm_inv_left hG, comm_inv_right hG, inv_inv]

lemma comm_center_left {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G) (b : G) :
    ⁅z, b⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (center_commute hz b)

lemma comm_center_right {G : Type*} [Group G] (a : G) {z : G} (hz : z ∈ Subgroup.center G) :
    ⁅a, z⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (center_commute hz a).symm

lemma zpow_mul_comm_commutator {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    (a b : G) (n : ℤ) :
    a ^ n * b = b * a ^ n * ⁅a, b⁆ ^ n := by
  rw [mul_comm_commutator hG (a ^ n) b, comm_zpow_left hG]

lemma conj_zpow_eq {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (c w : G) (n : ℤ) :
    c * w ^ n * c⁻¹ = ⁅c, w⁆ ^ n * w ^ n := by
  calc c * w ^ n * c⁻¹ = (c * w ^ n * c⁻¹ * (w ^ n)⁻¹) * w ^ n := by group
    _ = ⁅c, w ^ n⁆ * w ^ n := rfl
    _ = ⁅c, w⁆ ^ n * w ^ n := by rw [comm_zpow_right hG]

/-- Power-of-product identity `a^n * b^n = ⁅a, b⁆^{binom2 n} * (a * b)^n` in a `2`-step group. -/
lemma zpow_mul_zpow {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b : G) (n : ℤ) :
    a ^ n * b ^ n = ⁅a, b⁆ ^ (binom2 n) * (a * b) ^ n := by
  have hstep : ∀ m : ℤ,
      (a ^ (m + 1) * b ^ (m + 1) = ⁅a, b⁆ ^ (binom2 (m + 1)) * (a * b) ^ (m + 1)) ↔
      (a ^ m * b ^ m = ⁅a, b⁆ ^ (binom2 m) * (a * b) ^ m) := by
    intro m
    have hc : Commute (⁅a, b⁆ ^ m) (a ^ m) :=
      ((center_commute (comm_mem_center hG a b) (a ^ m)).zpow_left m)
    have hL : a ^ (m + 1) * b ^ (m + 1) = ⁅a, b⁆ ^ m * (a ^ m * b ^ m) * (a * b) := by
      have habm : a * b ^ m = ⁅a, b⁆ ^ m * b ^ m * a := by
        calc a * b ^ m = b ^ m * a * ⁅a, b ^ m⁆ := mul_comm_commutator hG a (b ^ m)
          _ = b ^ m * a * ⁅a, b⁆ ^ m := by rw [comm_zpow_right hG]
          _ = ⁅a, b⁆ ^ m * (b ^ m * a) :=
            ((center_commute (comm_mem_center hG a b) (b ^ m * a)).zpow_left m).symm.eq
          _ = ⁅a, b⁆ ^ m * b ^ m * a := by group
      calc a ^ (m + 1) * b ^ (m + 1) = a ^ m * a * (b ^ m * b) := by
            rw [zpow_add_one, zpow_add_one]
        _ = a ^ m * (a * b ^ m) * b := by group
        _ = a ^ m * (⁅a, b⁆ ^ m * b ^ m * a) * b := by rw [habm]
        _ = (a ^ m * ⁅a, b⁆ ^ m) * b ^ m * (a * b) := by group
        _ = (⁅a, b⁆ ^ m * a ^ m) * b ^ m * (a * b) := by rw [hc.eq]
        _ = ⁅a, b⁆ ^ m * (a ^ m * b ^ m) * (a * b) := by group
    have hR : ⁅a, b⁆ ^ (binom2 (m + 1)) * (a * b) ^ (m + 1) =
        ⁅a, b⁆ ^ m * (⁅a, b⁆ ^ (binom2 m) * (a * b) ^ m) * (a * b) := by
      rw [binom2_add_one, add_comm (binom2 m) m, zpow_add, zpow_add_one]
      group
    rw [hL, hR]
    constructor
    · intro h
      exact mul_left_cancel (mul_right_cancel h)
    · intro h
      rw [h]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => exact (hstep ↑k).mpr ih
  | pred k ih => exact (hstep (-(↑k : ℤ) - 1)).mp (by simpa [sub_add_cancel] using ih)

lemma pair_mul_inv_u_z2 {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G) (a b c : G) :
    (a * b⁻¹) * (c * b⁻¹)⁻¹ = a * c⁻¹ ∧
    (⁅a, b⁆)⁻¹ * ((⁅c, b⁆)⁻¹)⁻¹ * ⁅a * b⁻¹, (c * b⁻¹)⁻¹⁆ = (⁅a, c⁆)⁻¹ := by
  refine ⟨by group, ?_⟩
  have hinv_cb : ((⁅c, b⁆)⁻¹)⁻¹ = (⁅b, c⁆)⁻¹ := by
    rw [inv_inv, ← commutatorElement_inv]
  have hcomm_prod : ⁅a * b⁻¹, (c * b⁻¹)⁻¹⁆ = ⁅a, b⁆ * (⁅a, c⁆)⁻¹ * ⁅b, c⁆ := by
    have heq : (c * b⁻¹)⁻¹ = b * c⁻¹ := by group
    rw [heq, comm_mul_left hG, comm_mul_right hG, comm_mul_right hG,
      comm_inv_right hG a c, comm_inv_left hG b b, comm_inv_inv hG b c,
      commutatorElement_self, inv_one, one_mul]
  rw [hinv_cb, hcomm_prod]
  have hc1 := center_commute (comm_mem_center hG a b) (⁅b, c⁆)⁻¹
  have hc2 := center_commute (Subgroup.inv_mem _ (comm_mem_center hG a c)) ⁅b, c⁆
  calc (⁅a, b⁆)⁻¹ * (⁅b, c⁆)⁻¹ * (⁅a, b⁆ * (⁅a, c⁆)⁻¹ * ⁅b, c⁆)
      = (⁅a, b⁆)⁻¹ * ((⁅b, c⁆)⁻¹ * ⁅a, b⁆) * ((⁅a, c⁆)⁻¹ * ⁅b, c⁆) := by group
    _ = (⁅a, b⁆)⁻¹ * (⁅a, b⁆ * (⁅b, c⁆)⁻¹) * (⁅b, c⁆ * (⁅a, c⁆)⁻¹) := by
        rw [hc1.symm.eq, hc2.eq]
    _ = (⁅a, c⁆)⁻¹ := by group

/-! ### Ordered finite products and central polynomial helpers -/

abbrev allProd {G : Type*} [Group G] {n : ℕ} (f : Fin n → G) : G :=
  orderedBitProd f (fun _ => true)

@[simp] lemma allProd_zero {G : Type*} [Group G] (f : Fin 0 → G) :
    allProd f = 1 := rfl

lemma allProd_succ {G : Type*} [Group G] {n : ℕ} (f : Fin (n + 1) → G) :
    allProd f = allProd (fun i : Fin n => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩ := by
  simp [allProd, orderedBitProd]

lemma allProd_congr {G : Type*} [Group G] {n : ℕ} {f g : Fin n → G} (h : ∀ i, f i = g i) :
    allProd f = allProd g := by
  congr 1; exact funext h

lemma allProd_one {G : Type*} [Group G] {n : ℕ} (f : Fin n → G) (hf : ∀ i, f i = 1) :
    allProd f = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allProd_succ, ih _ (fun i => hf i.castSucc), hf _, mul_one]

lemma allProd_single {G : Type*} [Group G] {n : ℕ} (r : Fin n) (f : Fin n → G)
    (hf : ∀ i, i ≠ r → f i = 1) :
    allProd f = f r := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    rw [allProd_succ]
    by_cases hr : r = ⟨n, Nat.lt_succ_self n⟩
    · subst hr
      rw [allProd_one _ (fun i => hf i.castSucc (by intro h; exact (Fin.castSucc_lt_last i).ne h)),
        one_mul]
    · have hlt : r.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2) (fun h => hr (Fin.ext h))
      let r' : Fin n := ⟨r.1, hlt⟩
      have hr' : r'.castSucc = r := Fin.ext rfl
      rw [ih r' _ (fun i hi => hf i.castSucc (fun h => hi (Fin.castSucc_injective n (h.trans hr'.symm)))),
        hf ⟨n, Nat.lt_succ_self n⟩ (Ne.symm hr), mul_one, hr']

lemma allProd_mem_center {G : Type*} [Group G] {n : ℕ} (f : Fin n → G)
    (hf : ∀ i, f i ∈ Subgroup.center G) :
    allProd f ∈ Subgroup.center G := by
  induction n with
  | zero => exact Subgroup.one_mem _
  | succ n ih =>
    rw [allProd_succ]
    exact Subgroup.mul_mem _ (ih _ (fun i => hf i.castSucc)) (hf _)

lemma allProd_mul_center {G : Type*} [Group G] {n : ℕ} (f₁ f₂ : Fin n → G)
    (hf₁ : ∀ i, f₁ i ∈ Subgroup.center G) (hf₂ : ∀ i, f₂ i ∈ Subgroup.center G) :
    allProd (fun i => f₁ i * f₂ i) = allProd f₁ * allProd f₂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allProd_succ, allProd_succ, allProd_succ,
      ih _ _ (fun i => hf₁ i.castSucc) (fun i => hf₂ i.castSucc)]
    have hc : Commute (allProd (fun i : Fin n => f₂ i.castSucc)) (f₁ ⟨n, Nat.lt_succ_self n⟩) :=
      center_commute (allProd_mem_center _ (fun i => hf₂ i.castSucc)) _
    calc (allProd (fun i : Fin n => f₁ i.castSucc) * allProd (fun i : Fin n => f₂ i.castSucc)) *
          (f₁ ⟨n, Nat.lt_succ_self n⟩ * f₂ ⟨n, Nat.lt_succ_self n⟩)
        = allProd (fun i : Fin n => f₁ i.castSucc) *
            (allProd (fun i : Fin n => f₂ i.castSucc) * f₁ ⟨n, Nat.lt_succ_self n⟩) *
            f₂ ⟨n, Nat.lt_succ_self n⟩ := by group
      _ = allProd (fun i : Fin n => f₁ i.castSucc) *
            (f₁ ⟨n, Nat.lt_succ_self n⟩ * allProd (fun i : Fin n => f₂ i.castSucc)) *
            f₂ ⟨n, Nat.lt_succ_self n⟩ := by rw [hc.eq]
      _ = (allProd (fun i : Fin n => f₁ i.castSucc) * f₁ ⟨n, Nat.lt_succ_self n⟩) *
            (allProd (fun i : Fin n => f₂ i.castSucc) * f₂ ⟨n, Nat.lt_succ_self n⟩) := by group

lemma allProd_inv_center {G : Type*} [Group G] {n : ℕ} (f : Fin n → G)
    (hf : ∀ i, f i ∈ Subgroup.center G) :
    (allProd f)⁻¹ = allProd (fun i => (f i)⁻¹) := by
  apply mul_left_cancel (a := allProd f)
  rw [mul_inv_cancel, ← allProd_mul_center f (fun i => (f i)⁻¹) hf
    (fun i => Subgroup.inv_mem _ (hf i))]
  symm
  exact allProd_one _ (fun i => mul_inv_cancel (f i))

lemma allProd_zpow_center {G : Type*} [Group G] {n : ℕ} (f : Fin n → G)
    (hf : ∀ i, f i ∈ Subgroup.center G) (a : ℤ) :
    (allProd f) ^ a = allProd (fun i => (f i) ^ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allProd_succ, allProd_succ, ← ih _ (fun i => hf i.castSucc)]
    exact (center_commute (allProd_mem_center _ (fun i => hf i.castSucc)) _).mul_zpow a

def appendFin {α : Type*} {n₁ n₂ : ℕ} (f₁ : Fin n₁ → α) (f₂ : Fin n₂ → α) :
    Fin (n₁ + n₂) → α :=
  fun r => if h : r.1 < n₁ then f₁ ⟨r.1, h⟩ else f₂ ⟨r.1 - n₁, by omega⟩

lemma allProd_append {G : Type*} [Group G] {n₁ n₂ : ℕ} (f₁ : Fin n₁ → G) (f₂ : Fin n₂ → G) :
    allProd (appendFin f₁ f₂) = allProd f₁ * allProd f₂ := by
  induction n₂ with
  | zero =>
    rw [allProd_zero, mul_one]
    exact allProd_congr fun i => by simp [appendFin]
  | succ n₂ ih =>
    rw [allProd_succ, allProd_succ, ← mul_assoc, ← ih (fun i => f₂ i.castSucc)]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply allProd_congr
      intro i
      simp only [appendFin, Fin.val_castSucc]
      split_ifs <;> rfl
    · dsimp only [appendFin]
      split_ifs with h
      · have h' : n₁ + n₂ < n₁ := h
        omega
      · congr 1; apply Fin.ext; change n₁ + n₂ - n₁ = n₂; omega

lemma allProd_inv_rev {G : Type*} [Group G] {n : ℕ} (f : Fin n → G) :
    (allProd f)⁻¹ = allProd (fun i : Fin n => (f ⟨n - 1 - i.1, by omega⟩)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allProd_succ, mul_inv_rev, ih]
    have h1 : (f ⟨n, Nat.lt_succ_self n⟩)⁻¹ =
        allProd (fun _ : Fin 1 => (f ⟨n, Nat.lt_succ_self n⟩)⁻¹) := by
      rw [allProd_succ, allProd_zero, one_mul]
    rw [h1, ← allProd_append]
    have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (g₁ : Fin m₁ → G) (g₂ : Fin m₂ → G),
        (∀ i : Fin m₁, g₁ i = g₂ ⟨i.1, by omega⟩) → allProd g₁ = allProd g₂ := by
      intro m₁ m₂ hm g₁ g₂ hg
      subst hm
      exact allProd_congr hg
    apply hcast (by omega)
    intro i
    simp only [appendFin]
    split_ifs with hi
    · congr 2; apply Fin.ext; dsimp; omega
    · congr 2; apply Fin.ext; dsimp; omega

lemma comm_allProd_left {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {n : ℕ} (f : Fin n → G) (y : G) :
    ⁅allProd f, y⁆ = allProd (fun i => ⁅f i, y⁆) := by
  induction n with
  | zero => simp [commutatorElement_one_left]
  | succ n ih =>
    rw [allProd_succ, allProd_succ, comm_mul_left hG, ih]

/-- Elements of `G` expressible as a finite product of integer powers of `T_0, ..., T_{k-1}`. -/
def IsGenWord {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) (u : G) : Prop :=
  ∃ (m : ℕ) (idx : Fin m → Fin k) (e : Fin m → ℤ),
    u = allProd (fun r => (T (idx r)) ^ (e r))

/-- Central elements expressible as a finite product of integer powers of `[T_i, T_j]`. -/
def IsCentralConst {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) (z : G) : Prop :=
  ∃ (m : ℕ) (idx₁ idx₂ : Fin m → Fin k) (e : Fin m → ℤ),
    z = allProd (fun r => ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (e r))

/-- Maps `(Fin t → ℤ) → G` given by a finite product of `[T_i, T_j]` with homogeneous linear exponents. -/
def IsCentralLin {G : Type*} [Group G] {k t : ℕ} (T : Fin k → G) (f : (Fin t → ℤ) → G) : Prop :=
  ∃ (m : ℕ) (idx₁ idx₂ : Fin m → Fin k) (coeff : Fin m → Fin t → ℤ),
    ∀ h : Fin t → ℤ,
      f h = allProd (fun r => ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (∑ s : Fin t, coeff r s * h s))

lemma IsGenWord.one {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) : IsGenWord T 1 :=
  ⟨0, Fin.elim0, Fin.elim0, rfl⟩

lemma IsGenWord.gen_zpow {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) (i : Fin k) (a : ℤ) :
    IsGenWord T ((T i) ^ a) :=
  ⟨1, fun _ => i, fun _ => a, by rw [allProd_succ, allProd_zero, one_mul]⟩

lemma IsGenWord.mul {G : Type*} [Group G] {k : ℕ} {T : Fin k → G} {u₁ u₂ : G}
    (h₁ : IsGenWord T u₁) (h₂ : IsGenWord T u₂) : IsGenWord T (u₁ * u₂) := by
  rcases h₁ with ⟨m₁, idx₁, e₁, rfl⟩
  rcases h₂ with ⟨m₂, idx₂, e₂, rfl⟩
  refine ⟨m₁ + m₂, appendFin idx₁ idx₂, appendFin e₁ e₂, ?_⟩
  rw [← allProd_append]
  apply allProd_congr
  intro r
  simp only [appendFin]
  split_ifs <;> rfl

lemma IsGenWord.inv {G : Type*} [Group G] {k : ℕ} {T : Fin k → G} {u : G}
    (hu : IsGenWord T u) : IsGenWord T u⁻¹ := by
  rcases hu with ⟨m, idx, e, rfl⟩
  refine ⟨m, fun r => idx ⟨m - 1 - r.1, by omega⟩, fun r => -e ⟨m - 1 - r.1, by omega⟩, ?_⟩
  rw [allProd_inv_rev]
  apply allProd_congr
  intro r
  rw [zpow_neg]

lemma IsCentralConst.one {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) : IsCentralConst T 1 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, rfl⟩

lemma IsCentralConst.comm {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) (i j : Fin k) (a : ℤ) :
    IsCentralConst T (⁅T i, T j⁆ ^ a) :=
  ⟨1, fun _ => i, fun _ => j, fun _ => a, by rw [allProd_succ, allProd_zero, one_mul]⟩

lemma IsCentralConst.mul {G : Type*} [Group G] {k : ℕ} {T : Fin k → G} {z₁ z₂ : G}
    (h₁ : IsCentralConst T z₁) (h₂ : IsCentralConst T z₂) : IsCentralConst T (z₁ * z₂) := by
  rcases h₁ with ⟨m₁, i₁, j₁, e₁, rfl⟩
  rcases h₂ with ⟨m₂, i₂, j₂, e₂, rfl⟩
  refine ⟨m₁ + m₂, appendFin i₁ i₂, appendFin j₁ j₂, appendFin e₁ e₂, ?_⟩
  rw [← allProd_append]
  apply allProd_congr
  intro r
  simp only [appendFin]
  split_ifs <;> rfl

lemma IsCentralConst.inv {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} {T : Fin k → G} {z : G} (hz : IsCentralConst T z) : IsCentralConst T z⁻¹ := by
  rcases hz with ⟨m, i₁, j₁, e, rfl⟩
  refine ⟨m, i₁, j₁, fun r => -e r, ?_⟩
  rw [allProd_inv_center _ (fun r => Subgroup.zpow_mem _ (comm_mem_center hG _ _) _)]
  apply allProd_congr
  intro r
  rw [zpow_neg]

lemma IsCentralConst.zpow {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} {T : Fin k → G} {z : G} (hz : IsCentralConst T z) (a : ℤ) :
    IsCentralConst T (z ^ a) := by
  rcases hz with ⟨m, i₁, j₁, e, rfl⟩
  refine ⟨m, i₁, j₁, fun r => e r * a, ?_⟩
  rw [allProd_zpow_center _ (fun r => Subgroup.zpow_mem _ (comm_mem_center hG _ _) _) a]
  apply allProd_congr
  intro r
  rw [← zpow_mul]

lemma IsCentralConst.comm_genWord {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} {T : Fin k → G} {u₁ u₂ : G} (h₁ : IsGenWord T u₁) (h₂ : IsGenWord T u₂) :
    IsCentralConst T ⁅u₁, u₂⁆ := by
  rcases h₁ with ⟨m₁, idx₁, e₁, rfl⟩
  induction m₁ with
  | zero =>
    rw [allProd_zero, commutatorElement_one_left]
    exact IsCentralConst.one T
  | succ m₁ ih =>
    rw [allProd_succ, comm_mul_left hG, comm_zpow_left hG]
    refine (ih (fun i => idx₁ i.castSucc) (fun i => e₁ i.castSucc)).mul ?_
    refine IsCentralConst.zpow hG ?_ _
    rcases h₂ with ⟨m₂, idx₂, e₂, rfl⟩
    have hinv : ⁅T (idx₁ ⟨m₁, Nat.lt_succ_self m₁⟩), allProd fun r => T (idx₂ r) ^ e₂ r⁆ =
        (⁅allProd fun r => T (idx₂ r) ^ e₂ r, T (idx₁ ⟨m₁, Nat.lt_succ_self m₁⟩)⁆)⁻¹ := by
      rw [commutatorElement_inv]
    rw [hinv, comm_allProd_left hG]
    refine IsCentralConst.inv hG ⟨m₂, idx₂, fun _ => idx₁ ⟨m₁, Nat.lt_succ_self m₁⟩, e₂, ?_⟩
    apply allProd_congr
    intro r
    rw [comm_zpow_left hG]

lemma IsCentralLin.one {G : Type*} [Group G] {k t : ℕ} (T : Fin k → G) :
    IsCentralLin T (fun _ : Fin t → ℤ => (1 : G)) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => rfl⟩

lemma IsCentralLin.mul {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    {f₁ f₂ : (Fin t → ℤ) → G} (h₁ : IsCentralLin T f₁) (h₂ : IsCentralLin T f₂) :
    IsCentralLin T (fun h => f₁ h * f₂ h) := by
  rcases h₁ with ⟨m₁, i₁, j₁, c₁, hf₁⟩
  rcases h₂ with ⟨m₂, i₂, j₂, c₂, hf₂⟩
  refine ⟨m₁ + m₂, appendFin i₁ i₂, appendFin j₁ j₂, appendFin c₁ c₂, fun h => ?_⟩
  dsimp only
  rw [hf₁ h, hf₂ h, ← allProd_append]
  apply allProd_congr
  intro r
  simp only [appendFin]
  split_ifs <;> rfl

lemma IsCentralLin.inv {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} {f : (Fin t → ℤ) → G} (hf : IsCentralLin T f) :
    IsCentralLin T (fun h => (f h)⁻¹) := by
  rcases hf with ⟨m, i₁, j₁, c, hf⟩
  refine ⟨m, i₁, j₁, fun r s => -c r s, fun h => ?_⟩
  dsimp only
  rw [hf h, allProd_inv_center _ (fun r => Subgroup.zpow_mem _ (comm_mem_center hG _ _) _)]
  apply allProd_congr
  intro r
  rw [← zpow_neg]
  congr 1
  simp [neg_mul, Finset.sum_neg_distrib]

lemma IsCentralLin.zpow_const {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} {f : (Fin t → ℤ) → G} (hf : IsCentralLin T f) (a : ℤ) :
    IsCentralLin T (fun h => (f h) ^ a) := by
  rcases hf with ⟨m, i₁, j₁, c, hf⟩
  refine ⟨m, i₁, j₁, fun r s => a * c r s, fun h => ?_⟩
  dsimp only
  rw [hf h, allProd_zpow_center _ (fun r => Subgroup.zpow_mem _ (comm_mem_center hG _ _) _) a]
  apply allProd_congr
  intro r
  rw [← zpow_mul]
  congr 1
  rw [mul_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma IsCentralLin.extend_castSucc {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    {f : (Fin t → ℤ) → G} (hf : IsCentralLin T f) :
    IsCentralLin T (fun h : Fin (t + 1) → ℤ => f (fun s => h s.castSucc)) := by
  rcases hf with ⟨m, i₁, j₁, c, hf⟩
  refine ⟨m, i₁, j₁, fun r s => if hs : s.1 < t then c r ⟨s.1, hs⟩ else 0, fun h => ?_⟩
  dsimp only
  rw [hf (fun s => h s.castSucc)]
  apply allProd_congr
  intro r
  congr 1
  rw [Fin.sum_univ_castSucc]
  split_ifs with hlast
  · exact absurd hlast (Nat.lt_irrefl t)
  · rw [zero_mul, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rfl
    · exact absurd s.2 hs

lemma IsCentralLin.of_centralConst_last {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} {z : G} (hz : IsCentralConst T z) :
    IsCentralLin T (fun h : Fin (t + 1) → ℤ => z ^ (h (Fin.last t))) := by
  rcases hz with ⟨m, i₁, j₁, e, rfl⟩
  refine ⟨m, i₁, j₁, fun r s => if s = Fin.last t then e r else 0, fun h => ?_⟩
  dsimp only
  rw [allProd_zpow_center _ (fun r => Subgroup.zpow_mem _ (comm_mem_center hG _ _) _) (h (Fin.last t))]
  apply allProd_congr
  intro r
  rw [← zpow_mul]
  congr 1
  simp [ite_mul]

lemma IsCentralLin.comm_genWord_left {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} {u : G} (hu : IsGenWord T u)
    {c : (Fin t → ℤ) → G} (hc : ∀ i : Fin k, IsCentralLin T (fun h => ⁅T i, c h⁆)) :
    IsCentralLin T (fun h => ⁅u, c h⁆) := by
  rcases hu with ⟨m, idx, e, rfl⟩
  induction m with
  | zero =>
    simpa [commutatorElement_one_left] using IsCentralLin.one T
  | succ m ih =>
    have hEq : (fun h => ⁅allProd (fun r : Fin (m + 1) => T (idx r) ^ e r), c h⁆) =
        (fun h => ⁅allProd (fun r : Fin m => T (idx r.castSucc) ^ e r.castSucc), c h⁆ *
          (⁅T (idx ⟨m, Nat.lt_succ_self m⟩), c h⁆) ^ (e ⟨m, Nat.lt_succ_self m⟩)) := by
      funext h
      rw [allProd_succ, comm_mul_left hG, comm_zpow_left hG]
    rw [hEq]
    exact (ih (fun r => idx r.castSucc) (fun r => e r.castSucc)).mul
      ((hc _).zpow_const hG _)

lemma mvPoly_totalDegree_finset_sum {σ R : Type*} [CommSemiring R] {ι : Type*}
    (S : Finset ι) (g : ι → MvPolynomial σ R) (B : ℕ)
    (hB : ∀ s ∈ S, (g s).totalDegree ≤ B) :
    (∑ s ∈ S, g s).totalDegree ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact hB a (Finset.mem_insert_self a S)
    · exact ih (fun s hs => hB s (Finset.mem_insert_of_mem hs))

/-- Raising an `IsCentralLin T` map (embedded into `Fin p → ℤ`) to `h coordIdx` gives
an `IsCentralPolyDegLe2 T` map. -/
lemma IsCentralLin.to_isCentralPolyDegLe2 {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t p : ℕ} {T : Fin k → G} {f : (Fin t → ℤ) → G} (hf : IsCentralLin T f)
    (emb : Fin t → Fin p) (coordIdx : Fin p) :
    IsCentralPolyDegLe2 T (fun h : Fin p → ℤ => (f (fun s => h (emb s))) ^ (h coordIdx)) := by
  rcases hf with ⟨m, i₁, j₁, c, hf⟩
  let P : Fin m → MvPolynomial (Fin p) ℚ := fun r =>
    (∑ s : Fin t, MvPolynomial.C (c r s : ℚ) * MvPolynomial.X (emb s)) *
      MvPolynomial.X coordIdx
  let val : Fin m → (Fin p → ℤ) → ℤ := fun r h =>
    (∑ s : Fin t, c r s * h (emb s)) * h coordIdx
  refine ⟨m, i₁, j₁, P, val, ?_, ?_, ?_⟩
  · intro r
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hsum : (∑ s : Fin t, MvPolynomial.C (c r s : ℚ) * MvPolynomial.X (emb s)).totalDegree ≤ 1 := by
      refine mvPoly_totalDegree_finset_sum Finset.univ _ 1 fun s _ => ?_
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    have hX : (MvPolynomial.X coordIdx : MvPolynomial (Fin p) ℚ).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    omega
  · intro r h
    simp [P, val, map_sum, map_mul, Int.cast_mul, Int.cast_sum]
  · intro h
    dsimp only
    rw [hf (fun s => h (emb s)),
      allProd_zpow_center _ (fun r => Subgroup.zpow_mem _ (comm_mem_center hG _ _) _) (h coordIdx)]
    apply allProd_congr
    intro r
    rw [← zpow_mul]

/-! ### Central linear homomorphisms `ℤ^{M₁+1} → Z(G)` for Stage 2 -/

def evalCentralForm {G : Type*} [Group G] {n : ℕ} (g : Fin n → G) (d : Fin n → ℤ)
    (u : Fin n → ℤ) : G :=
  allProd (fun r => (g r) ^ (d r * u r))

lemma evalCentralForm_mem_center {G : Type*} [Group G] {n : ℕ} (g : Fin n → G)
    (hg : ∀ r, g r ∈ Subgroup.center G) (d u : Fin n → ℤ) :
    evalCentralForm g d u ∈ Subgroup.center G :=
  allProd_mem_center _ (fun r => Subgroup.zpow_mem _ (hg r) _)

lemma evalCentralForm_zero {G : Type*} [Group G] {n : ℕ} (g : Fin n → G) (d : Fin n → ℤ) :
    evalCentralForm g d 0 = 1 :=
  allProd_one _ (fun r => by simp)

lemma evalCentralForm_add {G : Type*} [Group G] {n : ℕ} (g : Fin n → G)
    (hg : ∀ r, g r ∈ Subgroup.center G) (d u v : Fin n → ℤ) :
    evalCentralForm g d (u + v) = evalCentralForm g d u * evalCentralForm g d v := by
  unfold evalCentralForm
  rw [← allProd_mul_center _ _
    (fun r => Subgroup.zpow_mem _ (hg r) _)
    (fun r => Subgroup.zpow_mem _ (hg r) _)]
  apply allProd_congr
  intro r
  change (g r) ^ (d r * (u r + v r)) = _
  rw [mul_add, zpow_add]

lemma evalCentralForm_sub_coeff {G : Type*} [Group G] {n : ℕ} (g : Fin n → G)
    (hg : ∀ r, g r ∈ Subgroup.center G) (d₁ d₂ u : Fin n → ℤ) :
    evalCentralForm g (fun r => d₁ r - d₂ r) u =
      evalCentralForm g d₁ u * (evalCentralForm g d₂ u)⁻¹ := by
  unfold evalCentralForm
  rw [allProd_inv_center _ (fun r => Subgroup.zpow_mem _ (hg r) _),
    ← allProd_mul_center _ _
      (fun r => Subgroup.zpow_mem _ (hg r) _)
      (fun r => Subgroup.inv_mem _ (Subgroup.zpow_mem _ (hg r) _))]
  apply allProd_congr
  intro r
  rw [sub_mul, zpow_sub]

lemma evalCentralForm_single {G : Type*} [Group G] {n : ℕ} (g : Fin n → G)
    (d : Fin n → ℤ) (r₀ : Fin n) (a : ℤ) :
    evalCentralForm g d (Pi.single r₀ a) = (g r₀) ^ (d r₀ * a) := by
  unfold evalCentralForm
  rw [allProd_single r₀ _ (fun i hi => by simp [Pi.single_eq_of_ne hi])]
  simp

def centralFormAddChar {G : Type*} [Group G] {n : ℕ} (g : Fin n → G)
    (hg : ∀ r, g r ∈ Subgroup.center G) (d : Fin n → ℤ) : AddChar (Fin n → ℤ) G where
  toFun := evalCentralForm g d
  map_zero_eq_one' := evalCentralForm_zero g d
  map_add_eq_mul' := evalCentralForm_add g hg d

def centralFormMultHom {G : Type*} [Group G] {n : ℕ} (g : Fin n → G)
    (hg : ∀ r, g r ∈ Subgroup.center G) (d : Fin n → ℤ) :
    Multiplicative (Fin n → ℤ) →* G :=
  (centralFormAddChar g hg d).toMonoidHom

/-! ## Section 2: Symbolic polynomial family `𝒫_2(G)` and Stage 1 PET recursion -/

/-- Symbolic sequence `q(n, h) = z0(h) * z1(h)^n * z2^{binom2 n} * c(h) * u^n` in `𝒫_2(G)`. -/
structure SymPoly {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) (t : ℕ) where
  z0 : (Fin t → ℤ) → G
  z1 : (Fin t → ℤ) → G
  z2 : G
  c : (Fin t → ℤ) → G
  u : G
  hz0_center : ∀ h, z0 h ∈ Subgroup.center G
  hz1_center : ∀ h, z1 h ∈ Subgroup.center G
  hz2_center : z2 ∈ Subgroup.center G
  hz0_zero : z0 0 = 1
  hz1_zero : z1 0 = 1
  hc_zero : c 0 = 1
  hu_word : IsGenWord T u
  hz2_const : IsCentralConst T z2
  hz1_lin : IsCentralLin T z1
  hc_comm_lin : ∀ i : Fin k, IsCentralLin T (fun h => ⁅T i, c h⁆)

namespace SymPoly

def eval {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G} (q : SymPoly T t)
    (n : ℤ) (h : Fin t → ℤ) : G :=
  q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n) * q.c h * q.u ^ n

lemma eval_zero_shift {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G} (q : SymPoly T t)
    (n : ℤ) :
    q.eval n 0 = q.z2 ^ (binom2 n) * q.u ^ n := by
  simp [eval, q.hz0_zero, q.hz1_zero, q.hc_zero]

/-- Initial sequence `(T m)^n * (T m₀)^{-n}` at `t = 0`. -/
def initPair {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (T : Fin k → G) (m m₀ : Fin k) : SymPoly T 0 where
  z0 := fun _ => 1
  z1 := fun _ => 1
  z2 := (⁅T m, T m₀⁆)⁻¹
  c := fun _ => 1
  u := T m * (T m₀)⁻¹
  hz0_center := fun _ => Subgroup.one_mem _
  hz1_center := fun _ => Subgroup.one_mem _
  hz2_center := Subgroup.inv_mem _ (comm_mem_center hG _ _)
  hz0_zero := rfl
  hz1_zero := rfl
  hc_zero := rfl
  hu_word := by
    have h1 : T m = (T m) ^ (1 : ℤ) := (zpow_one _).symm
    have h2 : (T m₀)⁻¹ = (T m₀) ^ (-1 : ℤ) := (zpow_neg_one _).symm
    rw [h1, h2]
    exact (IsGenWord.gen_zpow T m 1).mul (IsGenWord.gen_zpow T m₀ (-1))
  hz2_const := by
    have h : (⁅T m, T m₀⁆)⁻¹ = ⁅T m, T m₀⁆ ^ (-1 : ℤ) := (zpow_neg_one _).symm
    rw [h]
    exact IsCentralConst.comm T m m₀ (-1)
  hz1_lin := IsCentralLin.one T
  hc_comm_lin := fun _ => by simpa [commutatorElement_one_right] using IsCentralLin.one T

lemma initPair_eval {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (T : Fin k → G) (m m₀ : Fin k) (n : ℤ) (h : Fin 0 → ℤ) :
    (initPair hG T m m₀).eval n h = (T m) ^ n * (T m₀) ^ (-n) := by
  have hpow : (T m) ^ n * (T m₀) ^ (-n) =
      ((⁅T m, T m₀⁆)⁻¹) ^ (binom2 n) * (T m * (T m₀)⁻¹) ^ n := by
    rw [zpow_neg, ← inv_zpow, zpow_mul_zpow hG (T m) ((T m₀)⁻¹) n, comm_inv_right hG]
  dsimp [initPair, eval]
  rw [one_zpow, mul_one, mul_one, one_mul, ← hpow]

/-- Extend shift vector from `Fin t → ℤ` to `Fin (t + 1) → ℤ` without shifting `n`. -/
def extend {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G} (q : SymPoly T t) :
    SymPoly T (t + 1) where
  z0 h := q.z0 (fun s => h s.castSucc)
  z1 h := q.z1 (fun s => h s.castSucc)
  z2 := q.z2
  c h := q.c (fun s => h s.castSucc)
  u := q.u
  hz0_center _ := q.hz0_center _
  hz1_center _ := q.hz1_center _
  hz2_center := q.hz2_center
  hz0_zero := q.hz0_zero
  hz1_zero := q.hz1_zero
  hc_zero := q.hc_zero
  hu_word := q.hu_word
  hz2_const := q.hz2_const
  hz1_lin := q.hz1_lin.extend_castSucc
  hc_comm_lin i := (q.hc_comm_lin i).extend_castSucc

lemma extend_eval {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G} (q : SymPoly T t)
    (n : ℤ) (h : Fin (t + 1) → ℤ) :
    q.extend.eval n h = q.eval n (fun s => h s.castSucc) := rfl

/-- Shift `n ↦ n + h (Fin.last t)` while extending shift vector to `Fin (t + 1) → ℤ`. -/
def shiftLast {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (q : SymPoly T t) : SymPoly T (t + 1) where
  z0 h := q.z0 (fun s => h s.castSucc) *
    (q.z1 (fun s => h s.castSucc)) ^ (h (Fin.last t)) *
    q.z2 ^ (binom2 (h (Fin.last t)))
  z1 h := q.z1 (fun s => h s.castSucc) * q.z2 ^ (h (Fin.last t))
  z2 := q.z2
  c h := q.c (fun s => h s.castSucc) * q.u ^ (h (Fin.last t))
  u := q.u
  hz0_center _ := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (q.hz0_center _) (Subgroup.zpow_mem _ (q.hz1_center _) _))
    (Subgroup.zpow_mem _ q.hz2_center _)
  hz1_center _ := Subgroup.mul_mem _ (q.hz1_center _) (Subgroup.zpow_mem _ q.hz2_center _)
  hz2_center := q.hz2_center
  hz0_zero := by
    change q.z0 0 * (q.z1 0) ^ (0 : ℤ) * q.z2 ^ (binom2 0) = 1
    simp [q.hz0_zero]
  hz1_zero := by
    change q.z1 0 * q.z2 ^ (0 : ℤ) = 1
    simp [q.hz1_zero]
  hc_zero := by
    change q.c 0 * q.u ^ (0 : ℤ) = 1
    simp [q.hc_zero]
  hu_word := q.hu_word
  hz2_const := q.hz2_const
  hz1_lin := q.hz1_lin.extend_castSucc.mul (IsCentralLin.of_centralConst_last hG q.hz2_const)
  hc_comm_lin i := by
    have hEq : (fun h : Fin (t + 1) → ℤ => ⁅T i, q.c (fun s => h s.castSucc) * q.u ^ (h (Fin.last t))⁆) =
        (fun h : Fin (t + 1) → ℤ => ⁅T i, q.c (fun s => h s.castSucc)⁆ *
          (⁅T i, q.u⁆) ^ (h (Fin.last t))) := by
      funext h
      rw [comm_mul_right hG, comm_zpow_right hG]
    rw [hEq]
    have hTi : IsGenWord T (T i) := by
      simpa using IsGenWord.gen_zpow T i 1
    exact (q.hc_comm_lin i).extend_castSucc.mul
      (IsCentralLin.of_centralConst_last hG (IsCentralConst.comm_genWord hG hTi q.hu_word))

lemma shiftLast_eval {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (q : SymPoly T t) (n : ℤ) (h : Fin (t + 1) → ℤ) :
    (q.shiftLast hG).eval n h = q.eval (n + h (Fin.last t)) (fun s => h s.castSucc) := by
  let h0 : Fin t → ℤ := fun s => h s.castSucc
  let hl : ℤ := h (Fin.last t)
  change (q.z0 h0 * (q.z1 h0) ^ hl * q.z2 ^ (binom2 hl)) *
      (q.z1 h0 * q.z2 ^ hl) ^ n * q.z2 ^ (binom2 n) * (q.c h0 * q.u ^ hl) * q.u ^ n =
    q.z0 h0 * (q.z1 h0) ^ (n + hl) * q.z2 ^ (binom2 (n + hl)) * q.c h0 * q.u ^ (n + hl)
  have hz1_comm : Commute (q.z1 h0) (q.z2 ^ hl) :=
    center_commute (q.hz1_center h0) _
  rw [hz1_comm.mul_zpow n, ← zpow_mul, mul_comm hl n]
  rw [binom2_add n hl, zpow_add (q.z1 h0) n hl, zpow_add q.z2 (binom2 n + n * hl) (binom2 hl),
    zpow_add q.z2 (binom2 n) (n * hl), add_comm n hl, zpow_add q.u hl n]
  have hc1 := center_commute (Subgroup.zpow_mem _ (q.hz1_center h0) hl) ((q.z1 h0) ^ n)
  have hc2 := center_commute (Subgroup.zpow_mem _ q.hz2_center (binom2 hl))
    ((q.z1 h0) ^ n * q.z2 ^ (n * hl) * q.z2 ^ (binom2 n))
  have hc3 := center_commute (Subgroup.zpow_mem _ q.hz2_center (n * hl)) (q.z2 ^ (binom2 n))
  calc (q.z0 h0 * (q.z1 h0) ^ hl * q.z2 ^ (binom2 hl)) *
        ((q.z1 h0) ^ n * q.z2 ^ (n * hl)) * q.z2 ^ (binom2 n) * (q.c h0 * q.u ^ hl) * q.u ^ n
      = q.z0 h0 * (q.z1 h0) ^ hl *
          (q.z2 ^ (binom2 hl) * ((q.z1 h0) ^ n * q.z2 ^ (n * hl) * q.z2 ^ (binom2 n))) *
          q.c h0 * (q.u ^ hl * q.u ^ n) := by group
    _ = q.z0 h0 * (q.z1 h0) ^ hl *
          (((q.z1 h0) ^ n * q.z2 ^ (n * hl) * q.z2 ^ (binom2 n)) * q.z2 ^ (binom2 hl)) *
          q.c h0 * (q.u ^ hl * q.u ^ n) := by rw [hc2.eq]
    _ = q.z0 h0 * ((q.z1 h0) ^ hl * (q.z1 h0) ^ n) *
          (q.z2 ^ (n * hl) * q.z2 ^ (binom2 n)) * q.z2 ^ (binom2 hl) *
          q.c h0 * (q.u ^ hl * q.u ^ n) := by group
    _ = q.z0 h0 * ((q.z1 h0) ^ n * (q.z1 h0) ^ hl) *
          (q.z2 ^ (binom2 n) * q.z2 ^ (n * hl)) * q.z2 ^ (binom2 hl) *
          q.c h0 * (q.u ^ hl * q.u ^ n) := by rw [hc1.eq, hc3.eq]
    _ = q.z0 h0 * ((q.z1 h0) ^ n * (q.z1 h0) ^ hl) *
          (q.z2 ^ (binom2 n) * q.z2 ^ (n * hl) * q.z2 ^ (binom2 hl)) *
          q.c h0 * (q.u ^ hl * q.u ^ n) := by group

/-- Pointwise inverse of a symbolic sequence in `𝒫_2(G)`. -/
def inv {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (r : SymPoly T t) : SymPoly T t where
  z0 h := (r.z0 h)⁻¹
  z1 h := (r.z1 h)⁻¹ * ⁅r.u, r.c h⁆
  z2 := r.z2⁻¹
  c h := (r.c h)⁻¹
  u := r.u⁻¹
  hz0_center h := Subgroup.inv_mem _ (r.hz0_center h)
  hz1_center h := Subgroup.mul_mem _ (Subgroup.inv_mem _ (r.hz1_center h))
    (comm_mem_center hG _ _)
  hz2_center := Subgroup.inv_mem _ r.hz2_center
  hz0_zero := by simp [r.hz0_zero]
  hz1_zero := by simp [r.hz1_zero, r.hc_zero, commutatorElement_one_right]
  hc_zero := by simp [r.hc_zero]
  hu_word := r.hu_word.inv
  hz2_const := r.hz2_const.inv hG
  hz1_lin := (r.hz1_lin.inv hG).mul (IsCentralLin.comm_genWord_left hG r.hu_word r.hc_comm_lin)
  hc_comm_lin i := by
    have hEq : (fun h : Fin t → ℤ => ⁅T i, (r.c h)⁻¹⁆) =
        (fun h : Fin t → ℤ => (⁅T i, r.c h⁆)⁻¹) := by
      funext h; exact comm_inv_right hG (T i) (r.c h)
    rw [hEq]
    exact (r.hc_comm_lin i).inv hG

lemma inv_eval {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (r : SymPoly T t) (n : ℤ) (h : Fin t → ℤ) :
    (r.inv hG).eval n h = (r.eval n h)⁻¹ := by
  let Z : G := r.z0 h * (r.z1 h) ^ n * r.z2 ^ (binom2 n)
  have hZ : Z ∈ Subgroup.center G := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (r.hz0_center h) (Subgroup.zpow_mem _ (r.hz1_center h) n))
    (Subgroup.zpow_mem _ r.hz2_center (binom2 n))
  have hZinv : Z⁻¹ = (r.z0 h)⁻¹ * ((r.z1 h)⁻¹) ^ n * (r.z2⁻¹) ^ (binom2 n) := by
    have hc1 := center_commute (r.hz0_center h) ((r.z1 h) ^ n)
    have hc2 := center_commute
      (Subgroup.mul_mem _ (r.hz0_center h) (Subgroup.zpow_mem _ (r.hz1_center h) n))
      (r.z2 ^ (binom2 n))
    dsimp [Z]
    rw [hc2.eq, hc1.eq, mul_inv_rev, mul_inv_rev, inv_zpow, inv_zpow, mul_assoc]
  have huc : (r.u ^ n)⁻¹ * (r.c h)⁻¹ = ⁅r.u, r.c h⁆ ^ n * (r.c h)⁻¹ * (r.u⁻¹) ^ n := by
    rw [← inv_zpow, zpow_mul_comm_commutator hG (r.u⁻¹) ((r.c h)⁻¹) n, comm_inv_inv hG]
    have hc := center_commute (Subgroup.zpow_mem _ (comm_mem_center hG r.u (r.c h)) n)
      ((r.c h)⁻¹ * (r.u⁻¹) ^ n)
    calc (r.c h)⁻¹ * (r.u⁻¹) ^ n * ⁅r.u, r.c h⁆ ^ n
        = ((r.c h)⁻¹ * (r.u⁻¹) ^ n) * ⁅r.u, r.c h⁆ ^ n := rfl
      _ = ⁅r.u, r.c h⁆ ^ n * ((r.c h)⁻¹ * (r.u⁻¹) ^ n) := hc.symm.eq
      _ = ⁅r.u, r.c h⁆ ^ n * (r.c h)⁻¹ * (r.u⁻¹) ^ n := by group
  have hcomm_z1 : Commute ((r.z1 h)⁻¹) ⁅r.u, r.c h⁆ :=
    center_commute (Subgroup.inv_mem _ (r.hz1_center h)) _
  have hcomm_mid : Commute (⁅r.u, r.c h⁆ ^ n) ((r.z2⁻¹) ^ (binom2 n)) :=
    center_commute (Subgroup.zpow_mem _ (comm_mem_center hG r.u (r.c h)) n) _
  have hZ_pull : Commute (Z⁻¹) ((r.u ^ n)⁻¹ * (r.c h)⁻¹) :=
    center_commute (Subgroup.inv_mem _ hZ) _
  calc (r.inv hG).eval n h
      = (r.z0 h)⁻¹ * ((r.z1 h)⁻¹ * ⁅r.u, r.c h⁆) ^ n * (r.z2⁻¹) ^ (binom2 n) *
          (r.c h)⁻¹ * (r.u⁻¹) ^ n := rfl
    _ = (r.z0 h)⁻¹ * (((r.z1 h)⁻¹) ^ n * ⁅r.u, r.c h⁆ ^ n) * (r.z2⁻¹) ^ (binom2 n) *
          (r.c h)⁻¹ * (r.u⁻¹) ^ n := by rw [hcomm_z1.mul_zpow n]
    _ = (r.z0 h)⁻¹ * ((r.z1 h)⁻¹) ^ n * (⁅r.u, r.c h⁆ ^ n * (r.z2⁻¹) ^ (binom2 n)) *
          (r.c h)⁻¹ * (r.u⁻¹) ^ n := by group
    _ = (r.z0 h)⁻¹ * ((r.z1 h)⁻¹) ^ n * ((r.z2⁻¹) ^ (binom2 n) * ⁅r.u, r.c h⁆ ^ n) *
          (r.c h)⁻¹ * (r.u⁻¹) ^ n := by rw [hcomm_mid.eq]
    _ = ((r.z0 h)⁻¹ * ((r.z1 h)⁻¹) ^ n * (r.z2⁻¹) ^ (binom2 n)) *
          (⁅r.u, r.c h⁆ ^ n * (r.c h)⁻¹ * (r.u⁻¹) ^ n) := by group
    _ = Z⁻¹ * ((r.u ^ n)⁻¹ * (r.c h)⁻¹) := by rw [← hZinv, ← huc]
    _ = ((r.u ^ n)⁻¹ * (r.c h)⁻¹) * Z⁻¹ := hZ_pull.eq
    _ = (Z * r.c h * r.u ^ n)⁻¹ := by group
    _ = (r.eval n h)⁻¹ := rfl

/-- Pointwise product of two symbolic sequences in `𝒫_2(G)`. -/
def mul {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (q r : SymPoly T t) : SymPoly T t where
  z0 h := q.z0 h * r.z0 h
  z1 h := q.z1 h * r.z1 h * ⁅q.u, r.c h⁆
  z2 := q.z2 * r.z2 * ⁅q.u, r.u⁆
  c h := q.c h * r.c h
  u := q.u * r.u
  hz0_center h := Subgroup.mul_mem _ (q.hz0_center h) (r.hz0_center h)
  hz1_center h := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (q.hz1_center h) (r.hz1_center h))
    (comm_mem_center hG _ _)
  hz2_center := Subgroup.mul_mem _ (Subgroup.mul_mem _ q.hz2_center r.hz2_center)
    (comm_mem_center hG _ _)
  hz0_zero := by simp [q.hz0_zero, r.hz0_zero]
  hz1_zero := by simp [q.hz1_zero, r.hz1_zero, r.hc_zero, commutatorElement_one_right]
  hc_zero := by simp [q.hc_zero, r.hc_zero]
  hu_word := q.hu_word.mul r.hu_word
  hz2_const := (q.hz2_const.mul r.hz2_const).mul
    (IsCentralConst.comm_genWord hG q.hu_word r.hu_word)
  hz1_lin := (q.hz1_lin.mul r.hz1_lin).mul
    (IsCentralLin.comm_genWord_left hG q.hu_word r.hc_comm_lin)
  hc_comm_lin i := by
    have hEq : (fun h : Fin t → ℤ => ⁅T i, q.c h * r.c h⁆) =
        (fun h : Fin t → ℤ => ⁅T i, q.c h⁆ * ⁅T i, r.c h⁆) := by
      funext h; exact comm_mul_right hG (T i) (q.c h) (r.c h)
    rw [hEq]
    exact (q.hc_comm_lin i).mul (r.hc_comm_lin i)

lemma mul_eval {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (q r : SymPoly T t) (n : ℤ) (h : Fin t → ℤ) :
    (q.mul hG r).eval n h = q.eval n h * r.eval n h := by
  let Zr : G := r.z0 h * (r.z1 h) ^ n * r.z2 ^ (binom2 n)
  have hZr : Zr ∈ Subgroup.center G := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (r.hz0_center h) (Subgroup.zpow_mem _ (r.hz1_center h) n))
    (Subgroup.zpow_mem _ r.hz2_center (binom2 n))
  have hpull_Zr : Commute (q.c h * q.u ^ n) Zr :=
    (center_commute hZr _).symm
  have huc : q.u ^ n * r.c h = ⁅q.u, r.c h⁆ ^ n * r.c h * q.u ^ n := by
    rw [zpow_mul_comm_commutator hG q.u (r.c h) n]
    have hc := center_commute (Subgroup.zpow_mem _ (comm_mem_center hG q.u (r.c h)) n)
      (r.c h * q.u ^ n)
    calc r.c h * q.u ^ n * ⁅q.u, r.c h⁆ ^ n
        = (r.c h * q.u ^ n) * ⁅q.u, r.c h⁆ ^ n := rfl
      _ = ⁅q.u, r.c h⁆ ^ n * (r.c h * q.u ^ n) := hc.symm.eq
      _ = ⁅q.u, r.c h⁆ ^ n * r.c h * q.u ^ n := by group
  have huu : q.u ^ n * r.u ^ n = ⁅q.u, r.u⁆ ^ (binom2 n) * (q.u * r.u) ^ n :=
    zpow_mul_zpow hG q.u r.u n
  have hz1_mul : (q.z1 h * r.z1 h * ⁅q.u, r.c h⁆) ^ n =
      (q.z1 h) ^ n * (r.z1 h) ^ n * ⁅q.u, r.c h⁆ ^ n := by
    rw [(center_commute (Subgroup.mul_mem _ (q.hz1_center h) (r.hz1_center h)) _).mul_zpow n,
      (center_commute (q.hz1_center h) _).mul_zpow n]
  have hz2_mul : (q.z2 * r.z2 * ⁅q.u, r.u⁆) ^ (binom2 n) =
      q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n) * ⁅q.u, r.u⁆ ^ (binom2 n) := by
    rw [(center_commute (Subgroup.mul_mem _ q.hz2_center r.hz2_center) _).mul_zpow (binom2 n),
      (center_commute q.hz2_center _).mul_zpow (binom2 n)]
  have hc_z2q : Commute (q.z2 ^ (binom2 n)) ((r.z1 h) ^ n) :=
    center_commute (Subgroup.zpow_mem _ q.hz2_center _) _
  have hc_z0r : Commute (r.z0 h) ((q.z1 h) ^ n * q.z2 ^ (binom2 n)) :=
    center_commute (r.hz0_center h) _
  have hc_comm_c : Commute (⁅q.u, r.c h⁆ ^ n)
      (q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n) * ⁅q.u, r.u⁆ ^ (binom2 n) * q.c h) :=
    center_commute (Subgroup.zpow_mem _ (comm_mem_center hG q.u (r.c h)) n) _
  calc (q.mul hG r).eval n h
      = (q.z0 h * r.z0 h) * ((q.z1 h) ^ n * (r.z1 h) ^ n * ⁅q.u, r.c h⁆ ^ n) *
          (q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n) * ⁅q.u, r.u⁆ ^ (binom2 n)) *
          (q.c h * r.c h) * (q.u * r.u) ^ n := by
          dsimp [SymPoly.eval, SymPoly.mul]
          rw [hz1_mul, hz2_mul]
    _ = (q.z0 h * r.z0 h) * ((q.z1 h) ^ n * (r.z1 h) ^ n) *
          (⁅q.u, r.c h⁆ ^ n *
            (q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n) * ⁅q.u, r.u⁆ ^ (binom2 n) * q.c h)) *
          r.c h * (q.u * r.u) ^ n := by group
    _ = (q.z0 h * r.z0 h) * ((q.z1 h) ^ n * (r.z1 h) ^ n) *
          ((q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n) * ⁅q.u, r.u⁆ ^ (binom2 n) * q.c h) *
            ⁅q.u, r.c h⁆ ^ n) *
          r.c h * (q.u * r.u) ^ n := by rw [hc_comm_c.eq]
    _ = q.z0 h * (r.z0 h * ((q.z1 h) ^ n * q.z2 ^ (binom2 n))) *
          ((r.z1 h) ^ n * r.z2 ^ (binom2 n)) *
          (⁅q.u, r.u⁆ ^ (binom2 n) * (q.c h * ⁅q.u, r.c h⁆ ^ n * r.c h)) *
          (q.u * r.u) ^ n := by
          have hmid : (q.z1 h) ^ n * (r.z1 h) ^ n * (q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n)) =
              ((q.z1 h) ^ n * q.z2 ^ (binom2 n)) * ((r.z1 h) ^ n * r.z2 ^ (binom2 n)) := by
            calc (q.z1 h) ^ n * (r.z1 h) ^ n * (q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n))
                = (q.z1 h) ^ n * ((r.z1 h) ^ n * q.z2 ^ (binom2 n)) * r.z2 ^ (binom2 n) := by group
              _ = (q.z1 h) ^ n * (q.z2 ^ (binom2 n) * (r.z1 h) ^ n) * r.z2 ^ (binom2 n) := by
                  rw [hc_z2q.symm.eq]
              _ = ((q.z1 h) ^ n * q.z2 ^ (binom2 n)) * ((r.z1 h) ^ n * r.z2 ^ (binom2 n)) := by group
          calc (q.z0 h * r.z0 h) * ((q.z1 h) ^ n * (r.z1 h) ^ n) *
                ((q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n) * ⁅q.u, r.u⁆ ^ (binom2 n) * q.c h) *
                  ⁅q.u, r.c h⁆ ^ n) * r.c h * (q.u * r.u) ^ n
              = (q.z0 h * r.z0 h) *
                  ((q.z1 h) ^ n * (r.z1 h) ^ n * (q.z2 ^ (binom2 n) * r.z2 ^ (binom2 n))) *
                  (⁅q.u, r.u⁆ ^ (binom2 n) * (q.c h * ⁅q.u, r.c h⁆ ^ n * r.c h)) *
                  (q.u * r.u) ^ n := by group
            _ = (q.z0 h * r.z0 h) *
                  (((q.z1 h) ^ n * q.z2 ^ (binom2 n)) * ((r.z1 h) ^ n * r.z2 ^ (binom2 n))) *
                  (⁅q.u, r.u⁆ ^ (binom2 n) * (q.c h * ⁅q.u, r.c h⁆ ^ n * r.c h)) *
                  (q.u * r.u) ^ n := by rw [hmid]
            _ = q.z0 h * (r.z0 h * ((q.z1 h) ^ n * q.z2 ^ (binom2 n))) *
                  ((r.z1 h) ^ n * r.z2 ^ (binom2 n)) *
                  (⁅q.u, r.u⁆ ^ (binom2 n) * (q.c h * ⁅q.u, r.c h⁆ ^ n * r.c h)) *
                  (q.u * r.u) ^ n := by group
    _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) * Zr *
          (q.c h * (⁅q.u, r.c h⁆ ^ n * r.c h) * (⁅q.u, r.u⁆ ^ (binom2 n) * (q.u * r.u) ^ n)) := by
          rw [hc_z0r.eq]
          have hc_uu' : Commute (⁅q.u, r.u⁆ ^ (binom2 n))
              (q.c h * ⁅q.u, r.c h⁆ ^ n * r.c h) :=
            center_commute (Subgroup.zpow_mem _ (comm_mem_center hG q.u r.u) (binom2 n)) _
          dsimp [Zr]
          calc q.z0 h * ((q.z1 h) ^ n * q.z2 ^ (binom2 n) * r.z0 h) *
                ((r.z1 h) ^ n * r.z2 ^ (binom2 n)) *
                (⁅q.u, r.u⁆ ^ (binom2 n) * (q.c h * ⁅q.u, r.c h⁆ ^ n * r.c h)) *
                (q.u * r.u) ^ n
              = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) *
                  (r.z0 h * (r.z1 h) ^ n * r.z2 ^ (binom2 n)) *
                  ((⁅q.u, r.u⁆ ^ (binom2 n) * (q.c h * ⁅q.u, r.c h⁆ ^ n * r.c h)) *
                    (q.u * r.u) ^ n) := by group
            _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) *
                  (r.z0 h * (r.z1 h) ^ n * r.z2 ^ (binom2 n)) *
                  (((q.c h * ⁅q.u, r.c h⁆ ^ n * r.c h) * ⁅q.u, r.u⁆ ^ (binom2 n)) *
                    (q.u * r.u) ^ n) := by rw [hc_uu'.eq]
            _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) *
                  (r.z0 h * (r.z1 h) ^ n * r.z2 ^ (binom2 n)) *
                  (q.c h * (⁅q.u, r.c h⁆ ^ n * r.c h) *
                    (⁅q.u, r.u⁆ ^ (binom2 n) * (q.u * r.u) ^ n)) := by group
    _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) * Zr *
          (q.c h * (q.u ^ n * r.c h) * r.u ^ n) := by
          rw [← huu]
          have hmid2 : q.c h * (⁅q.u, r.c h⁆ ^ n * r.c h) * (q.u ^ n * r.u ^ n) =
              q.c h * (⁅q.u, r.c h⁆ ^ n * r.c h * q.u ^ n) * r.u ^ n := by group
          rw [hmid2, ← huc]
    _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) *
          (Zr * (q.c h * q.u ^ n)) * r.c h * r.u ^ n := by group
    _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) *
          ((q.c h * q.u ^ n) * Zr) * r.c h * r.u ^ n := by rw [← hpull_Zr.eq]
    _ = q.eval n h * r.eval n h := by
          dsimp [SymPoly.eval, Zr]
          group

/-- Exact shift ratio `q(n + a, h) * q(n, h)⁻¹` (eq. (32)). -/
lemma shift_ratio_eval {G : Type*} [Group G]
    {k t : ℕ} {T : Fin k → G} (q : SymPoly T t) (n a : ℤ) (h : Fin t → ℤ) :
    q.eval (n + a) h * (q.eval n h)⁻¹ =
      q.z2 ^ (n * a) *
        ((q.z1 h) ^ a * q.z2 ^ (binom2 a) * q.c h * q.u ^ a * (q.c h)⁻¹) := by
  let Z0 : G := q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)
  have hZ0 : Z0 ∈ Subgroup.center G := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (q.hz0_center h) (Subgroup.zpow_mem _ (q.hz1_center h) n))
    (Subgroup.zpow_mem _ q.hz2_center (binom2 n))
  let Za : G := q.z2 ^ (n * a) * ((q.z1 h) ^ a * q.z2 ^ (binom2 a))
  have hLHS : q.eval (n + a) h = Z0 * Za * q.c h * q.u ^ a * q.u ^ n := by
    dsimp [SymPoly.eval, Z0, Za]
    rw [zpow_add (q.z1 h) n a, binom2_add n a, zpow_add q.z2, zpow_add q.z2,
      add_comm n a, zpow_add q.u a n]
    have hc1 := center_commute (Subgroup.zpow_mem _ (q.hz1_center h) a) (q.z2 ^ (binom2 n))
    have hc2 := center_commute (Subgroup.zpow_mem _ (q.hz1_center h) a) (q.z2 ^ (n * a))
    calc q.z0 h * ((q.z1 h) ^ n * (q.z1 h) ^ a) *
          (q.z2 ^ (binom2 n) * q.z2 ^ (n * a) * q.z2 ^ (binom2 a)) *
          q.c h * (q.u ^ a * q.u ^ n)
        = q.z0 h * (q.z1 h) ^ n * ((q.z1 h) ^ a * q.z2 ^ (binom2 n)) *
            (q.z2 ^ (n * a) * q.z2 ^ (binom2 a)) * q.c h * q.u ^ a * q.u ^ n := by group
      _ = q.z0 h * (q.z1 h) ^ n * (q.z2 ^ (binom2 n) * (q.z1 h) ^ a) *
            (q.z2 ^ (n * a) * q.z2 ^ (binom2 a)) * q.c h * q.u ^ a * q.u ^ n := by rw [hc1.eq]
      _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) *
            (((q.z1 h) ^ a * q.z2 ^ (n * a)) * q.z2 ^ (binom2 a)) *
            q.c h * q.u ^ a * q.u ^ n := by group
      _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) *
            ((q.z2 ^ (n * a) * (q.z1 h) ^ a) * q.z2 ^ (binom2 a)) *
            q.c h * q.u ^ a * q.u ^ n := by rw [hc2.eq]
      _ = (q.z0 h * (q.z1 h) ^ n * q.z2 ^ (binom2 n)) *
            (q.z2 ^ (n * a) * ((q.z1 h) ^ a * q.z2 ^ (binom2 a))) *
            q.c h * q.u ^ a * q.u ^ n := by group
  have hInv : (q.eval n h)⁻¹ = (q.u ^ n)⁻¹ * (q.c h)⁻¹ * Z0⁻¹ := by
    change (Z0 * q.c h * q.u ^ n)⁻¹ = _
    group
  have hcZ0 : Commute Z0 (Za * q.c h * q.u ^ a * (q.c h)⁻¹) :=
    center_commute hZ0 _
  rw [hLHS, hInv]
  calc (Z0 * Za * q.c h * q.u ^ a * q.u ^ n) * ((q.u ^ n)⁻¹ * (q.c h)⁻¹ * Z0⁻¹)
      = (Z0 * (Za * q.c h * q.u ^ a * (q.c h)⁻¹)) * Z0⁻¹ := by group
    _ = ((Za * q.c h * q.u ^ a * (q.c h)⁻¹) * Z0) * Z0⁻¹ := by rw [hcZ0.eq]
    _ = Za * q.c h * q.u ^ a * (q.c h)⁻¹ := by group
    _ = q.z2 ^ (n * a) *
          ((q.z1 h) ^ a * q.z2 ^ (binom2 a) * q.c h * q.u ^ a * (q.c h)⁻¹) := by
        dsimp [Za]; group

end SymPoly

/-! ### PET weight, classes, priority key, and Stage 1 termination -/

/-- Symbolic PET weight encoded as `{0, 1, 2, 3}` corresponding to `{(0,0), (1,1), (1,2), (2,1)}`. -/
noncomputable def petWeight {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (r : SymPoly T t) : ℕ :=
  open Classical in
  if r.u ∉ Subgroup.center G then 3
  else if r.z2 ≠ 1 then 2
  else if ∃ h : Fin t → ℤ, r.z1 h * r.u ≠ 1 then 1
  else 0

lemma petWeight_eq_three_iff {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (r : SymPoly T t) :
    petWeight r = 3 ↔ r.u ∉ Subgroup.center G := by
  classical
  unfold petWeight
  split_ifs <;> simp_all

lemma petWeight_eq_two_iff {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (r : SymPoly T t) :
    petWeight r = 2 ↔ r.u ∈ Subgroup.center G ∧ r.z2 ≠ 1 := by
  classical
  unfold petWeight
  split_ifs <;> simp_all

lemma petWeight_eq_one_iff {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (r : SymPoly T t) :
    petWeight r = 1 ↔ r.u ∈ Subgroup.center G ∧ r.z2 = 1 ∧ ∃ h, r.z1 h * r.u ≠ 1 := by
  classical
  unfold petWeight
  split_ifs <;> simp_all

lemma petWeight_eq_zero_iff {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (r : SymPoly T t) :
    petWeight r = 0 ↔ r.u ∈ Subgroup.center G ∧ r.z2 = 1 ∧ ∀ h, r.z1 h * r.u = 1 := by
  classical
  unfold petWeight
  by_cases h1 : r.u ∉ Subgroup.center G
  · simp [h1]
  · have h1' : r.u ∈ Subgroup.center G := not_not.mp h1
    by_cases h2 : r.z2 ≠ 1
    · simp [h1, h2]
    · have h2' : r.z2 = 1 := not_not.mp h2
      by_cases h3 : ∃ h : Fin t → ℤ, r.z1 h * r.u ≠ 1
      · simp [h1, h2, h3]
      · have h3' : ∀ h : Fin t → ℤ, r.z1 h * r.u = 1 := fun h =>
          not_not.mp fun hne => h3 ⟨h, hne⟩
        simp [h1', h2', h3']

lemma petWeight_le_three {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (r : SymPoly T t) : petWeight r ≤ 3 := by
  classical
  unfold petWeight
  split_ifs <;> omega

lemma eval_const_of_petWeight_zero {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (r : SymPoly T t) (hw : petWeight r = 0) (n : ℤ) (h : Fin t → ℤ) :
    r.eval n h = r.z0 h * r.c h := by
  rcases (petWeight_eq_zero_iff r).mp hw with ⟨huZ, hz2, hz1u⟩
  dsimp [SymPoly.eval]
  rw [hz2, one_zpow, mul_one]
  have hcomm_uc : Commute (r.c h) (r.u ^ n) :=
    (center_commute (Subgroup.zpow_mem _ huZ n) (r.c h)).symm
  have hcomm_z1u : Commute (r.z1 h) r.u := center_commute (r.hz1_center h) r.u
  calc r.z0 h * (r.z1 h) ^ n * r.c h * r.u ^ n
      = r.z0 h * (r.z1 h) ^ n * (r.c h * r.u ^ n) := by group
    _ = r.z0 h * (r.z1 h) ^ n * (r.u ^ n * r.c h) := by rw [hcomm_uc.eq]
    _ = r.z0 h * ((r.z1 h) ^ n * r.u ^ n) * r.c h := by group
    _ = r.z0 h * (r.z1 h * r.u) ^ n * r.c h := by rw [← hcomm_z1u.mul_zpow n]
    _ = r.z0 h * 1 ^ n * r.c h := by rw [hz1u h]
    _ = r.z0 h * r.c h := by simp

/-- Whether `r(n, 0) ≡ 1` (equivalent to `r.u = 1 ∧ r.z2 = 1`). -/
def isZeroAtZero {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G} (r : SymPoly T t) : Prop :=
  r.u = 1 ∧ r.z2 = 1

lemma petWeight_eq_one_of_isZeroAtZero {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    {r : SymPoly T t} (hw : 1 ≤ petWeight r) (hz : isZeroAtZero r) :
    petWeight r = 1 := by
  have hnot3 : petWeight r ≠ 3 := by
    rw [ne_eq, petWeight_eq_three_iff, not_not, hz.1]
    exact Subgroup.one_mem _
  have hnot2 : petWeight r ≠ 2 := by
    rw [ne_eq, petWeight_eq_two_iff]
    intro h; exact h.2 hz.2
  have hle := petWeight_le_three r
  omega

/-- Active non-target factor in Stage 1. -/
structure OtherTerm {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) (t : ℕ) where
  slot : Fin k
  conjParity : ℕ
  poly : SymPoly T t

/-- Priority score in `{0, 1, 2, 3, 4}` encoding rules (P1), (P2), (P3) simultaneously. -/
noncomputable def pivotPriority {G : Type*} [Group G] {k t : ℕ}
    (l : Fin k) (T : Fin k → G) (β : OtherTerm T t) : ℕ :=
  open Classical in
  if petWeight β.poly ≤ 1 then
    if isZeroAtZero β.poly then 0 else 1
  else if petWeight β.poly = 2 then 2
  else
    if Commute (T l) (T β.slot) then 3 else 4

lemma pivotPriority_eq_zero_iff {G : Type*} [Group G] {k t : ℕ}
    (l : Fin k) (T : Fin k → G) {β : OtherTerm T t} (hβ : 1 ≤ petWeight β.poly) :
    pivotPriority l T β = 0 ↔ isZeroAtZero β.poly := by
  classical
  constructor
  · intro h
    unfold pivotPriority at h
    split_ifs at h with h1 h2
    exact h2
  · intro hz
    have hw1 : petWeight β.poly = 1 := petWeight_eq_one_of_isZeroAtZero hβ hz
    unfold pivotPriority
    simp [hw1, hz]

lemma pivotPriority_le_four {G : Type*} [Group G] {k t : ℕ}
    (l : Fin k) (T : Fin k → G) (β : OtherTerm T t) :
    pivotPriority l T β ≤ 4 := by
  classical
  unfold pivotPriority
  split_ifs <;> omega

lemma not_commute_of_four_le_pivotPriority {G : Type*} [Group G] {k t : ℕ}
    (l : Fin k) (T : Fin k → G) {β : OtherTerm T t}
    (h4 : 4 ≤ pivotPriority l T β) :
    ¬ Commute (T l) (T β.slot) := by
  classical
  unfold pivotPriority at h4
  split_ifs at h4 with h1 h2 h3 h4' <;> omega

lemma petWeight_le_of_pivotPriority_le {G : Type*} [Group G] {k t : ℕ}
    (l : Fin k) (T : Fin k → G) {α β : OtherTerm T t}
    (hα : 1 ≤ petWeight α.poly) (hβ : 1 ≤ petWeight β.poly)
    (hpri : pivotPriority l T α ≤ pivotPriority l T β) :
    petWeight α.poly ≤ petWeight β.poly := by
  classical
  have hα3 := petWeight_le_three α.poly
  have hβ3 := petWeight_le_three β.poly
  unfold pivotPriority at hpri
  split_ifs at hpri <;> omega

/-- Unshifted and shifted children produced from `β` when eliminating `piv`. -/
def unshiftedChild {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (β piv : OtherTerm T t) : OtherTerm T (t + 1) :=
  ⟨β.slot, β.conjParity + 1, (β.poly.extend).mul hG ((piv.poly.extend).inv hG)⟩

def shiftedChild {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (β piv : OtherTerm T t) : OtherTerm T (t + 1) :=
  ⟨β.slot, β.conjParity, (β.poly.shiftLast hG).mul hG ((piv.poly.extend).inv hG)⟩

def rawChildren {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (others : List (OtherTerm T t)) (piv : OtherTerm T t) :
    List (OtherTerm T (t + 1)) :=
  others.flatMap (fun β => [unshiftedChild hG β piv, shiftedChild hG β piv])

noncomputable def stepOthers {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (others : List (OtherTerm T t)) (piv : OtherTerm T t) :
    List (OtherTerm T (t + 1)) :=
  open Classical in
  (rawChildren hG others piv).filter (fun c => decide (1 ≤ petWeight c.poly))

lemma mem_rawChildren_iff {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (others : List (OtherTerm T t)) (piv : OtherTerm T t)
    (c : OtherTerm T (t + 1)) :
    c ∈ rawChildren hG others piv ↔
      ∃ β ∈ others, c = unshiftedChild hG β piv ∨ c = shiftedChild hG β piv := by
  simp [rawChildren, List.mem_flatMap]

lemma mem_stepOthers_iff {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (others : List (OtherTerm T t)) (piv : OtherTerm T t)
    (c : OtherTerm T (t + 1)) :
    c ∈ stepOthers hG others piv ↔
      c ∈ rawChildren hG others piv ∧ 1 ≤ petWeight c.poly := by
  classical
  simp [stepOthers]

/-! ### Lexicographic termination measure on `ℕ ×ₗ ℕ ×ₗ ℕ` -/

noncomputable def classesW3 {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (others : List (OtherTerm T t)) : Finset (G ⧸ Subgroup.center G) :=
  open Classical in
  (others.toFinset.filter (fun β => petWeight β.poly = 3)).image
    (fun β => QuotientGroup.mk (s := Subgroup.center G) β.poly.u)

noncomputable def classesW2 {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (others : List (OtherTerm T t)) : Finset G :=
  open Classical in
  (others.toFinset.filter (fun β => petWeight β.poly = 2)).image (fun β => β.poly.z2)

noncomputable def classesW1 {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (others : List (OtherTerm T t)) : Finset ((Fin t → ℤ) → G) :=
  open Classical in
  (others.toFinset.filter (fun β => petWeight β.poly = 1)).image
    (fun β => fun h => β.poly.z1 h * β.poly.u)

abbrev LexTriple := ℕ ×ₗ ℕ ×ₗ ℕ

noncomputable def stage1Measure {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (others : List (OtherTerm T t)) : LexTriple :=
  toLex ((classesW3 others).card, toLex ((classesW2 others).card, (classesW1 others).card))

lemma wellFounded_lexTriple :
    WellFounded (· < · : LexTriple → LexTriple → Prop) :=
  wellFounded_lt

lemma child_u_z2 {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} {β piv : OtherTerm T t} {c : OtherTerm T (t + 1)}
    (hc : c = unshiftedChild hG β piv ∨ c = shiftedChild hG β piv) :
    c.slot = β.slot ∧
    c.poly.u = β.poly.u * (piv.poly.u)⁻¹ ∧
    c.poly.z2 = β.poly.z2 * (piv.poly.z2)⁻¹ * ⁅β.poly.u, (piv.poly.u)⁻¹⁆ := by
  rcases hc with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

lemma child_z1_of_central {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} {β piv : OtherTerm T t}
    (hβu : β.poly.u ∈ Subgroup.center G) (hβz2 : β.poly.z2 = 1)
    (hpivu : piv.poly.u ∈ Subgroup.center G)
    {c : OtherTerm T (t + 1)}
    (hc : c = unshiftedChild hG β piv ∨ c = shiftedChild hG β piv)
    (h : Fin (t + 1) → ℤ) :
    c.poly.z1 h * c.poly.u =
      (β.poly.z1 (fun s => h s.castSucc) * β.poly.u) *
        (piv.poly.z1 (fun s => h s.castSucc) * piv.poly.u)⁻¹ := by
  let h0 : Fin t → ℤ := fun s => h s.castSucc
  have hcomm_piv : ⁅piv.poly.u, piv.poly.c h0⁆ = 1 := comm_center_left hpivu _
  have hcomm_β : ⁅β.poly.u, (piv.poly.c h0)⁻¹⁆ = 1 := comm_center_left hβu _
  have hz1_eq : c.poly.z1 h = β.poly.z1 h0 * (piv.poly.z1 h0)⁻¹ := by
    rcases hc with rfl | rfl
    · change β.poly.z1 h0 * ((piv.poly.z1 h0)⁻¹ * ⁅piv.poly.u, piv.poly.c h0⁆) *
        ⁅β.poly.u, (piv.poly.c h0)⁻¹⁆ = _
      rw [hcomm_piv, hcomm_β, mul_one, mul_one]
    · change (β.poly.z1 h0 * β.poly.z2 ^ (h (Fin.last t))) *
        ((piv.poly.z1 h0)⁻¹ * ⁅piv.poly.u, piv.poly.c h0⁆) *
        ⁅β.poly.u, (piv.poly.c h0)⁻¹⁆ = _
      rw [hβz2, one_zpow, mul_one, hcomm_piv, hcomm_β, mul_one, mul_one]
  have hu_eq : c.poly.u = β.poly.u * (piv.poly.u)⁻¹ := (child_u_z2 hG hc).2.1
  rw [hz1_eq, hu_eq]
  have hc1 := center_commute (Subgroup.inv_mem _ (piv.poly.hz1_center h0)) β.poly.u
  have hc2 := center_commute (piv.poly.hz1_center h0) piv.poly.u
  calc (β.poly.z1 h0 * (piv.poly.z1 h0)⁻¹) * (β.poly.u * (piv.poly.u)⁻¹)
      = β.poly.z1 h0 * ((piv.poly.z1 h0)⁻¹ * β.poly.u) * (piv.poly.u)⁻¹ := by group
    _ = β.poly.z1 h0 * (β.poly.u * (piv.poly.z1 h0)⁻¹) * (piv.poly.u)⁻¹ := by rw [hc1.eq]
    _ = (β.poly.z1 h0 * β.poly.u) * ((piv.poly.z1 h0)⁻¹ * (piv.poly.u)⁻¹) := by group
    _ = (β.poly.z1 h0 * β.poly.u) * (piv.poly.u * piv.poly.z1 h0)⁻¹ := by rw [← mul_inv_rev]
    _ = (β.poly.z1 h0 * β.poly.u) * (piv.poly.z1 h0 * piv.poly.u)⁻¹ := by rw [hc2.eq]

lemma finset_card_lt_of_subset_erase_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {S' : Finset β} {x₀ : α} (hx₀ : x₀ ∈ S) (f : α → β)
    (hsub : S' ⊆ (S.erase x₀).image f) :
    S'.card < S.card := by
  calc S'.card ≤ ((S.erase x₀).image f).card := Finset.card_le_card hsub
    _ ≤ (S.erase x₀).card := Finset.card_image_le
    _ < S.card := Finset.card_erase_lt_of_mem hx₀

lemma finset_card_le_of_subset_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {S' : Finset β} (f : α → β) (hsub : S' ⊆ S.image f) :
    S'.card ≤ S.card :=
  le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Eliminating a minimal-weight pivot strictly decreases `stage1Measure` in `ℕ ×ₗ ℕ ×ₗ ℕ`. -/
lemma stage1Measure_step_lt {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {T : Fin k → G} (others : List (OtherTerm T t)) (piv : OtherTerm T t)
    (hpiv : piv ∈ others)
    (hact : ∀ β ∈ others, 1 ≤ petWeight β.poly)
    (hmin : ∀ β ∈ others, petWeight piv.poly ≤ petWeight β.poly) :
    stage1Measure (stepOthers hG others piv) < stage1Measure others := by
  classical
  have hpiv1 : 1 ≤ petWeight piv.poly := hact piv hpiv
  have hpiv3 : petWeight piv.poly ≤ 3 := petWeight_le_three piv.poly
  let next := stepOthers hG others piv
  have h : petWeight piv.poly = 3 ∨ petWeight piv.poly = 2 ∨ petWeight piv.poly = 1 := by
    omega
  rcases h with hw3 | hw2 | hw1
  · -- Case w(piv) = 3: classesW3 strictly decreases
    apply Prod.Lex.left
    let q0 : G ⧸ Subgroup.center G := QuotientGroup.mk (s := Subgroup.center G) piv.poly.u
    have hq0_mem : q0 ∈ classesW3 others := by
      simp only [classesW3, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      exact ⟨piv, ⟨hpiv, hw3⟩, rfl⟩
    refine finset_card_lt_of_subset_erase_image hq0_mem (fun x => x * q0⁻¹) ?_
    intro y hy
    simp only [classesW3, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hy
    rcases hy with ⟨c, ⟨hc_mem, hcw3⟩, rfl⟩
    rcases (mem_stepOthers_iff hG others piv c).mp hc_mem with ⟨hc_raw, _⟩
    rcases (mem_rawChildren_iff hG others piv c).mp hc_raw with ⟨β, hβ_mem, hc_ch⟩
    have hβw3 : petWeight β.poly = 3 :=
      le_antisymm (petWeight_le_three _) (hw3 ▸ hmin β hβ_mem)
    have hcu : c.poly.u = β.poly.u * (piv.poly.u)⁻¹ := (child_u_z2 hG hc_ch).2.1
    let qβ : G ⧸ Subgroup.center G := QuotientGroup.mk (s := Subgroup.center G) β.poly.u
    have hq_eq : QuotientGroup.mk (s := Subgroup.center G) c.poly.u = qβ * q0⁻¹ := by
      rw [hcu, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have hq_ne : qβ ≠ q0 := by
      intro heq
      have h1 : QuotientGroup.mk (s := Subgroup.center G) c.poly.u = 1 := by
        rw [hq_eq, heq, mul_inv_cancel]
      have hmemZ : c.poly.u ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp h1
      exact ((petWeight_eq_three_iff c.poly).mp hcw3) hmemZ
    rw [hq_eq]
    refine Finset.mem_image.mpr ⟨qβ, Finset.mem_erase.mpr ⟨hq_ne, ?_⟩, rfl⟩
    simp only [classesW3, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    exact ⟨β, ⟨hβ_mem, hβw3⟩, rfl⟩
  · -- Case w(piv) = 2: classesW3 ≤, classesW2 strictly decreases
    have hpivZ : piv.poly.u ∈ Subgroup.center G := ((petWeight_eq_two_iff _).mp hw2).1
    have hW3_le : (classesW3 next).card ≤ (classesW3 others).card := by
      refine finset_card_le_of_subset_image id ?_
      intro y hy
      simp only [classesW3, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hy
      rcases hy with ⟨c, ⟨hc_mem, hcw3⟩, rfl⟩
      rcases (mem_stepOthers_iff hG others piv c).mp hc_mem with ⟨hc_raw, _⟩
      rcases (mem_rawChildren_iff hG others piv c).mp hc_raw with ⟨β, hβ_mem, hc_ch⟩
      have hcu : c.poly.u = β.poly.u * (piv.poly.u)⁻¹ := (child_u_z2 hG hc_ch).2.1
      have hβnotZ : β.poly.u ∉ Subgroup.center G := by
        intro hβZ
        exact ((petWeight_eq_three_iff c.poly).mp hcw3)
          (hcu ▸ Subgroup.mul_mem _ hβZ (Subgroup.inv_mem _ hpivZ))
      have hq_one : QuotientGroup.mk (s := Subgroup.center G) piv.poly.u = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hpivZ
      have hq_eq : QuotientGroup.mk (s := Subgroup.center G) c.poly.u =
          QuotientGroup.mk (s := Subgroup.center G) β.poly.u := by
        rw [hcu, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq_one, inv_one, mul_one]
      rw [hq_eq]
      simp only [Finset.mem_image, id_eq, classesW3, Finset.mem_filter, List.mem_toFinset]
      exact ⟨QuotientGroup.mk β.poly.u, ⟨β, ⟨hβ_mem, (petWeight_eq_three_iff _).mpr hβnotZ⟩, rfl⟩, rfl⟩
    rcases lt_or_eq_of_le hW3_le with hlt | heq3
    · exact Prod.Lex.left _ _ hlt
    · rw [stage1Measure, stage1Measure, heq3]
      apply Prod.Lex.right
      apply Prod.Lex.left
      have hz2_mem : piv.poly.z2 ∈ classesW2 others := by
        simp only [classesW2, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        exact ⟨piv, ⟨hpiv, hw2⟩, rfl⟩
      refine finset_card_lt_of_subset_erase_image hz2_mem (fun z => z * (piv.poly.z2)⁻¹) ?_
      intro y hy
      simp only [classesW2, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hy
      rcases hy with ⟨c, ⟨hc_mem, hcw2⟩, rfl⟩
      rcases (mem_stepOthers_iff hG others piv c).mp hc_mem with ⟨hc_raw, _⟩
      rcases (mem_rawChildren_iff hG others piv c).mp hc_raw with ⟨β, hβ_mem, hc_ch⟩
      rcases child_u_z2 hG hc_ch with ⟨_, hcu, hcz2⟩
      have hcZ : c.poly.u ∈ Subgroup.center G := ((petWeight_eq_two_iff _).mp hcw2).1
      have hcz2_ne : c.poly.z2 ≠ 1 := ((petWeight_eq_two_iff _).mp hcw2).2
      have hβZ : β.poly.u ∈ Subgroup.center G := by
        have h : β.poly.u = c.poly.u * piv.poly.u := by rw [hcu]; group
        rw [h]; exact Subgroup.mul_mem _ hcZ hpivZ
      have hβw_ge2 : 2 ≤ petWeight β.poly := hw2 ▸ hmin β hβ_mem
      have hβw_ne3 : petWeight β.poly ≠ 3 := by
        rw [ne_eq, petWeight_eq_three_iff, not_not]; exact hβZ
      have hβw2 : petWeight β.poly = 2 := by
        have := petWeight_le_three β.poly; omega
      have hcz2_eq : c.poly.z2 = β.poly.z2 * (piv.poly.z2)⁻¹ := by
        rw [hcz2, comm_center_left hβZ, mul_one]
      have hne : β.poly.z2 ≠ piv.poly.z2 := by
        intro heq; apply hcz2_ne; rw [hcz2_eq, heq, mul_inv_cancel]
      rw [hcz2_eq]
      refine Finset.mem_image.mpr ⟨β.poly.z2, Finset.mem_erase.mpr ⟨hne, ?_⟩, rfl⟩
      simp only [classesW2, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      exact ⟨β, ⟨hβ_mem, hβw2⟩, rfl⟩
  · -- Case w(piv) = 1: classesW3 ≤, classesW2 ≤, classesW1 strictly decreases
    rcases (petWeight_eq_one_iff _).mp hw1 with ⟨hpivZ, hpivz2, _⟩
    have hW3_le : (classesW3 next).card ≤ (classesW3 others).card := by
      refine finset_card_le_of_subset_image id ?_
      intro y hy
      simp only [classesW3, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hy
      rcases hy with ⟨c, ⟨hc_mem, hcw3⟩, rfl⟩
      rcases (mem_stepOthers_iff hG others piv c).mp hc_mem with ⟨hc_raw, _⟩
      rcases (mem_rawChildren_iff hG others piv c).mp hc_raw with ⟨β, hβ_mem, hc_ch⟩
      have hcu : c.poly.u = β.poly.u * (piv.poly.u)⁻¹ := (child_u_z2 hG hc_ch).2.1
      have hβnotZ : β.poly.u ∉ Subgroup.center G := by
        intro hβZ
        exact ((petWeight_eq_three_iff c.poly).mp hcw3)
          (hcu ▸ Subgroup.mul_mem _ hβZ (Subgroup.inv_mem _ hpivZ))
      have hq_one : QuotientGroup.mk (s := Subgroup.center G) piv.poly.u = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hpivZ
      have hq_eq : QuotientGroup.mk (s := Subgroup.center G) c.poly.u =
          QuotientGroup.mk (s := Subgroup.center G) β.poly.u := by
        rw [hcu, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq_one, inv_one, mul_one]
      rw [hq_eq]
      simp only [Finset.mem_image, id_eq, classesW3, Finset.mem_filter, List.mem_toFinset]
      exact ⟨QuotientGroup.mk β.poly.u, ⟨β, ⟨hβ_mem, (petWeight_eq_three_iff _).mpr hβnotZ⟩, rfl⟩, rfl⟩
    rcases lt_or_eq_of_le hW3_le with hlt3 | heq3
    · exact Prod.Lex.left _ _ hlt3
    · rw [stage1Measure, stage1Measure, heq3]
      apply Prod.Lex.right
      have hW2_le : (classesW2 next).card ≤ (classesW2 others).card := by
        refine finset_card_le_of_subset_image id ?_
        intro y hy
        simp only [classesW2, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hy
        rcases hy with ⟨c, ⟨hc_mem, hcw2⟩, rfl⟩
        rcases (mem_stepOthers_iff hG others piv c).mp hc_mem with ⟨hc_raw, _⟩
        rcases (mem_rawChildren_iff hG others piv c).mp hc_raw with ⟨β, hβ_mem, hc_ch⟩
        rcases child_u_z2 hG hc_ch with ⟨_, hcu, hcz2⟩
        have hcZ : c.poly.u ∈ Subgroup.center G := ((petWeight_eq_two_iff _).mp hcw2).1
        have hcz2_ne : c.poly.z2 ≠ 1 := ((petWeight_eq_two_iff _).mp hcw2).2
        have hβZ : β.poly.u ∈ Subgroup.center G := by
          have h : β.poly.u = c.poly.u * piv.poly.u := by rw [hcu]; group
          rw [h]; exact Subgroup.mul_mem _ hcZ hpivZ
        have hcz2_eq : c.poly.z2 = β.poly.z2 := by
          rw [hcz2, hpivz2, inv_one, mul_one, comm_center_left hβZ, mul_one]
        have hβw2 : petWeight β.poly = 2 :=
          (petWeight_eq_two_iff _).mpr ⟨hβZ, hcz2_eq ▸ hcz2_ne⟩
        rw [hcz2_eq]
        simp only [Finset.mem_image, id_eq, classesW2, Finset.mem_filter, List.mem_toFinset]
        exact ⟨β.poly.z2, ⟨β, ⟨hβ_mem, hβw2⟩, rfl⟩, rfl⟩
      rcases lt_or_eq_of_le hW2_le with hlt2 | heq2
      · exact Prod.Lex.left _ _ hlt2
      · rw [heq2]
        apply Prod.Lex.right
        let Φ0 : (Fin t → ℤ) → G := fun h => piv.poly.z1 h * piv.poly.u
        have hΦ0_mem : Φ0 ∈ classesW1 others := by
          simp only [classesW1, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
          exact ⟨piv, ⟨hpiv, hw1⟩, rfl⟩
        let tr : ((Fin t → ℤ) → G) → ((Fin (t + 1) → ℤ) → G) :=
          fun Φ h => Φ (fun s => h s.castSucc) * (Φ0 (fun s => h s.castSucc))⁻¹
        refine finset_card_lt_of_subset_erase_image hΦ0_mem tr ?_
        intro y hy
        simp only [classesW1, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hy
        rcases hy with ⟨c, ⟨hc_mem, hcw1⟩, rfl⟩
        rcases (mem_stepOthers_iff hG others piv c).mp hc_mem with ⟨hc_raw, _⟩
        rcases (mem_rawChildren_iff hG others piv c).mp hc_raw with ⟨β, hβ_mem, hc_ch⟩
        rcases child_u_z2 hG hc_ch with ⟨_, hcu, hcz2⟩
        rcases (petWeight_eq_one_iff _).mp hcw1 with ⟨hcZ, hcz2_one, hcex⟩
        have hβZ : β.poly.u ∈ Subgroup.center G := by
          have h : β.poly.u = c.poly.u * piv.poly.u := by rw [hcu]; group
          rw [h]; exact Subgroup.mul_mem _ hcZ hpivZ
        have hβz2_one : β.poly.z2 = 1 := by
          have hcz2_eq : c.poly.z2 = β.poly.z2 := by
            rw [hcz2, hpivz2, inv_one, mul_one, comm_center_left hβZ, mul_one]
          rw [← hcz2_eq, hcz2_one]
        have hβw_ge1 : 1 ≤ petWeight β.poly := hact β hβ_mem
        have hβw1 : petWeight β.poly = 1 := by
          by_contra hne1
          have h1 := (petWeight_eq_three_iff β.poly).not.mpr (not_not.mpr hβZ)
          have h2 : petWeight β.poly ≠ 2 := by
            rw [ne_eq, petWeight_eq_two_iff]; intro h; exact h.2 hβz2_one
          have hle := petWeight_le_three β.poly
          omega
        let Φβ : (Fin t → ℤ) → G := fun h => β.poly.z1 h * β.poly.u
        have hΦc_eq : (fun h => c.poly.z1 h * c.poly.u) = tr Φβ := by
          funext h
          exact child_z1_of_central hG hβZ hβz2_one hpivZ hc_ch h
        have hΦ_ne : Φβ ≠ Φ0 := by
          intro heq
          rcases hcex with ⟨h, hh⟩
          apply hh
          have := congrFun hΦc_eq h
          dsimp [tr] at this
          rw [this, heq, mul_inv_cancel]
        rw [hΦc_eq]
        refine Finset.mem_image.mpr ⟨Φβ, Finset.mem_erase.mpr ⟨hΦ_ne, ?_⟩, rfl⟩
        simp only [classesW1, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        exact ⟨β, ⟨hβ_mem, hβw1⟩, rfl⟩

/-! ### Stage 1 state invariant, inductive trace, and two-phase split -/

lemma quotient_not_center_of_comm_not_comm {G : Type*} [Group G]
    {a b c : G} (hc : Commute a c) (hnc : ¬ Commute a b) :
    b * c⁻¹ ∉ Subgroup.center G := by
  intro hz
  apply hnc
  have hb : b = (b * c⁻¹) * c := by group
  rw [hb]
  exact (center_commute hz a).symm.mul_right hc

/-- State validity invariant maintained across all steps of Stage 1. -/
structure ValidStage1 {G : Type*} [Group G] {k : ℕ} (l : Fin k) (T : Fin k → G)
    (t : ℕ) (curSlot : Fin k) (q0 : SymPoly T t) (others : List (OtherTerm T t)) : Prop where
  curSlot_ne : curSlot ≠ l
  q0_u : q0.u = T l * (T curSlot)⁻¹
  q0_z2 : q0.z2 = (⁅T l, T curSlot⁆)⁻¹
  others_active : ∀ β ∈ others, 1 ≤ petWeight β.poly
  others_slot_ne : ∀ β ∈ others, β.slot ≠ l
  others_zero : ∀ β ∈ others,
    isZeroAtZero β.poly ∨
      (β.poly.u = T β.slot * (T curSlot)⁻¹ ∧ β.poly.z2 = (⁅T β.slot, T curSlot⁆)⁻¹)
  c_phase_n_nondeg : Commute (T l) (T curSlot) →
    ∀ β ∈ others, ¬ Commute (T l) (T β.slot) → ¬ isZeroAtZero β.poly
  n_phase_all_n : ¬ Commute (T l) (T curSlot) →
    ∀ β ∈ others, ¬ Commute (T l) (T β.slot)

lemma ValidStage1.step {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (hv : ValidStage1 l T t curSlot q0 others)
    {piv : OtherTerm T t} (hpiv : piv ∈ others)
    (hmin : ∀ β ∈ others, pivotPriority l T piv ≤ pivotPriority l T β) :
    let nextSlot : Fin k := open Classical in if isZeroAtZero piv.poly then curSlot else piv.slot
    let nextQ0 : SymPoly T (t + 1) := (q0.extend).mul hG ((piv.poly.extend).inv hG)
    let nextOthers : List (OtherTerm T (t + 1)) := stepOthers hG others piv
    ValidStage1 l T (t + 1) nextSlot nextQ0 nextOthers ∧
    (¬ Commute (T l) (T curSlot) → ¬ Commute (T l) (T nextSlot)) ∧
    (∀ mN : Fin k, ¬ Commute (T l) (T mN) → (∃ β ∈ others, β.slot = mN) →
      Commute (T l) (T nextSlot) → ∃ c ∈ nextOthers, c.slot = mN) := by
  classical
  intro nextSlot nextQ0 nextOthers
  by_cases hz : isZeroAtZero piv.poly
  · have hns : nextSlot = curSlot := by dsimp [nextSlot]; rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]
    rcases hz with ⟨hpivu, hpivz2⟩
    have hval : ValidStage1 l T (t + 1) nextSlot nextQ0 nextOthers := by
      refine ⟨hns ▸ hv.curSlot_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change q0.u * (piv.poly.u)⁻¹ = T l * (T nextSlot)⁻¹
        rw [hpivu, inv_one, mul_one, hns, hv.q0_u]
      · change q0.z2 * (piv.poly.z2)⁻¹ * ⁅q0.u, (piv.poly.u)⁻¹⁆ = (⁅T l, T nextSlot⁆)⁻¹
        rw [hpivu, hpivz2, inv_one, mul_one, commutatorElement_one_right, mul_one, hns, hv.q0_z2]
      · intro c hc
        exact ((mem_stepOthers_iff hG others piv c).mp hc).2
      · intro c hc
        rcases (mem_rawChildren_iff hG others piv c).mp
          ((mem_stepOthers_iff hG others piv c).mp hc).1 with ⟨β, hβ, hch⟩
        rw [(child_u_z2 hG hch).1]
        exact hv.others_slot_ne β hβ
      · intro c hc
        rcases (mem_rawChildren_iff hG others piv c).mp
          ((mem_stepOthers_iff hG others piv c).mp hc).1 with ⟨β, hβ, hch⟩
        rcases child_u_z2 hG hch with ⟨hslot, hcu, hcz2⟩
        rw [hpivu, inv_one, mul_one] at hcu
        rw [hpivu, hpivz2, inv_one, mul_one, commutatorElement_one_right, mul_one] at hcz2
        rw [hns, hslot]
        rcases hv.others_zero β hβ with hβz | ⟨hβu, hβz2⟩
        · exact Or.inl ⟨hcu.trans hβz.1, hcz2.trans hβz.2⟩
        · exact Or.inr ⟨hcu.trans hβu, hcz2.trans hβz2⟩
      · intro hcomm c hc hnc
        rcases (mem_rawChildren_iff hG others piv c).mp
          ((mem_stepOthers_iff hG others piv c).mp hc).1 with ⟨β, hβ, hch⟩
        rcases child_u_z2 hG hch with ⟨hslot, hcu, hcz2⟩
        rw [hpivu, inv_one, mul_one] at hcu
        rw [hpivu, hpivz2, inv_one, mul_one, commutatorElement_one_right, mul_one] at hcz2
        have hβz := hv.c_phase_n_nondeg (hns ▸ hcomm) β hβ (hslot ▸ hnc)
        intro hcz
        exact hβz ⟨hcu.symm.trans hcz.1, hcz2.symm.trans hcz.2⟩
      · intro hncomm c hc
        rcases (mem_rawChildren_iff hG others piv c).mp
          ((mem_stepOthers_iff hG others piv c).mp hc).1 with ⟨β, hβ, hch⟩
        rw [(child_u_z2 hG hch).1]
        exact hv.n_phase_all_n (hns ▸ hncomm) β hβ
    refine ⟨hval, fun hn => hns ▸ hn, ?_⟩
    intro mN hmN ⟨β, hβ, hβs⟩ hcomm_next
    have hcomm_cur : Commute (T l) (T curSlot) := hns ▸ hcomm_next
    have hβ_nz : ¬ isZeroAtZero β.poly := hv.c_phase_n_nondeg hcomm_cur β hβ (hβs ▸ hmN)
    rcases (hv.others_zero β hβ).resolve_left hβ_nz with ⟨hβu, _⟩
    let c := unshiftedChild hG β piv
    have hc_u : c.poly.u = T mN * (T curSlot)⁻¹ := by
      change β.poly.u * (piv.poly.u)⁻¹ = _
      rw [hpivu, inv_one, mul_one, hβu, hβs]
    have hc_notZ : c.poly.u ∉ Subgroup.center G :=
      hc_u ▸ quotient_not_center_of_comm_not_comm hcomm_cur hmN
    have hc_w3 : petWeight c.poly = 3 := (petWeight_eq_three_iff _).mpr hc_notZ
    refine ⟨c, (mem_stepOthers_iff hG others piv c).mpr ⟨?_, by omega⟩, hβs⟩
    exact (mem_rawChildren_iff hG others piv c).mpr ⟨β, hβ, Or.inl rfl⟩
  · have hns : nextSlot = piv.slot := by dsimp [nextSlot]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
    have hall_nz : ∀ β ∈ others, ¬ isZeroAtZero β.poly := by
      intro β hβ hβz
      have hpri0 : pivotPriority l T β = 0 :=
        (pivotPriority_eq_zero_iff l T (hv.others_active β hβ)).mpr hβz
      have hpiv0 : pivotPriority l T piv = 0 := Nat.eq_zero_of_le_zero (hpri0 ▸ hmin β hβ)
      exact hz ((pivotPriority_eq_zero_iff l T (hv.others_active piv hpiv)).mp hpiv0)
    have hall_pair : ∀ β ∈ others,
        β.poly.u = T β.slot * (T curSlot)⁻¹ ∧ β.poly.z2 = (⁅T β.slot, T curSlot⁆)⁻¹ :=
      fun β hβ => (hv.others_zero β hβ).resolve_left (hall_nz β hβ)
    rcases hall_pair piv hpiv with ⟨hpivu, hpivz2⟩
    have hval : ValidStage1 l T (t + 1) nextSlot nextQ0 nextOthers := by
      refine ⟨hns ▸ hv.others_slot_ne piv hpiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change q0.u * (piv.poly.u)⁻¹ = T l * (T nextSlot)⁻¹
        rw [hv.q0_u, hpivu, hns]
        exact (pair_mul_inv_u_z2 hG (T l) (T curSlot) (T piv.slot)).1
      · change q0.z2 * (piv.poly.z2)⁻¹ * ⁅q0.u, (piv.poly.u)⁻¹⁆ = (⁅T l, T nextSlot⁆)⁻¹
        rw [hv.q0_z2, hpivz2, hv.q0_u, hpivu, hns]
        exact (pair_mul_inv_u_z2 hG (T l) (T curSlot) (T piv.slot)).2
      · intro c hc
        exact ((mem_stepOthers_iff hG others piv c).mp hc).2
      · intro c hc
        rcases (mem_rawChildren_iff hG others piv c).mp
          ((mem_stepOthers_iff hG others piv c).mp hc).1 with ⟨β, hβ, hch⟩
        rw [(child_u_z2 hG hch).1]
        exact hv.others_slot_ne β hβ
      · intro c hc
        rcases (mem_rawChildren_iff hG others piv c).mp
          ((mem_stepOthers_iff hG others piv c).mp hc).1 with ⟨β, hβ, hch⟩
        rcases child_u_z2 hG hch with ⟨hslot, hcu, hcz2⟩
        rcases hall_pair β hβ with ⟨hβu, hβz2⟩
        rw [hns, hslot]
        refine Or.inr ⟨?_, ?_⟩
        · rw [hcu, hβu, hpivu]
          exact (pair_mul_inv_u_z2 hG (T β.slot) (T curSlot) (T piv.slot)).1
        · rw [hcz2, hβz2, hpivz2, hβu, hpivu]
          exact (pair_mul_inv_u_z2 hG (T β.slot) (T curSlot) (T piv.slot)).2
      · intro hcomm c hc hnc hcz
        rcases (mem_rawChildren_iff hG others piv c).mp
          ((mem_stepOthers_iff hG others piv c).mp hc).1 with ⟨β, hβ, hch⟩
        rcases child_u_z2 hG hch with ⟨hslot, hcu, _⟩
        rcases hall_pair β hβ with ⟨hβu, _⟩
        have hcu' : c.poly.u = T c.slot * (T nextSlot)⁻¹ := by
          rw [hcu, hβu, hpivu, hslot, hns]
          exact (pair_mul_inv_u_z2 hG (T β.slot) (T curSlot) (T piv.slot)).1
        have hnotZ : c.poly.u ∉ Subgroup.center G :=
          hcu' ▸ quotient_not_center_of_comm_not_comm hcomm hnc
        exact hnotZ (hcz.1 ▸ Subgroup.one_mem _)
      · intro hncomm_next c hc
        rcases (mem_rawChildren_iff hG others piv c).mp
          ((mem_stepOthers_iff hG others piv c).mp hc).1 with ⟨β, hβ, hch⟩
        rw [(child_u_z2 hG hch).1]
        by_cases hcomm_cur : Commute (T l) (T curSlot)
        · have hncomm_piv : ¬ Commute (T l) (T piv.slot) := hns ▸ hncomm_next
          have hpiv_notZ : piv.poly.u ∉ Subgroup.center G :=
            hpivu ▸ quotient_not_center_of_comm_not_comm hcomm_cur hncomm_piv
          have hpiv_w3 : petWeight piv.poly = 3 := (petWeight_eq_three_iff _).mpr hpiv_notZ
          have hpiv_pri4 : pivotPriority l T piv = 4 := by
            unfold pivotPriority
            simp [hpiv_w3, hncomm_piv]
          exact not_commute_of_four_le_pivotPriority l T (hpiv_pri4 ▸ hmin β hβ)
        · exact hv.n_phase_all_n hcomm_cur β hβ
    refine ⟨hval, fun hn => hns ▸ hv.n_phase_all_n hn piv hpiv, ?_⟩
    intro mN hmN ⟨β, hβ, hβs⟩ hcomm_next
    rcases hall_pair β hβ with ⟨hβu, _⟩
    let c := unshiftedChild hG β piv
    have hc_u : c.poly.u = T mN * (T nextSlot)⁻¹ := by
      change β.poly.u * (piv.poly.u)⁻¹ = _
      rw [hβu, hpivu, hβs, hns]
      exact (pair_mul_inv_u_z2 hG (T mN) (T curSlot) (T piv.slot)).1
    have hc_notZ : c.poly.u ∉ Subgroup.center G :=
      hc_u ▸ quotient_not_center_of_comm_not_comm hcomm_next hmN
    have hc_w3 : petWeight c.poly = 3 := (petWeight_eq_three_iff _).mpr hc_notZ
    refine ⟨c, (mem_stepOthers_iff hG others piv c).mpr ⟨?_, by omega⟩, hβs⟩
    exact (mem_rawChildren_iff hG others piv c).mpr ⟨β, hβ, Or.inl rfl⟩

/-- Selecting a minimum-priority pivot from a nonempty active list `others`. -/
lemma exists_min_pivotPriority {G : Type*} [Group G] {k t : ℕ}
    (l : Fin k) (T : Fin k → G) {others : List (OtherTerm T t)} (hne : others ≠ []) :
    ∃ piv ∈ others, ∀ β ∈ others, pivotPriority l T piv ≤ pivotPriority l T β := by
  induction others with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    by_cases htl : tl = []
    · subst htl
      exact ⟨hd, List.mem_singleton_self hd, fun β hβ => by
        rw [List.mem_singleton.mp hβ]⟩
    · rcases ih htl with ⟨p, hp, hpmin⟩
      by_cases hle : pivotPriority l T hd ≤ pivotPriority l T p
      · refine ⟨hd, List.mem_cons_self, fun β hβ => ?_⟩
        rcases List.mem_cons.mp hβ with rfl | hβtl
        · exact le_rfl
        · exact le_trans hle (hpmin β hβtl)
      · refine ⟨p, List.mem_cons_of_mem hd hp, fun β hβ => ?_⟩
        rcases List.mem_cons.mp hβ with rfl | hβtl
        · omega
        · exact hpmin β hβtl

/-- Explicit finite execution trace of Stage 1 from step `t` until `others = []`. -/
inductive Stage1Trace {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (l : Fin k) (T : Fin k → G) :
    (t : ℕ) → Fin k → SymPoly T t → List (OtherTerm T t) → Type _
  | done {t : ℕ} (curSlot : Fin k) (q0 : SymPoly T t)
      (hv : ValidStage1 l T t curSlot q0 []) :
      Stage1Trace hG l T t curSlot q0 []
  | step {t : ℕ} (curSlot : Fin k) (q0 : SymPoly T t) (others : List (OtherTerm T t))
      (hv : ValidStage1 l T t curSlot q0 others)
      (piv : OtherTerm T t) (hpiv : piv ∈ others)
      (hmin : ∀ β ∈ others, pivotPriority l T piv ≤ pivotPriority l T β)
      (nextSlot : Fin k)
      (hSlot : nextSlot = (open Classical in if isZeroAtZero piv.poly then curSlot else piv.slot))
      (rest : Stage1Trace hG l T (t + 1) nextSlot
        ((q0.extend).mul hG ((piv.poly.extend).inv hG))
        (stepOthers hG others piv)) :
      Stage1Trace hG l T t curSlot q0 others

/-- Termination of Stage 1 by well-founded recursion on `stage1Measure others`. -/
noncomputable def buildStage1TraceAux {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (l : Fin k) (T : Fin k → G) :
    ∀ (μ₀ : LexTriple) (t : ℕ) (curSlot : Fin k) (q0 : SymPoly T t)
      (others : List (OtherTerm T t)),
      stage1Measure others = μ₀ →
      ValidStage1 l T t curSlot q0 others →
      Stage1Trace hG l T t curSlot q0 others :=
  wellFounded_lexTriple.fix
    (C := fun μ₀ => ∀ (t : ℕ) (curSlot : Fin k) (q0 : SymPoly T t)
      (others : List (OtherTerm T t)),
      stage1Measure others = μ₀ →
      ValidStage1 l T t curSlot q0 others →
      Stage1Trace hG l T t curSlot q0 others)
    (fun μ₀ ih t curSlot q0 others hμ hv => by
      classical
      cases hnil : others with
      | nil => exact Stage1Trace.done curSlot q0 (hnil ▸ hv)
      | cons hd tl =>
        have hne : (hd :: tl) ≠ [] := List.cons_ne_nil hd tl
        have hv' : ValidStage1 l T t curSlot q0 (hd :: tl) := hnil ▸ hv
        let hpiv_ex := exists_min_pivotPriority l T hne
        let piv := Classical.choose hpiv_ex
        have hpiv : piv ∈ (hd :: tl) := (Classical.choose_spec hpiv_ex).1
        have hmin : ∀ β ∈ (hd :: tl), pivotPriority l T piv ≤ pivotPriority l T β :=
          (Classical.choose_spec hpiv_ex).2
        have hmin_w : ∀ β ∈ (hd :: tl), petWeight piv.poly ≤ petWeight β.poly :=
          fun β hβ => petWeight_le_of_pivotPriority_le l T
            (hv'.others_active piv hpiv) (hv'.others_active β hβ) (hmin β hβ)
        have hlt : stage1Measure (stepOthers hG (hd :: tl) piv) < μ₀ := by
          rw [← hμ, hnil]
          exact stage1Measure_step_lt hG (hd :: tl) piv hpiv hv'.others_active hmin_w
        let nextSlot : Fin k := if isZeroAtZero piv.poly then curSlot else piv.slot
        have hstep := (hv'.step hG hpiv hmin).1
        exact Stage1Trace.step curSlot q0 (hd :: tl) hv' piv hpiv hmin nextSlot rfl
          (ih _ hlt (t + 1) nextSlot _ _ rfl hstep))

noncomputable def buildStage1Trace {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (l : Fin k) (T : Fin k → G) {t : ℕ} (curSlot : Fin k)
    (q0 : SymPoly T t) (others : List (OtherTerm T t))
    (hv : ValidStage1 l T t curSlot q0 others) :
    Stage1Trace hG l T t curSlot q0 others :=
  buildStage1TraceAux hG l T (stage1Measure others) t curSlot q0 others rfl hv

namespace Stage1Trace

/-- Remaining number of Stage 1 steps in `tr`. -/
def numSteps {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)} :
    Stage1Trace hG l T t curSlot q0 others → ℕ
  | .done _ _ _ => 0
  | .step _ _ _ _ _ _ _ _ _ rest => rest.numSteps + 1

/-- Slot `m(t + s)` at relative step `s : ℕ` (clamped at final slot when `s ≥ numSteps`). -/
def slotAtNat {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)} :
    Stage1Trace hG l T t curSlot q0 others → ℕ → Fin k
  | .done curSlot _ _, _ => curSlot
  | .step curSlot _ _ _ _ _ _ _ _ _, 0 => curSlot
  | .step _ _ _ _ _ _ _ _ _ rest, s + 1 => rest.slotAtNat s

/-- Symbolic base target polynomial `q_0^{(t + s)}` for `s ≤ tr.numSteps`. -/
def q0AtNat {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)} :
    (tr : Stage1Trace hG l T t curSlot q0 others) →
      (s : ℕ) → s ≤ tr.numSteps → SymPoly T (t + s)
  | .done _ q0 _, 0, _ => q0
  | .done _ _ _, s + 1, hs => absurd hs (Nat.not_succ_le_zero s)
  | .step _ q0 _ _ _ _ _ _ _ _, 0, _ => q0
  | .step _ _ _ _ _ _ _ _ _ rest, s + 1, hs =>
      (by omega : (t + 1) + s = t + (s + 1)) ▸ rest.q0AtNat s (Nat.le_of_succ_le_succ hs)

@[simp] lemma slotAtNat_zero {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others) :
    tr.slotAtNat 0 = curSlot := by
  cases tr <;> rfl

lemma slotAtNat_ne_l {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others) (s : ℕ) :
    tr.slotAtNat s ≠ l := by
  induction tr generalizing s with
  | done curSlot q0 hv => exact hv.curSlot_ne
  | step curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    cases s with
    | zero => exact hv.curSlot_ne
    | succ s => exact ih s

lemma q0AtNat_u_z2 {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others) (s : ℕ) (hs : s ≤ tr.numSteps) :
    (tr.q0AtNat s hs).u = T l * (T (tr.slotAtNat s))⁻¹ ∧
    (tr.q0AtNat s hs).z2 = (⁅T l, T (tr.slotAtNat s)⁆)⁻¹ := by
  induction tr generalizing s with
  | done curSlot q0 hv =>
    cases s with
    | zero => exact ⟨hv.q0_u, hv.q0_z2⟩
    | succ s => exact absurd hs (Nat.not_succ_le_zero s)
  | @step t_cur curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    cases s with
    | zero => exact ⟨hv.q0_u, hv.q0_z2⟩
    | succ s =>
      have hs' : s ≤ rest.numSteps := Nat.le_of_succ_le_succ hs
      have hih := ih s hs'
      have hcast : ∀ {a b : ℕ} (hab : a = b) (p : SymPoly T a),
          (hab ▸ p).u = p.u ∧ (hab ▸ p).z2 = p.z2 := by
        intro a b hab p; subst hab; exact ⟨rfl, rfl⟩
      have heq_t : (t_cur + 1) + s = t_cur + (s + 1) := by omega
      change (heq_t ▸ rest.q0AtNat s hs').u = _ ∧ (heq_t ▸ rest.q0AtNat s hs').z2 = _
      rcases hcast heq_t (rest.q0AtNat s hs') with ⟨hu, hz2⟩
      exact ⟨hu.trans hih.1, hz2.trans hih.2⟩

/-- Once `slotAtNat` enters `NN`, it stays in `NN` for all remaining steps. -/
lemma slotAtNat_not_comm_mono {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others)
    {i j : ℕ} (hij : i ≤ j)
    (hi : ¬ Commute (T l) (T (tr.slotAtNat i))) :
    ¬ Commute (T l) (T (tr.slotAtNat j)) := by
  induction tr generalizing i j with
  | done curSlot q0 hv => exact hi
  | step curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    have hstep := hv.step hG hpiv hmin
    cases j with
    | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0; exact hi
    | succ j =>
      cases i with
      | zero =>
        have hnc_next : ¬ Commute (T l) (T nextSlot) := hSlot ▸ hstep.2.1 hi
        have hnc0 : ¬ Commute (T l) (T (rest.slotAtNat 0)) := by
          rw [rest.slotAtNat_zero]; exact hnc_next
        exact ih (Nat.zero_le j) hnc0
      | succ i =>
        exact ih (Nat.le_of_succ_le_succ hij) hi

/-- If an `NN`-slot is present in `others`, the final slot of `tr` must lie in `NN`. -/
lemma final_slot_not_comm_of_exists_N {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others)
    (mN : Fin k) (hmN : ¬ Commute (T l) (T mN)) (hex : ∃ β ∈ others, β.slot = mN) :
    ¬ Commute (T l) (T (tr.slotAtNat tr.numSteps)) := by
  induction tr with
  | done curSlot q0 hv =>
    rcases hex with ⟨β, hβ, _⟩
    cases hβ
  | step curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    have hstep := hv.step hG hpiv hmin
    change ¬ Commute (T l) (T (rest.slotAtNat rest.numSteps))
    by_cases hcomm_next : Commute (T l) (T nextSlot)
    · exact ih (hstep.2.2 mN hmN hex (hSlot ▸ hcomm_next))
    · have h0 : ¬ Commute (T l) (T (rest.slotAtNat 0)) := by
        rw [rest.slotAtNat_zero]; exact hcomm_next
      exact rest.slotAtNat_not_comm_mono (Nat.zero_le _) h0

end Stage1Trace

/-! ## Section 3: Analytic toolkit — Gowers positivity, Cauchy–Schwarz, Step 0, and Van der Corput -/

lemma mul_le_one_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

lemma finset_prod_le_one_nonneg {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ S, 0 ≤ g i) (hg1 : ∀ i ∈ S, g i ≤ 1) :
    ∏ i ∈ S, g i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hS0 : 0 ≤ ∏ i ∈ S, g i :=
      Finset.prod_nonneg fun i hi => hg0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_one_nonneg
      (hg0 a (Finset.mem_insert_self a S))
      (hg1 a (Finset.mem_insert_self a S))
      hS0
      (ih (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg1 i (Finset.mem_insert_of_mem hi)))

lemma integrable_sum_finset {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {ι : Type*} (S : Finset ι) (g : ι → X → E)
    (hg : ∀ i ∈ S, Integrable (g i) μ) :
    Integrable (fun x => ∑ i ∈ S, g i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a S, g i x) =
        (fun x => g a x + ∑ i ∈ S, g i x) := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma bochner_integral_sum_finset {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (S : Finset ι) (g : ι → X → E)
    (hg : ∀ i ∈ S, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ S, g i x) ∂μ = ∑ i ∈ S, ∫ x, g i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a S, g i x) =
        (fun x => g a x + ∑ i ∈ S, g i x) := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    have hadd : ∫ x, (g a x + ∑ i ∈ S, g i x) ∂μ =
        (∫ x, g a x ∂μ) + ∫ x, (∑ i ∈ S, g i x) ∂μ :=
      integral_add (hg a (Finset.mem_insert_self a S))
        (integrable_sum_finset S g fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [hadd, ih fun i hi => hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma complex_integral_re {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := by
  simpa using (Complex.reCLM.integral_comp_comm hf)

@[simp] lemma conjPow_zero (z : ℂ) : conjPow 0 z = z := by
  simp [conjPow]

@[simp] lemma conjPow_one (z : ℂ) : conjPow 1 z = starRingEnd ℂ z := by
  simp [conjPow]

@[simp] lemma conjPow_zero_right (k : ℕ) : conjPow k 0 = 0 := by
  unfold conjPow; split_ifs <;> simp

@[simp] lemma conjPow_one_right (k : ℕ) : conjPow k 1 = 1 := by
  unfold conjPow; split_ifs <;> simp

@[simp] lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow; split_ifs <;> simp

lemma conjPow_mul (k : ℕ) (z w : ℂ) : conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow; split_ifs <;> simp

lemma conjPow_prod {ι : Type*} (k : ℕ) (S : Finset ι) (f : ι → ℂ) :
    conjPow k (∏ i ∈ S, f i) = ∏ i ∈ S, conjPow k (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.prod_insert ha, conjPow_mul, ih, Finset.prod_insert ha]

lemma conjPow_add (a b : ℕ) (z : ℂ) : conjPow (a + b) z = conjPow a (conjPow b z) := by
  unfold conjPow
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, Nat.even_add]

lemma conjPow_add_two (k : ℕ) (z : ℂ) : conjPow (k + 2) z = conjPow k z := by
  rw [conjPow_add k 2 z]
  have h2 : Even (2 : ℕ) := by decide
  simp [conjPow, h2]

lemma star_conjPow (k : ℕ) (z : ℂ) : starRingEnd ℂ (conjPow k z) = conjPow (k + 1) z := by
  rw [add_comm k 1, conjPow_add 1 k z, conjPow_one]

lemma conjPow_succ_star (k : ℕ) (z : ℂ) :
    conjPow (k + 1) (starRingEnd ℂ z) = conjPow k z := by
  rw [← conjPow_one, ← conjPow_add, add_assoc, conjPow_add_two]

lemma integral_conjPow {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : ℕ) (f : X → ℂ) :
    ∫ x, conjPow k (f x) ∂μ = conjPow k (∫ x, f x ∂μ) := by
  unfold conjPow
  split_ifs
  · rfl
  · exact integral_conj

lemma measurable_conjPow {X : Type*} [MeasurableSpace X] (k : ℕ) {f : X → ℂ}
    (hf : Measurable f) : Measurable (fun x => conjPow k (f x)) := by
  unfold conjPow
  split_ifs
  · exact hf
  · exact continuous_star.measurable.comp hf

/-- Non-dependent vector append-last helper `(Fin q → α) → α → (Fin (q + 1) → α)`. -/
def snocVec {α : Type*} {q : ℕ} (v : Fin q → α) (x : α) : Fin (q + 1) → α :=
  fun i => if h : i.1 < q then v ⟨i.1, h⟩ else x

@[simp] lemma snocVec_castSucc {α : Type*} {q : ℕ} (v : Fin q → α) (x : α) (i : Fin q) :
    snocVec v x i.castSucc = v i := by
  dsimp [snocVec]
  split_ifs with h
  · rfl
  · exact absurd i.2 h

@[simp] lemma snocVec_last {α : Type*} {q : ℕ} (v : Fin q → α) (x : α) :
    snocVec v x (Fin.last q) = x := by
  dsimp [snocVec]
  split_ifs with h
  · exact absurd h (Nat.lt_irrefl q)
  · rfl

lemma snocVec_init_last {α : Type*} {q : ℕ} (w : Fin (q + 1) → α) :
    snocVec (fun i : Fin q => w i.castSucc) (w (Fin.last q)) = w := by
  funext i
  dsimp [snocVec]
  split_ifs with h
  · congr 1
  · congr 1; apply Fin.ext; dsimp [Fin.last]; omega

def snocVecEquiv (α : Type*) (q : ℕ) : ((Fin q → α) × α) ≃ (Fin (q + 1) → α) where
  toFun p := snocVec p.1 p.2
  invFun w := (fun i => w i.castSucc, w (Fin.last q))
  left_inv p := by
    rcases p with ⟨v, x⟩
    simp
  right_inv w := snocVec_init_last w

lemma bitWeight_snocVec {q : ℕ} (ω : Fin q → Bool) (b : Bool) :
    bitWeight (snocVec ω b) = bitWeight ω + if b then 1 else 0 := by
  unfold bitWeight
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  cases b <;> simp

lemma bitDot_snocVec {q : ℕ} (ω : Fin q → Bool) (b : Bool) (v : Fin (q + 1) → ℤ) :
    bitDot (snocVec ω b) v =
      bitDot ω (fun i => v i.castSucc) + if b then v (Fin.last q) else 0 := by
  unfold bitDot
  rw [Fin.sum_univ_castSucc]
  cases b <;> simp

lemma orderedBitProd_snocVec {G : Type*} [Group G] {n : ℕ}
    (d : Fin (n + 1) → G) (τ : Fin n → Bool) (b : Bool) :
    orderedBitProd d (snocVec τ b) =
      orderedBitProd (fun i => d i.castSucc) τ * (if b then d (Fin.last n) else 1) := by
  dsimp [orderedBitProd]
  have h1 : (fun i : Fin n => snocVec τ b i.castSucc) = τ := by
    funext i; exact snocVec_castSucc τ b i
  have h2 : snocVec τ b ⟨n, Nat.lt_succ_self n⟩ = b := snocVec_last τ b
  rw [h1, h2]
  rfl

lemma prod_boolCube_snocVec {M : Type*} [CommMonoid M] (q : ℕ)
    (F : (Fin (q + 1) → Bool) → M) :
    (∏ ω : Fin (q + 1) → Bool, F ω) =
      ∏ ω : Fin q → Bool, (F (snocVec ω false) * F (snocVec ω true)) := by
  rw [← (snocVecEquiv Bool q).prod_comp]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro ω _
  rw [Fintype.prod_bool, mul_comm]
  rfl

lemma sum_piFinset_snocVec {M : Type*} [AddCommMonoid M] (q : ℕ) (S : Finset ℤ)
    (F : (Fin (q + 1) → ℤ) → M) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin (q + 1) => S), F v) =
      ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => S), ∑ w ∈ S, F (snocVec v' w) := by
  classical
  let e := snocVecEquiv ℤ q
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun v _ => e.symm v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Fintype.mem_piFinset] at hv
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun i => hv i.castSucc, hv (Fin.last q)⟩
  · intro v₁ _ v₂ _ h
    exact e.symm.injective h
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨e p, ?_, e.left_inv p⟩
    rw [Fintype.mem_piFinset]
    intro i
    dsimp [e, snocVecEquiv, snocVec]
    split_ifs with hi
    · exact hp.1 ⟨i.1, hi⟩
    · exact hp.2
  · intro v _
    dsimp [e, snocVecEquiv]
    rw [snocVec_init_last]

/-! ### `gowersPow` real nonnegativity for all `q ≥ 1` and `gowersNorm` power identity -/

lemma gowersPow_one_eq {N : ℕ} (a : ℤ → ℂ) :
    gowersPow 1 N a = ((‖ergAvg N a‖ ^ 2 : ℝ) : ℂ) := by
  unfold gowersPow gowersInner ergAvg
  simp_rw [sum_piFinset_snocVec 0 (symBox N)]
  have hpi0 : Fintype.piFinset (fun _ : Fin 0 => symBox N) = {Fin.elim0} := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
  have hprod : ∀ (n w : ℤ),
      (∏ ω : Fin 1 → Bool,
        conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (snocVec Fin.elim0 w)))) =
      onInterval N a n * starRingEnd ℂ (onInterval N a (n + w)) := by
    intro n w
    rw [prod_boolCube_snocVec 0]
    have hu0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [hu0, Finset.prod_singleton]
    have hbw : bitWeight (Fin.elim0 : Fin 0 → Bool) = 0 := rfl
    have hbd : ∀ u : Fin 0 → ℤ, bitDot Fin.elim0 u = 0 := fun _ => rfl
    have hlast0 : snocVec (Fin.elim0 : Fin 0 → ℤ) w 0 = w := rfl
    simp [bitWeight_snocVec, bitDot_snocVec, hbw, hbd, hlast0]
  have hsum_n : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      (∑ v' ∈ Fintype.piFinset (fun _ : Fin 0 => symBox N),
        ∑ w ∈ symBox N,
          ∏ ω : Fin 1 → Bool,
            conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (snocVec v' w)))) =
      a n * ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), starRingEnd ℂ (a m) := by
    intro n hn
    rw [hpi0, Finset.sum_singleton]
    simp_rw [hprod]
    rw [Finset.mem_Icc] at hn
    have hon_n : onInterval N a n = a n := by simp [onInterval, hn.1, hn.2]
    rw [← Finset.mul_sum, hon_n]
    congr 1
    have hfilt : (∑ w ∈ symBox N, starRingEnd ℂ (onInterval N a (n + w))) =
        ∑ w ∈ (symBox N).filter (fun w => 1 ≤ n + w ∧ n + w ≤ (N : ℤ)),
          starRingEnd ℂ (a (n + w)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp [onInterval]
      split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun w _ => n + w) ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      exact Finset.mem_Icc.mpr hw.2
    · intro w₁ _ w₂ _ h
      linarith
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨m - n, ?_, by ring⟩
      rw [Finset.mem_filter, symBox, Finset.mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact ⟨by linarith, by linarith⟩
    · intro _ _; rfl
  have hmain :
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ v' ∈ Fintype.piFinset (fun _ : Fin 0 => symBox N),
          ∑ w ∈ symBox N,
            ∏ ω : Fin 1 → Bool,
              conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (snocVec v' w)))) =
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) *
        (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), starRingEnd ℂ (a m)) := by
    rw [Finset.sum_congr rfl hsum_n, ← Finset.sum_mul]
  rw [hmain]
  let E : ℂ := ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n
  have hNstar : starRingEnd ℂ (((N : ℂ))⁻¹) = ((N : ℂ))⁻¹ := by
    rw [map_inv₀, Complex.conj_natCast]
  have hE : ((N : ℂ) ^ (1 + 1))⁻¹ *
      ((∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) *
        (∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), starRingEnd ℂ (a m))) =
      E * starRingEnd ℂ E := by
    dsimp [E]
    rw [pow_two, mul_inv, map_mul, hNstar, map_sum]
    ring
  rw [hE, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma gowersPow_succ_eq (q N : ℕ) (a : ℤ → ℂ) :
    gowersPow (q + 1) N a =
      ((N : ℂ))⁻¹ * ∑ w ∈ symBox N,
        starRingEnd ℂ (gowersPow q N
          (fun m => onInterval N a (m + w) * starRingEnd ℂ (onInterval N a m))) := by
  unfold gowersPow gowersInner
  let b : ℤ → ℤ → ℂ := fun w m => onInterval N a (m + w) * starRingEnd ℂ (onInterval N a m)
  have hb_on : ∀ w m : ℤ, onInterval N (b w) m = b w m := by
    intro w m
    by_cases hm : 1 ≤ m ∧ m ≤ (N : ℤ) <;> simp [onInterval, b, hm]
  have hterm : ∀ (n : ℤ) (v' : Fin q → ℤ) (w : ℤ),
      (∏ ω : Fin (q + 1) → Bool,
        conjPow (bitWeight ω) (onInterval N a (n + bitDot ω (snocVec v' w)))) =
      starRingEnd ℂ (∏ ω : Fin q → Bool,
        conjPow (bitWeight ω) (onInterval N (b w) (n + bitDot ω v'))) := by
    intro n v' w
    rw [prod_boolCube_snocVec q, map_prod]
    apply Finset.prod_congr rfl
    intro ω _
    rw [hb_on, star_conjPow, bitWeight_snocVec, bitWeight_snocVec,
      bitDot_snocVec, bitDot_snocVec]
    dsimp [b]
    have h1 : bitDot ω (fun i : Fin q => snocVec v' w i.castSucc) = bitDot ω v' := by
      congr 1; funext i; exact snocVec_castSucc v' w i
    simp only [snocVec_last, h1, add_zero]
    change conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v')) *
        conjPow (bitWeight ω + 1) (onInterval N a (n + (bitDot ω v' + w))) =
      conjPow (bitWeight ω + 1)
        (onInterval N a (n + bitDot ω v' + w) * starRingEnd ℂ (onInterval N a (n + bitDot ω v')))
    rw [conjPow_mul, conjPow_succ_star, ← add_assoc n (bitDot ω v') w, mul_comm]
  have hsum_swap :
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin (q + 1) => symBox N),
          ∏ ω : Fin (q + 1) → Bool,
            conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v))) =
      ∑ w ∈ symBox N,
        starRingEnd ℂ
          (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
              ∏ ω : Fin q → Bool,
                conjPow (bitWeight ω) (onInterval N (b w) (n + bitDot ω v'))) := by
    calc (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ v ∈ Fintype.piFinset (fun _ : Fin (q + 1) => symBox N),
              ∏ ω : Fin (q + 1) → Bool,
                conjPow (bitWeight ω) (onInterval N a (n + bitDot ω v)))
        = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
              ∑ w ∈ symBox N,
                starRingEnd ℂ (∏ ω : Fin q → Bool,
                  conjPow (bitWeight ω) (onInterval N (b w) (n + bitDot ω v'))) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [sum_piFinset_snocVec q (symBox N)]
            refine Finset.sum_congr rfl fun v' _ =>
              Finset.sum_congr rfl fun w _ => hterm n v' w
      _ = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ w ∈ symBox N,
              ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                starRingEnd ℂ (∏ ω : Fin q → Bool,
                  conjPow (bitWeight ω) (onInterval N (b w) (n + bitDot ω v'))) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = ∑ w ∈ symBox N,
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
                starRingEnd ℂ (∏ ω : Fin q → Bool,
                  conjPow (bitWeight ω) (onInterval N (b w) (n + bitDot ω v'))) := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun w _ => ?_
            simp only [map_sum]
  rw [hsum_swap]
  have hNpow : ((N : ℂ) ^ (q + 1 + 1))⁻¹ = ((N : ℂ))⁻¹ * starRingEnd ℂ (((N : ℂ) ^ (q + 1))⁻¹) := by
    rw [pow_succ', mul_inv, map_inv₀, map_pow, Complex.conj_natCast]
  rw [hNpow, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← map_mul]

lemma gowersPow_im_zero_and_re_nonneg (s N : ℕ) (a : ℤ → ℂ) :
    (gowersPow (s + 1) N a).im = 0 ∧ 0 ≤ (gowersPow (s + 1) N a).re := by
  induction s generalizing a with
  | zero =>
    rw [gowersPow_one_eq]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  | succ s ih =>
    rw [gowersPow_succ_eq (s + 1) N a]
    have hN : (((N : ℂ))⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hN]
    have hsum : (∑ w ∈ symBox N,
        starRingEnd ℂ (gowersPow (s + 1) N
          (fun m => onInterval N a (m + w) * starRingEnd ℂ (onInterval N a m)))) =
        ((∑ w ∈ symBox N,
          (gowersPow (s + 1) N
            (fun m => onInterval N a (m + w) * starRingEnd ℂ (onInterval N a m))).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases ih (fun m => onInterval N a (m + w) * starRingEnd ℂ (onInterval N a m)) with ⟨him, _⟩
      apply Complex.ext <;> simp [him]
    rw [hsum, ← Complex.ofReal_mul]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact (ih _).2

lemma gowersNorm_pow_eq (s N : ℕ) (a : ℤ → ℂ) :
    (gowersNorm (s + 1) N a) ^ (2 ^ (s + 1)) = (gowersPow (s + 1) N a).re := by
  unfold gowersNorm
  have hre : 0 ≤ (gowersPow (s + 1) N a).re := (gowersPow_im_zero_and_re_nonneg s N a).2
  rw [max_eq_right hre, ← Real.rpow_natCast, ← Real.rpow_mul hre]
  have hne : ((2 ^ (s + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, Real.rpow_one]

lemma gowersNorm_one_sq_eq (N : ℕ) (a : ℤ → ℂ) :
    (gowersNorm 1 N a) ^ 2 = ‖ergAvg N a‖ ^ 2 := by
  have h := gowersNorm_pow_eq 0 N a
  rw [gowersPow_one_eq, Complex.ofReal_re] at h
  simpa using h

/-! ### Elementary Cauchy–Schwarz, `avgSymBox` concavity, and `MPSystem` invariance -/

lemma symBox_card {N : ℕ} (hN : 1 ≤ N) :
    (symBox N).card = 2 * N - 1 := by
  simp only [symBox, Int.card_Ioo]
  omega

lemma symBox_card_cast {N : ℕ} (hN : 1 ≤ N) :
    ((symBox N).card : ℝ) = 2 * (N : ℝ) - 1 := by
  rw [symBox_card hN, Nat.cast_sub (by omega), Nat.cast_mul]
  norm_num

lemma two_mul_sub_one_pos {N : ℕ} (hN : 1 ≤ N) :
    (0 : ℝ) < 2 * (N : ℝ) - 1 := by
  have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  linarith

lemma symBox_nonempty {N : ℕ} (hN : 1 ≤ N) :
    (symBox N).Nonempty := by
  refine ⟨0, ?_⟩
  simp only [symBox, Finset.mem_Ioo]
  omega

lemma finset_avg_sq_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (g : ι → ℝ) :
    ((S.card : ℝ)⁻¹ * ∑ i ∈ S, g i) ^ 2 ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, (g i) ^ 2 := by
  have hc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let m : ℝ := (S.card : ℝ)⁻¹ * ∑ i ∈ S, g i
  have hsum : ∑ i ∈ S, g i = (S.card : ℝ) * m := by
    dsimp [m]; rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hnonneg : 0 ≤ ∑ i ∈ S, (g i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : ∑ i ∈ S, (g i - m) ^ 2 = (∑ i ∈ S, (g i) ^ 2) - (S.card : ℝ) * m ^ 2 := by
    have h1 : ∀ i, (g i - m) ^ 2 = (g i) ^ 2 - 2 * m * g i + m ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hsum]
    ring
  rw [hexp] at hnonneg
  have hle : (S.card : ℝ) * m ^ 2 ≤ ∑ i ∈ S, (g i) ^ 2 := by linarith
  calc m ^ 2 = (S.card : ℝ)⁻¹ * ((S.card : ℝ) * m ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    _ ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, (g i) ^ 2 :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)

lemma finset_avg_sqrt_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (g : ι → ℝ)
    (hg : ∀ i ∈ S, 0 ≤ g i) :
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, Real.sqrt (g i) ≤
      Real.sqrt ((S.card : ℝ)⁻¹ * ∑ i ∈ S, g i) := by
  rw [← Real.sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  refine le_trans (finset_avg_sq_le S hS (fun i => Real.sqrt (g i))) ?_
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)

lemma avgSymBox_nonneg {m N : ℕ} (hN : 1 ≤ N) {F : (Fin m → ℤ) → ℝ}
    (hF : ∀ h, 0 ≤ F h) : 0 ≤ avgSymBox N F := by
  unfold avgSymBox
  have hpos := two_mul_sub_one_pos hN
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hpos.le m)) (Finset.sum_nonneg fun h _ => hF h)

lemma avgSymBox_mono {m N : ℕ} (hN : 1 ≤ N) {F G : (Fin m → ℤ) → ℝ}
    (hFG : ∀ h ∈ Fintype.piFinset (fun _ : Fin m => symBox N), F h ≤ G h) :
    avgSymBox N F ≤ avgSymBox N G := by
  unfold avgSymBox
  have hpos := two_mul_sub_one_pos hN
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hFG) (inv_nonneg.mpr (pow_nonneg hpos.le m))

lemma avgSymBox_const_mul {m N : ℕ} (c : ℝ) (F : (Fin m → ℤ) → ℝ) :
    avgSymBox N (fun h => c * F h) = c * avgSymBox N F := by
  unfold avgSymBox
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ c, mul_assoc]

lemma avgSymBox_snoc {m N : ℕ} (F : (Fin (m + 1) → ℤ) → ℝ) :
    avgSymBox N F =
      avgSymBox N (fun h : Fin m → ℤ =>
        (2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N, F (snocVec h a)) := by
  unfold avgSymBox
  rw [sum_piFinset_snocVec m (symBox N), pow_succ, mul_inv, mul_assoc, Finset.mul_sum]

lemma avgSymBox_sqrt_le {m N : ℕ} (hN : 1 ≤ N) (F : (Fin m → ℤ) → ℝ)
    (hF : ∀ h, 0 ≤ F h) :
    avgSymBox N (fun h => Real.sqrt (F h)) ≤ Real.sqrt (avgSymBox N F) := by
  let S := Fintype.piFinset (fun _ : Fin m => symBox N)
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro _
    simp only [symBox, Finset.mem_Ioo]
    omega
  have hcard : (S.card : ℝ) = (2 * (N : ℝ) - 1) ^ m := by
    dsimp [S]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, symBox_card_cast hN]
  unfold avgSymBox
  change ((2 * (N : ℝ) - 1) ^ m)⁻¹ * ∑ h ∈ S, Real.sqrt (F h) ≤
    Real.sqrt (((2 * (N : ℝ) - 1) ^ m)⁻¹ * ∑ h ∈ S, F h)
  rw [← hcard]
  exact finset_avg_sqrt_le S hS_ne F (fun h _ => hF h)

lemma avgSymBox_rpow_two_neg_le {m N : ℕ} (hN : 1 ≤ N) (r : ℕ)
    (F : (Fin m → ℤ) → ℝ) (hF : ∀ h, 0 ≤ F h) :
    avgSymBox N (fun h => (F h) ^ ((2 : ℝ) ^ (-(r : ℤ)))) ≤
      (avgSymBox N F) ^ ((2 : ℝ) ^ (-(r : ℤ))) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hexp : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(r : ℤ)) * ((1 : ℝ) / 2) := by
      have h1 : (-((r + 1 : ℕ) : ℤ)) = -(r : ℤ) + (-1 : ℤ) := by omega
      rw [h1, zpow_add₀ (by norm_num)]
      norm_num
    have hpt : ∀ h, (F h) ^ ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) =
        Real.sqrt ((F h) ^ ((2 : ℝ) ^ (-(r : ℤ)))) := by
      intro h
      rw [hexp, Real.rpow_mul (hF h), ← Real.sqrt_eq_rpow]
    simp_rw [hpt]
    calc avgSymBox N (fun h => Real.sqrt ((F h) ^ ((2 : ℝ) ^ (-(r : ℤ)))))
        ≤ Real.sqrt (avgSymBox N (fun h => (F h) ^ ((2 : ℝ) ^ (-(r : ℤ))))) :=
          avgSymBox_sqrt_le hN _ (fun h => Real.rpow_nonneg (hF h) _)
      _ ≤ Real.sqrt ((avgSymBox N F) ^ ((2 : ℝ) ^ (-(r : ℤ)))) :=
          Real.sqrt_le_sqrt ih
      _ = (avgSymBox N F) ^ ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (avgSymBox_nonneg hN hF), ← hexp]

/-- `MPSystem` transformations as `MeasurableEquiv`s. -/
def mpActEquiv {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (g : G) : X ≃ᵐ X where
  toFun := S.act g
  invFun := S.act g⁻¹
  left_inv x := by rw [← S.act_mul, inv_mul_cancel, S.act_one]
  right_inv x := by rw [← S.act_mul, mul_inv_cancel, S.act_one]
  measurable_toFun := (S.mp g).measurable
  measurable_invFun := (S.mp g⁻¹).measurable

lemma mpSystem_integral_act {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (g : G) (F : X → ℂ) :
    ∫ x, F (S.act g x) ∂μ = ∫ x, F x ∂μ :=
  (S.mp g).integral_comp (mpActEquiv S g).measurableEmbedding F

lemma integrable_of_measurable_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : X → E} (hgm : Measurable g) {C : ℝ} (hgb : ∀ x, ‖g x‖ ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall hgb)

lemma prob_integral_norm_le_sqrt_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℂ} (hgm : Measurable g) {C : ℝ}
    (hgb : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, ‖g x‖ ∂μ ≤ Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  let u : X → ℝ := fun x => ‖g x‖
  have hum : Measurable u := hgm.norm
  have hu_int : Integrable u μ :=
    integrable_of_measurable_bdd hum (C := max C 0) (fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact le_trans (hgb x) (le_max_left _ _))
  have hu2_int : Integrable (fun x => (u x) ^ 2) μ :=
    integrable_of_measurable_bdd (hum.pow_const 2) (C := (max C 0) ^ 2) (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hgb x) (le_max_left _ _)) 2)
  let m : ℝ := ∫ x, u x ∂μ
  have hm_nonneg : 0 ≤ m := integral_nonneg fun x => norm_nonneg _
  have h0 : 0 ≤ ∫ x, (u x - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∫ x, (u x - m) ^ 2 ∂μ = (∫ x, (u x) ^ 2 ∂μ) - m ^ 2 := by
    have hEq : (fun x => (u x - m) ^ 2) =
        (fun x => ((u x) ^ 2 - 2 * m * u x) + m ^ 2) := by
      funext x; ring
    have hadd : ∫ x, (((u x) ^ 2 - 2 * m * u x) + m ^ 2) ∂μ =
        (∫ x, ((u x) ^ 2 - 2 * m * u x) ∂μ) + ∫ x, m ^ 2 ∂μ :=
      integral_add (hu2_int.sub (hu_int.const_mul (2 * m))) (integrable_const (m ^ 2))
    have hsub : ∫ x, ((u x) ^ 2 - 2 * m * u x) ∂μ =
        (∫ x, (u x) ^ 2 ∂μ) - ∫ x, (2 * m * u x) ∂μ :=
      integral_sub hu2_int (hu_int.const_mul (2 * m))
    rw [hEq, hadd, hsub, integral_const_mul, integral_const]
    have hprob : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [hprob, smul_eq_mul, one_mul]
    change (∫ x, (u x) ^ 2 ∂μ) - 2 * m * m + m ^ 2 = _
    ring
  rw [hexp] at h0
  change m ≤ Real.sqrt (∫ x, (u x) ^ 2 ∂μ)
  rw [← Real.sqrt_sq hm_nonneg]
  exact Real.sqrt_le_sqrt (by linarith)

/-! ### Reusable Van der Corput step lemmas (`vdc_cs_step` and `vdc_final_step`) -/

def shiftInter (I : Finset ℤ) (a : ℤ) : Finset ℤ :=
  I.filter (fun n => n + a ∈ I)

lemma shiftInter_subset {I : Finset ℤ} (a : ℤ) : shiftInter I a ⊆ I :=
  Finset.filter_subset _ I

lemma card_Icc_one_N {N : ℕ} : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
  simp

lemma shiftInter_card_le {N : ℕ} {I : Finset ℤ}
    (hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (a : ℤ) :
    (shiftInter I a).card ≤ N := by
  calc (shiftInter I a).card ≤ I.card := Finset.card_le_card (shiftInter_subset a)
    _ ≤ (Finset.Icc (1 : ℤ) (N : ℤ)).card := Finset.card_le_card hI
    _ = N := card_Icc_one_N

lemma inv_sq_mul_N_box {N : ℕ} (hN : 1 ≤ N) (S : ℝ) :
    ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * S) =
      ((2 * (N : ℝ) - 1) / (N : ℝ)) * ((2 * (N : ℝ) - 1)⁻¹ * S) := by
  have h1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : 2 * (N : ℝ) - 1 ≠ 0 := (two_mul_sub_one_pos hN).ne'
  calc ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * S)
      = ((N : ℝ)⁻¹ * (N : ℝ)) * ((N : ℝ)⁻¹ * ((2 * (N : ℝ) - 1) * ((2 * (N : ℝ) - 1)⁻¹ * S))) := by
          rw [pow_two, mul_inv, mul_inv_cancel_left₀ h2]; ring
    _ = ((2 * (N : ℝ) - 1) / (N : ℝ)) * ((2 * (N : ℝ) - 1)⁻¹ * S) := by
          rw [inv_mul_cancel₀ h1, one_mul, div_eq_mul_inv]; ring

lemma vdc_identity {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {N : ℕ} {I : Finset ℤ}
    (hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (Ψ : ℤ → X → ℂ)
    (hΨm : ∀ n ∈ I, Measurable (Ψ n))
    (hΨb : ∀ n ∈ I, ∀ y, ‖Ψ n y‖ ≤ 1)
    (p : ℤ → G) :
    ∫ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I, Ψ n y‖ ^ 2 ∂μ =
      ((N : ℝ) ^ 2)⁻¹ *
        ∑ a ∈ symBox N,
          (∫ z, (∑ n ∈ shiftInter I a,
            starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
              Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ).re := by
  have := S.isProb
  have hpt : ∀ y : X,
      ‖((N : ℂ))⁻¹ * ∑ n ∈ I, Ψ n y‖ ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ *
          ∑ a ∈ symBox N, ∑ n ∈ shiftInter I a,
            (starRingEnd ℂ (Ψ n y) * Ψ (n + a) y).re := by
    intro y
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    congr 1
    have hsq : ‖∑ n ∈ I, Ψ n y‖ ^ 2 =
        (starRingEnd ℂ (∑ n ∈ I, Ψ n y) * (∑ m ∈ I, Ψ m y)).re := by
      rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [hsq, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    rw [← Finset.sum_product']
    have hsig : (∑ a ∈ symBox N, ∑ n ∈ shiftInter I a, (starRingEnd ℂ (Ψ n y) * Ψ (n + a) y).re) =
        ∑ s ∈ (symBox N).sigma (fun a => shiftInter I a),
          (starRingEnd ℂ (Ψ s.2 y) * Ψ (s.2 + s.1) y).re :=
      (Finset.sum_sigma (symBox N) (fun a => shiftInter I a)
        (fun s : Σ _ : ℤ, ℤ => (starRingEnd ℂ (Ψ s.2 y) * Ψ (s.2 + s.1) y).re)).symm
    rw [hsig]
    refine Finset.sum_bij (fun q _ => ⟨q.2 - q.1, q.1⟩) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_product] at hq
      have hq1 := Finset.mem_Icc.mp (hI hq.1)
      have hq2 := Finset.mem_Icc.mp (hI hq.2)
      rw [Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · simp only [symBox, Finset.mem_Ioo]; omega
      · simp only [shiftInter, Finset.mem_filter]
        exact ⟨hq.1, by simpa [add_sub_cancel] using hq.2⟩
    · intro q₁ _ q₂ _ h
      rw [Sigma.mk.inj_iff] at h
      rcases h with ⟨h1, h2⟩
      have h2' : q₁.1 = q₂.1 := eq_of_heq h2
      ext
      · exact h2'
      · linarith
    · intro s hs
      rw [Finset.mem_sigma] at hs
      rcases s with ⟨a, n⟩
      rcases Finset.mem_filter.mp hs.2 with ⟨hn, hna⟩
      refine ⟨(n, n + a), Finset.mem_product.mpr ⟨hn, hna⟩, ?_⟩
      simp
    · intro q _
      simp [add_sub_cancel]
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  have hint_pair : ∀ (a : ℤ) (n : ℤ), n ∈ shiftInter I a →
      Integrable (fun y => starRingEnd ℂ (Ψ n y) * Ψ (n + a) y) μ := by
    intro a n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnaI⟩
    refine integrable_of_measurable_bdd
      ((continuous_star.measurable.comp (hΨm n hnI)).mul (hΨm (n + a) hnaI)) (C := 1) fun y => ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_one_nonneg (norm_nonneg _) (hΨb n hnI y) (norm_nonneg _) (hΨb (n + a) hnaI y)
  have hint_re : ∀ (a : ℤ) (n : ℤ), n ∈ shiftInter I a →
      Integrable (fun y => (starRingEnd ℂ (Ψ n y) * Ψ (n + a) y).re) μ :=
    fun a n hn => (hint_pair a n hn).re
  rw [bochner_integral_sum_finset _ _
    (fun a _ => integrable_sum_finset _ _ fun n hn => hint_re a n hn)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bochner_integral_sum_finset _ _ fun n hn => hint_re a n hn]
  have hcov : ∀ n ∈ shiftInter I a,
      ∫ y, (starRingEnd ℂ (Ψ n y) * Ψ (n + a) y).re ∂μ =
        (∫ z, starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
          Ψ (n + a) (S.act ((p n)⁻¹) z) ∂μ).re := by
    intro n hn
    rw [complex_integral_re (hint_pair a n hn), ← mpSystem_integral_act S ((p n)⁻¹)]
  rw [Finset.sum_congr rfl hcov, ← Complex.re_sum,
    ← bochner_integral_sum_finset _ _ (fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnaI⟩
      refine integrable_of_measurable_bdd
        ((continuous_star.measurable.comp ((hΨm n hnI).comp (S.mp _).measurable)).mul
          ((hΨm (n + a) hnaI).comp (S.mp _).measurable)) (C := 1) fun z => ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_one_nonneg (norm_nonneg _) (hΨb n hnI _) (norm_nonneg _) (hΨb (n + a) hnaI _))]

/-- Intermediate Van der Corput + Cauchy–Schwarz step (`L²² ≤ 2 * sqrt(𝔼_a L²²)`). -/
lemma vdc_cs_step {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {N : ℕ} (hN : 1 ≤ N) {I : Finset ℤ}
    (hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (Ψ : ℤ → X → ℂ)
    (hΨm : ∀ n ∈ I, Measurable (Ψ n))
    (hΨb : ∀ n ∈ I, ∀ y, ‖Ψ n y‖ ≤ 1)
    (p : ℤ → G)
    (W : ℤ → X → ℂ) (Φ : ℤ → ℤ → X → ℂ)
    (hWb : ∀ a ∈ symBox N, ∀ z, ‖W a z‖ ≤ 1)
    (hΦm : ∀ a ∈ symBox N, ∀ n ∈ shiftInter I a, Measurable (Φ a n))
    (hΦb : ∀ a ∈ symBox N, ∀ n ∈ shiftInter I a, ∀ z, ‖Φ a n z‖ ≤ 1)
    (hsplit : ∀ a ∈ symBox N, ∀ n ∈ shiftInter I a, ∀ z,
      starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) * Ψ (n + a) (S.act ((p n)⁻¹) z) =
        W a z * Φ a n z) :
    ∫ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I, Ψ n y‖ ^ 2 ∂μ ≤
      2 * Real.sqrt
        ((2 * (N : ℝ) - 1)⁻¹ *
          ∑ a ∈ symBox N,
            ∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ) := by
  have := S.isProb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [vdc_identity S hI Ψ hΨm hΨb p]
  have hterm_le : ∀ a ∈ symBox N,
      (∫ z, (∑ n ∈ shiftInter I a,
        starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
          Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ).re ≤
      (N : ℝ) * Real.sqrt (∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ) := by
    intro a ha
    let A : X → ℂ := fun z => ((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z
    have hEq_pt : ∀ z, (∑ n ∈ shiftInter I a,
        starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) * Ψ (n + a) (S.act ((p n)⁻¹) z)) =
        (N : ℂ) * (W a z * A z) := by
      intro z
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [A]
      calc (∑ n ∈ shiftInter I a,
              starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) * Ψ (n + a) (S.act ((p n)⁻¹) z))
          = ∑ n ∈ shiftInter I a, W a z * Φ a n z :=
              Finset.sum_congr rfl fun n hn => hsplit a ha n hn z
        _ = W a z * ∑ n ∈ shiftInter I a, Φ a n z := (Finset.mul_sum _ _ _).symm
        _ = (N : ℂ) * (W a z * (((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z)) := by
              rw [← mul_assoc, mul_comm (N : ℂ) (W a z), mul_assoc, ← mul_assoc (N : ℂ),
                mul_inv_cancel₀ hNne, one_mul]
    have hAm : Measurable A :=
      (Finset.measurable_sum _ fun n hn => hΦm a ha n hn).const_mul _
    have hAb : ∀ z, ‖A z‖ ≤ 1 := by
      intro z
      dsimp [A]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
      have hsum1 : ∑ n ∈ shiftInter I a, ‖Φ a n z‖ ≤ (N : ℝ) := by
        calc ∑ n ∈ shiftInter I a, ‖Φ a n z‖
            ≤ ∑ _n ∈ shiftInter I a, (1 : ℝ) := Finset.sum_le_sum fun n hn => hΦb a ha n hn z
          _ = ((shiftInter I a).card : ℝ) := by simp
          _ ≤ (N : ℝ) := Nat.cast_le.mpr (shiftInter_card_le hI a)
      calc (N : ℝ)⁻¹ * ∑ n ∈ shiftInter I a, ‖Φ a n z‖
          ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hNpos.ne'
    calc (∫ z, (∑ n ∈ shiftInter I a,
            starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
              Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ).re
        ≤ ‖∫ z, (∑ n ∈ shiftInter I a,
            starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
              Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ‖ := Complex.re_le_norm _
      _ ≤ ∫ z, ‖∑ n ∈ shiftInter I a,
            starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
              Ψ (n + a) (S.act ((p n)⁻¹) z)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ z, ‖(N : ℂ) * (W a z * A z)‖ ∂μ := by simp_rw [hEq_pt]
      _ = (N : ℝ) * ∫ z, ‖W a z * A z‖ ∂μ := by
            simp_rw [norm_mul, Complex.norm_natCast]
            rw [integral_const_mul]
      _ ≤ (N : ℝ) * ∫ z, ‖A z‖ ∂μ := by
            refine mul_le_mul_of_nonneg_left ?_ hNpos.le
            refine integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_of_measurable_bdd hAm.norm (C := 1) fun z => by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hAb z)
              (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hWb a ha z)
      _ ≤ (N : ℝ) * Real.sqrt (∫ z, ‖A z‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left (prob_integral_norm_le_sqrt_L2 hAm hAb) hNpos.le
  calc ((N : ℝ) ^ 2)⁻¹ *
        ∑ a ∈ symBox N,
          (∫ z, (∑ n ∈ shiftInter I a,
            starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
              Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ).re
      ≤ ((N : ℝ) ^ 2)⁻¹ *
          ∑ a ∈ symBox N,
            (N : ℝ) * Real.sqrt (∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = ((2 * (N : ℝ) - 1) / (N : ℝ)) *
          (((symBox N).card : ℝ)⁻¹ *
            ∑ a ∈ symBox N,
              Real.sqrt (∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ)) := by
        rw [← Finset.mul_sum, symBox_card_cast hN, inv_sq_mul_N_box hN]
    _ ≤ 2 *
          Real.sqrt (((symBox N).card : ℝ)⁻¹ *
            ∑ a ∈ symBox N,
              ∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ) := by
        have hrat : (2 * (N : ℝ) - 1) / (N : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hNpos]; linarith
        refine mul_le_mul hrat
          (finset_avg_sqrt_le (symBox N) (symBox_nonempty hN) _ fun a _ =>
            integral_nonneg fun _ => sq_nonneg _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
          (by norm_num)
    _ = 2 * Real.sqrt
          ((2 * (N : ℝ) - 1)⁻¹ *
            ∑ a ∈ symBox N,
              ∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ) := by
        rw [symBox_card_cast hN]

/-- Terminal Van der Corput step when the shifted product `K a z` is independent of `n`. -/
lemma vdc_final_step {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {N : ℕ} (hN : 1 ≤ N) {I : Finset ℤ}
    (hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (Ψ : ℤ → X → ℂ)
    (hΨm : ∀ n ∈ I, Measurable (Ψ n))
    (hΨb : ∀ n ∈ I, ∀ y, ‖Ψ n y‖ ≤ 1)
    (p : ℤ → G)
    (K : ℤ → X → ℂ)
    (hsplit : ∀ a ∈ symBox N, ∀ n ∈ shiftInter I a, ∀ z,
      starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) * Ψ (n + a) (S.act ((p n)⁻¹) z) = K a z) :
    ∫ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I, Ψ n y‖ ^ 2 ∂μ ≤
      2 * ((2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N, ‖∫ z, K a z ∂μ‖) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [vdc_identity S hI Ψ hΨm hΨb p]
  have hterm_le : ∀ a ∈ symBox N,
      (∫ z, (∑ n ∈ shiftInter I a,
        starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
          Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ).re ≤
      (N : ℝ) * ‖∫ z, K a z ∂μ‖ := by
    intro a ha
    have hEq : (fun z => ∑ n ∈ shiftInter I a,
        starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) * Ψ (n + a) (S.act ((p n)⁻¹) z)) =
        (fun z => ((shiftInter I a).card : ℂ) * K a z) := by
      funext z
      rw [Finset.sum_congr rfl fun n hn => hsplit a ha n hn z, Finset.sum_const, nsmul_eq_mul]
    calc (∫ z, (∑ n ∈ shiftInter I a,
            starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
              Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ).re
        ≤ ‖∫ z, (∑ n ∈ shiftInter I a,
            starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
              Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ‖ := Complex.re_le_norm _
      _ = ‖∫ z, ((shiftInter I a).card : ℂ) * K a z ∂μ‖ := by rw [hEq]
      _ = ((shiftInter I a).card : ℝ) * ‖∫ z, K a z ∂μ‖ := by
            rw [integral_const_mul, norm_mul, Complex.norm_natCast]
      _ ≤ (N : ℝ) * ‖∫ z, K a z ∂μ‖ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shiftInter_card_le hI a)) (norm_nonneg _)
  calc ((N : ℝ) ^ 2)⁻¹ *
        ∑ a ∈ symBox N,
          (∫ z, (∑ n ∈ shiftInter I a,
            starRingEnd ℂ (Ψ n (S.act ((p n)⁻¹) z)) *
              Ψ (n + a) (S.act ((p n)⁻¹) z)) ∂μ).re
      ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ a ∈ symBox N, (N : ℝ) * ‖∫ z, K a z ∂μ‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = ((2 * (N : ℝ) - 1) / (N : ℝ)) *
          ((2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N, ‖∫ z, K a z ∂μ‖) := by
        rw [← Finset.mul_sum, inv_sq_mul_N_box hN]
    _ ≤ 2 * ((2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N, ‖∫ z, K a z ∂μ‖) := by
        have hrat : (2 * (N : ℝ) - 1) / (N : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hNpos]; linarith
        exact mul_le_mul_of_nonneg_right hrat
          (mul_nonneg (inv_nonneg.mpr (two_mul_sub_one_pos hN).le)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-! ### Step 0 reduction and universal weight elimination -/

def activeInterval {q : ℕ} (N : ℕ) (v : Fin q → ℤ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (N : ℤ)).filter
    (fun n => ∀ ω : Fin q → Bool, 1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ))

lemma activeInterval_subset {q N : ℕ} (v : Fin q → ℤ) :
    activeInterval N v ⊆ Finset.Icc (1 : ℤ) (N : ℤ) :=
  Finset.filter_subset _ _

noncomputable def cubeFunc {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {q : ℕ} (g : G) (f : X → ℂ) (v : Fin q → ℤ) (y : X) : ℂ :=
  ∏ ω : Fin q → Bool, conjPow (bitWeight ω) (f (S.act (g ^ (bitDot ω v)) y))

lemma measurable_cubeFunc {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {q : ℕ} (g : G) {f : X → ℂ} (hf : Measurable f)
    (v : Fin q → ℤ) :
    Measurable (cubeFunc S g f v) :=
  Finset.measurable_prod _ fun _ _ =>
    measurable_conjPow _ (hf.comp (S.mp _).measurable)

lemma norm_cubeFunc_le_one {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {q : ℕ} (g : G) {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (v : Fin q → ℤ) (y : X) :
    ‖cubeFunc S g f v y‖ ≤ 1 := by
  unfold cubeFunc
  rw [norm_prod]
  refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun _ _ => ?_
  rw [norm_conjPow]
  exact hf _

/-- Step 0 initial change of variables (`y = T_{m₀}^n x`) and Cauchy–Schwarz bound (eq. (27)). -/
lemma step0_bound {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k : ℕ} (T : Fin k → G) (f : Fin k → X → ℂ)
    (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (l m₀ : Fin k) (hm₀ : m₀ ≠ l)
    (s N : ℕ) (hN : 1 ≤ N) :
    ∫ x, (gowersNorm (s + 1) N (orbitProd S T f x)) ^ (2 ^ (s + 1)) ∂μ ≤
      (2 : ℝ) ^ (s + 1) *
        Real.sqrt
          (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
            ∫ y, ‖((N : ℂ))⁻¹ *
              ∑ n ∈ activeInterval N v,
                cubeFunc S (T l) (f l) v (S.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
                  (∏ m ∈ (Finset.univ.erase l).erase m₀,
                    cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y))‖ ^ 2 ∂μ)) := by
  have := S.isProb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  simp_rw [gowersNorm_pow_eq]
  have hprod_cube : ∀ (x : X) (v : Fin (s + 1) → ℤ) (n : ℤ),
      (∏ ω : Fin (s + 1) → Bool,
        conjPow (bitWeight ω) (onInterval N (orbitProd S T f x) (n + bitDot ω v))) =
      if (∀ ω : Fin (s + 1) → Bool, 1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ)) then
        ∏ m : Fin k, cubeFunc S (T m) (f m) v (S.act ((T m) ^ n) x)
      else 0 := by
    intro x v n
    by_cases hcond : ∀ ω : Fin (s + 1) → Bool, 1 ≤ n + bitDot ω v ∧ n + bitDot ω v ≤ (N : ℤ)
    · rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      have hon : ∀ ω : Fin (s + 1) → Bool,
          onInterval N (orbitProd S T f x) (n + bitDot ω v) =
            orbitProd S T f x (n + bitDot ω v) := by
        intro ω; dsimp [onInterval]; simp [hcond ω]
      simp_rw [hon]
      unfold orbitProd cubeFunc
      simp_rw [conjPow_prod]
      rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin (s + 1) → Bool)))
        (t := (Finset.univ : Finset (Fin k)))]
      refine Finset.prod_congr rfl fun m _ =>
        Finset.prod_congr rfl fun ω _ => ?_
      rw [add_comm n (bitDot ω v), zpow_add, S.act_mul]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
      have hex : ∃ ω₀ : Fin (s + 1) → Bool,
          ¬ (1 ≤ n + bitDot ω₀ v ∧ n + bitDot ω₀ v ≤ (N : ℤ)) := by
        by_contra hnot
        exact hcond fun ω => not_not.mp fun hnw => hnot ⟨ω, hnw⟩
      rcases hex with ⟨ω₀, hω₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ ω₀) ?_
      have hon0 : onInterval N (orbitProd S T f x) (n + bitDot ω₀ v) = 0 := by
        dsimp [onInterval]; simp [hω₀]
      rw [hon0, conjPow_zero_right]
  have hgp_eq : ∀ x : X,
      gowersPow (s + 1) N (orbitProd S T f x) =
        ((N : ℂ) ^ (s + 2))⁻¹ *
          ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
            ∑ n ∈ activeInterval N v,
              ∏ m : Fin k, cubeFunc S (T m) (f m) v (S.act ((T m) ^ n) x) := by
    intro x
    unfold gowersPow gowersInner
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [hprod_cube x v]
    rw [← Finset.sum_filter]
    rfl
  simp_rw [hgp_eq]
  have hint_term : ∀ (v : Fin (s + 1) → ℤ) (n : ℤ),
      Integrable (fun x => ∏ m : Fin k, cubeFunc S (T m) (f m) v (S.act ((T m) ^ n) x)) μ := by
    intro v n
    refine integrable_of_measurable_bdd
      (Finset.measurable_prod _ fun m _ =>
        (measurable_cubeFunc S (T m) (hfm m) v).comp (S.mp _).measurable) (C := 1) fun x => ?_
    rw [norm_prod]
    exact finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun m _ =>
      norm_cubeFunc_le_one S (T m) (hfb m) v _
  have hint_all : Integrable
      (fun x => ((N : ℂ) ^ (s + 2))⁻¹ *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
          ∑ n ∈ activeInterval N v,
            ∏ m : Fin k, cubeFunc S (T m) (f m) v (S.act ((T m) ^ n) x)) μ :=
    (integrable_sum_finset _ _ fun v _ =>
      integrable_sum_finset _ _ fun n _ => hint_term v n).const_mul _
  rw [complex_integral_re hint_all]
  refine le_trans (Complex.re_le_norm _) ?_
  rw [integral_const_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    bochner_integral_sum_finset _ _ (fun v _ =>
      integrable_sum_finset _ _ fun n _ => hint_term v n)]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  let Av : (Fin (s + 1) → ℤ) → X → ℂ := fun v y =>
    ((N : ℂ))⁻¹ * ∑ n ∈ activeInterval N v,
      cubeFunc S (T l) (f l) v (S.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
        (∏ m ∈ (Finset.univ.erase l).erase m₀,
          cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y))
  have hv_bound : ∀ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
      ‖∫ x, (∑ n ∈ activeInterval N v,
        ∏ m : Fin k, cubeFunc S (T m) (f m) v (S.act ((T m) ^ n) x)) ∂μ‖ ≤
      (N : ℝ) * Real.sqrt (∫ y, ‖Av v y‖ ^ 2 ∂μ) := by
    intro v _
    rw [bochner_integral_sum_finset _ _ fun n _ => hint_term v n]
    have hcov : ∀ n ∈ activeInterval N v,
        ∫ x, (∏ m : Fin k, cubeFunc S (T m) (f m) v (S.act ((T m) ^ n) x)) ∂μ =
          ∫ y, cubeFunc S (T m₀) (f m₀) v y *
            (cubeFunc S (T l) (f l) v (S.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
              ∏ m ∈ (Finset.univ.erase l).erase m₀,
                cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y)) ∂μ := by
      intro n _
      rw [← mpSystem_integral_act S ((T m₀) ^ (-n))]
      congr 1; funext y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have hm₀_mem : m₀ ∈ Finset.univ.erase l :=
        Finset.mem_erase.mpr ⟨hm₀, Finset.mem_univ m₀⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase l) _ hm₀_mem]
      simp_rw [← S.act_mul]
      have hcancel : (T m₀) ^ n * (T m₀) ^ (-n) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
      rw [hcancel, S.act_one]
      ring
    rw [Finset.sum_congr rfl hcov]
    have hint_y : ∀ n : ℤ, Integrable
        (fun y => cubeFunc S (T m₀) (f m₀) v y *
          (cubeFunc S (T l) (f l) v (S.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
            ∏ m ∈ (Finset.univ.erase l).erase m₀,
              cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y))) μ := by
      intro n
      refine integrable_of_measurable_bdd
        ((measurable_cubeFunc S (T m₀) (hfm m₀) v).mul
          (((measurable_cubeFunc S (T l) (hfm l) v).comp (S.mp _).measurable).mul
            (Finset.measurable_prod _ fun m _ =>
              (measurable_cubeFunc S (T m) (hfm m) v).comp (S.mp _).measurable)))
        (C := 1) fun y => ?_
      rw [norm_mul, norm_mul]
      refine mul_le_one_nonneg (norm_nonneg _) (norm_cubeFunc_le_one S _ (hfb _) v _) (by positivity) ?_
      refine mul_le_one_nonneg (norm_nonneg _) (norm_cubeFunc_le_one S _ (hfb _) v _) (norm_nonneg _) ?_
      rw [norm_prod]
      exact finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun m _ =>
        norm_cubeFunc_le_one S _ (hfb _) v _
    rw [← bochner_integral_sum_finset _ _ fun n _ => hint_y n]
    have hpull_N : (fun y => ∑ n ∈ activeInterval N v,
        cubeFunc S (T m₀) (f m₀) v y *
          (cubeFunc S (T l) (f l) v (S.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
            ∏ m ∈ (Finset.univ.erase l).erase m₀,
              cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y))) =
        (fun y => (N : ℂ) * (cubeFunc S (T m₀) (f m₀) v y * Av v y)) := by
      funext y
      dsimp [Av]
      rw [← Finset.mul_sum]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_assoc, mul_comm (N : ℂ), mul_assoc, ← mul_assoc (N : ℂ),
        mul_inv_cancel₀ hNne, one_mul]
    have hAvm : Measurable (Av v) :=
      (Finset.measurable_sum _ fun n _ =>
        ((measurable_cubeFunc S (T l) (hfm l) v).comp (S.mp _).measurable).mul
          (Finset.measurable_prod _ fun m _ =>
            (measurable_cubeFunc S (T m) (hfm m) v).comp (S.mp _).measurable)).const_mul _
    have hAvb : ∀ y, ‖Av v y‖ ≤ 1 := by
      intro y
      dsimp [Av]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
      have hsum1 : (∑ n ∈ activeInterval N v,
          ‖cubeFunc S (T l) (f l) v (S.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
            ∏ m ∈ (Finset.univ.erase l).erase m₀,
              cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y)‖) ≤ (N : ℝ) := by
        calc _ ≤ ∑ _n ∈ activeInterval N v, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
              rw [norm_mul]
              refine mul_le_one_nonneg (norm_nonneg _) (norm_cubeFunc_le_one S _ (hfb _) v _)
                (norm_nonneg _) ?_
              rw [norm_prod]
              exact finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun m _ =>
                norm_cubeFunc_le_one S _ (hfb _) v _
          _ = ((activeInterval N v).card : ℝ) := by simp
          _ ≤ (N : ℝ) := Nat.cast_le.mpr <|
              le_trans (Finset.card_le_card (activeInterval_subset v)) (le_of_eq card_Icc_one_N)
      calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hNpos.ne'
    rw [hpull_N, integral_const_mul, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    calc ‖∫ y, cubeFunc S (T m₀) (f m₀) v y * Av v y ∂μ‖
        ≤ ∫ y, ‖cubeFunc S (T m₀) (f m₀) v y * Av v y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖Av v y‖ ∂μ := by
          refine integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_of_measurable_bdd hAvm.norm (C := 1) fun y => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hAvb y)
            (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_cubeFunc_le_one S _ (hfb _) v y)
      _ ≤ Real.sqrt (∫ y, ‖Av v y‖ ^ 2 ∂μ) := prob_integral_norm_le_sqrt_L2 hAvm hAvb
  have hstep0_alg : ∀ S_sum : ℝ,
      ((N : ℝ) ^ (s + 2))⁻¹ * ((N : ℝ) * S_sum) =
        (((2 * (N : ℝ) - 1) / (N : ℝ)) ^ (s + 1)) * (((2 * (N : ℝ) - 1) ^ (s + 1))⁻¹ * S_sum) := by
    intro S_sum
    have hbox_pow_ne : (2 * (N : ℝ) - 1) ^ (s + 1) ≠ 0 :=
      pow_ne_zero (s + 1) (two_mul_sub_one_pos hN).ne'
    calc ((N : ℝ) ^ (s + 2))⁻¹ * ((N : ℝ) * S_sum)
        = ((N : ℝ)⁻¹ * (N : ℝ)) * (((N : ℝ) ^ (s + 1))⁻¹ *
            (((2 * (N : ℝ) - 1) ^ (s + 1)) * (((2 * (N : ℝ) - 1) ^ (s + 1))⁻¹ * S_sum))) := by
            rw [show s + 2 = (s + 1) + 1 by omega, pow_succ (N : ℝ) (s + 1), mul_inv,
              mul_inv_cancel_left₀ hbox_pow_ne]; ring
      _ = (((2 * (N : ℝ) - 1) / (N : ℝ)) ^ (s + 1)) * (((2 * (N : ℝ) - 1) ^ (s + 1))⁻¹ * S_sum) := by
            rw [inv_mul_cancel₀ hNpos.ne', one_mul, div_pow, div_eq_mul_inv]; ring
  calc ((N : ℝ) ^ (s + 2))⁻¹ *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
          ‖∫ x, (∑ n ∈ activeInterval N v,
            ∏ m : Fin k, cubeFunc S (T m) (f m) v (S.act ((T m) ^ n) x)) ∂μ‖
      ≤ ((N : ℝ) ^ (s + 2))⁻¹ *
          ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => symBox N),
            (N : ℝ) * Real.sqrt (∫ y, ‖Av v y‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_bound) (by positivity)
    _ = (((2 * (N : ℝ) - 1) / (N : ℝ)) ^ (s + 1)) *
          avgSymBox N (fun v => Real.sqrt (∫ y, ‖Av v y‖ ^ 2 ∂μ)) := by
        rw [← Finset.mul_sum, hstep0_alg]
        rfl
    _ ≤ (2 : ℝ) ^ (s + 1) * Real.sqrt (avgSymBox N (fun v => ∫ y, ‖Av v y‖ ^ 2 ∂μ)) := by
        have hrat : ((2 * (N : ℝ) - 1) / (N : ℝ)) ^ (s + 1) ≤ (2 : ℝ) ^ (s + 1) := by
          refine pow_le_pow_left₀ (div_nonneg (two_mul_sub_one_pos hN).le hNpos.le) ?_ _
          rw [div_le_iff₀ hNpos]; linarith
        exact mul_le_mul hrat
          (avgSymBox_sqrt_le hN _ fun v => integral_nonneg fun _ => sq_nonneg _)
          (avgSymBox_nonneg hN fun _ => Real.sqrt_nonneg _)
          (by positivity)

/-- Universal weight elimination (squared form of Lemma 11(e)). -/
lemma universal_weight_elim_sq {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k N : ℕ} (hN : 1 ≤ N)
    (T : Fin k → G) (f : Fin k → X → ℂ)
    (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (w : ℤ → ℂ) (hw : ∀ n : ℤ, ‖w n‖ ≤ 1) :
    (∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ) ^ 2 ≤
      ∫ p : X × X,
        ‖ergAvg N (orbitProd (prodMPSystem S S) T
          (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) p)‖ ^ 2 ∂(μ.prod μ) := by
  have := S.isProb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : X → ℂ := fun x => weightedErgAvg N w (orbitProd S T f x)
  let f₂ : Fin k → X × X → ℂ := fun m q => f m q.1 * starRingEnd ℂ (f m q.2)
  let B : X × X → ℂ := fun q => ergAvg N (orbitProd (prodMPSystem S S) T f₂ q)
  have hgm : ∀ n : ℤ, Measurable (fun x => orbitProd S T f x n) :=
    fun n => Finset.measurable_prod _ fun m _ => (hfm m).comp (S.mp _).measurable
  have hgb : ∀ (n : ℤ) (x : X), ‖orbitProd S T f x n‖ ≤ 1 := by
    intro n x
    unfold orbitProd
    rw [norm_prod]
    exact finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun m _ => hfb m _
  have hAm : Measurable A :=
    (Finset.measurable_sum _ fun n _ => (hgm n).const_mul (w n)).const_mul _
  have hAb : ∀ x, ‖A x‖ ≤ 1 := by
    intro x
    dsimp [A, weightedErgAvg]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
    have hsum1 : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w n * orbitProd S T f x n‖ ≤ (N : ℝ) := by
      calc _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            rw [norm_mul]; exact mul_le_one_nonneg (norm_nonneg _) (hw n) (norm_nonneg _) (hgb n x)
        _ = (N : ℝ) := by simp
    calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = 1 := inv_mul_cancel₀ hNpos.ne'
  have hBm : Measurable B := by
    refine (Finset.measurable_sum _ fun n _ => ?_).const_mul _
    refine Finset.measurable_prod _ fun m _ => ?_
    exact ((hfm m).comp ((S.mp _).measurable.comp measurable_fst)).mul
      (continuous_star.measurable.comp ((hfm m).comp ((S.mp _).measurable.comp measurable_snd)))
  have hBb : ∀ q, ‖B q‖ ≤ 1 := by
    intro q
    dsimp [B, ergAvg]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
    have hsum1 : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖orbitProd (prodMPSystem S S) T f₂ q n‖ ≤ (N : ℝ) := by
      calc _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            unfold orbitProd
            rw [norm_prod]
            refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun m _ => ?_
            dsimp [f₂, prodMPSystem]
            rw [norm_mul, RCLike.norm_conj]
            exact mul_le_one_nonneg (norm_nonneg _) (hfb m _) (norm_nonneg _) (hfb m _)
        _ = (N : ℝ) := by simp
    calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = 1 := inv_mul_cancel₀ hNpos.ne'
  let M_A : ℝ := ∫ x, ‖A x‖ ^ 2 ∂μ
  by_cases hMA0 : M_A ≤ 0
  · have hMA_nonneg : 0 ≤ M_A := integral_nonneg fun _ => sq_nonneg _
    have hzero : M_A = 0 := le_antisymm hMA0 hMA_nonneg
    change M_A ^ 2 ≤ _
    rw [hzero, sq, zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  · have hMA_pos : 0 < M_A := not_le.mp hMA0
    let In : ℤ → ℂ := fun n => ∫ x, orbitProd S T f x n * starRingEnd ℂ (A x) ∂μ
    have hMA_le : M_A ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖In n‖ := by
      have hpt : ∀ x, ‖A x‖ ^ 2 = (A x * starRingEnd ℂ (A x)).re := by
        intro x
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hA_int : Integrable (fun x => A x * starRingEnd ℂ (A x)) μ :=
        integrable_of_measurable_bdd (hAm.mul (continuous_star.measurable.comp hAm)) (C := 1)
          fun x => by
            rw [norm_mul, RCLike.norm_conj]
            exact mul_le_one_nonneg (norm_nonneg _) (hAb x) (norm_nonneg _) (hAb x)
      have hMA_eq : M_A = (∫ x, A x * starRingEnd ℂ (A x) ∂μ).re := by
        dsimp [M_A]; simp_rw [hpt]; exact complex_integral_re hA_int
      have hexp : ∫ x, A x * starRingEnd ℂ (A x) ∂μ =
          ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * In n := by
        have hfn : ∀ x, A x * starRingEnd ℂ (A x) =
            ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              w n * (orbitProd S T f x n * starRingEnd ℂ (A x)) := by
          intro x
          dsimp [A, weightedErgAvg]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun n _ => by ring
        simp_rw [hfn]
        rw [integral_const_mul,
          bochner_integral_sum_finset (Finset.Icc (1 : ℤ) (N : ℤ))
            (fun n x => w n * (orbitProd S T f x n * starRingEnd ℂ (A x))) fun n _ =>
          (integrable_of_measurable_bdd (g := fun x => orbitProd S T f x n * starRingEnd ℂ (A x))
            ((hgm n).mul (continuous_star.measurable.comp hAm))
            (C := 1) fun x => by
              rw [norm_mul, RCLike.norm_conj]
              exact mul_le_one_nonneg (norm_nonneg _) (hgb n x) (norm_nonneg _) (hAb x)).const_mul (w n)]
        congr 1
        refine Finset.sum_congr rfl fun n _ => integral_const_mul (w n) _
      rw [hMA_eq, hexp]
      calc (((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * In n).re
          ≤ ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * In n‖ := Complex.re_le_norm _
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w n * In n‖ := by
              rw [norm_mul, norm_inv, Complex.norm_natCast]
              exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖In n‖ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
              rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw n)
    have hIcc_ne : (Finset.Icc (1 : ℤ) (N : ℤ)).Nonempty :=
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_cast.mpr hN⟩⟩
    have hMA_sq_le1 : M_A ^ 2 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖In n‖ ^ 2 := by
      calc M_A ^ 2 ≤ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖In n‖) ^ 2 :=
            pow_le_pow_left₀ hMA_pos.le hMA_le 2
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖In n‖ ^ 2 := by
            have hcs := finset_avg_sq_le (Finset.Icc (1 : ℤ) (N : ℤ)) hIcc_ne (fun n => ‖In n‖)
            simpa [card_Icc_one_N] using hcs
    have hIn_sq_sum :
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖In n‖ ^ 2 =
          (∫ q : X × X, B q * (starRingEnd ℂ (A q.1) * A q.2) ∂(μ.prod μ)).re := by
      have hIn_sq : ∀ n : ℤ,
          ‖In n‖ ^ 2 =
            (∫ q : X × X,
              orbitProd (prodMPSystem S S) T f₂ q n *
                (starRingEnd ℂ (A q.1) * A q.2) ∂(μ.prod μ)).re := by
        intro n
        have hconj : starRingEnd ℂ (In n) =
            ∫ y, starRingEnd ℂ (orbitProd S T f y n) * A y ∂μ := by
          dsimp [In]
          rw [← integral_conj]
          congr 1; funext y
          rw [map_mul, starRingEnd_self_apply]
        have hprod_int :
            In n * starRingEnd ℂ (In n) =
              ∫ q : X × X,
                (orbitProd S T f q.1 n * starRingEnd ℂ (A q.1)) *
                  (starRingEnd ℂ (orbitProd S T f q.2 n) * A q.2) ∂(μ.prod μ) := by
          rw [hconj, ← integral_prod_mul]
        have horb2 : ∀ q : X × X,
            (orbitProd S T f q.1 n * starRingEnd ℂ (A q.1)) *
              (starRingEnd ℂ (orbitProd S T f q.2 n) * A q.2) =
            orbitProd (prodMPSystem S S) T f₂ q n * (starRingEnd ℂ (A q.1) * A q.2) := by
          intro q
          have h1 : orbitProd (prodMPSystem S S) T f₂ q n =
              orbitProd S T f q.1 n * starRingEnd ℂ (orbitProd S T f q.2 n) := by
            unfold orbitProd
            rw [map_prod, ← Finset.prod_mul_distrib]
            rfl
          rw [h1]; ring
        simp_rw [horb2] at hprod_int
        have hnorm : ‖In n‖ ^ 2 = (In n * starRingEnd ℂ (In n)).re := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hnorm, hprod_int]
      simp_rw [hIn_sq]
      have hint_qn : ∀ n : ℤ, Integrable
          (fun q : X × X => orbitProd (prodMPSystem S S) T f₂ q n *
            (starRingEnd ℂ (A q.1) * A q.2)) (μ.prod μ) := by
        intro n
        refine integrable_of_measurable_bdd ?_ (C := 1) fun q => ?_
        · refine (Finset.measurable_prod _ fun m _ => ?_).mul
            ((continuous_star.measurable.comp (hAm.comp measurable_fst)).mul
              (hAm.comp measurable_snd))
          exact ((hfm m).comp ((S.mp _).measurable.comp measurable_fst)).mul
            (continuous_star.measurable.comp
              ((hfm m).comp ((S.mp _).measurable.comp measurable_snd)))
        · rw [norm_mul, norm_mul, RCLike.norm_conj]
          refine mul_le_one_nonneg (norm_nonneg _) ?_ (by positivity)
            (mul_le_one_nonneg (norm_nonneg _) (hAb q.1) (norm_nonneg _) (hAb q.2))
          unfold orbitProd; rw [norm_prod]
          refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun m _ => ?_
          dsimp [f₂, prodMPSystem]
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_one_nonneg (norm_nonneg _) (hfb m _) (norm_nonneg _) (hfb m _)
      have hB_eq : (fun q : X × X => B q * (starRingEnd ℂ (A q.1) * A q.2)) =
          (fun q : X × X => ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            orbitProd (prodMPSystem S S) T f₂ q n * (starRingEnd ℂ (A q.1) * A q.2)) := by
        funext q
        dsimp [B, ergAvg]
        rw [mul_assoc, Finset.sum_mul]
      rw [hB_eq, integral_const_mul, bochner_integral_sum_finset _ _ fun n _ => hint_qn n]
      have hNreal : (((N : ℂ))⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hNreal, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hIn_sq_sum] at hMA_sq_le1
    let M_B : ℝ := ∫ q : X × X, ‖B q‖ ^ 2 ∂(μ.prod μ)
    have hprod_le : (∫ q : X × X, B q * (starRingEnd ℂ (A q.1) * A q.2) ∂(μ.prod μ)).re ≤
        ∫ q : X × X, ‖B q‖ * (‖A q.1‖ * ‖A q.2‖) ∂(μ.prod μ) := by
      calc (∫ q : X × X, B q * (starRingEnd ℂ (A q.1) * A q.2) ∂(μ.prod μ)).re
          ≤ ‖∫ q : X × X, B q * (starRingEnd ℂ (A q.1) * A q.2) ∂(μ.prod μ)‖ :=
            Complex.re_le_norm _
        _ ≤ ∫ q : X × X, ‖B q * (starRingEnd ℂ (A q.1) * A q.2)‖ ∂(μ.prod μ) :=
            norm_integral_le_integral_norm _
        _ = ∫ q : X × X, ‖B q‖ * (‖A q.1‖ * ‖A q.2‖) ∂(μ.prod μ) := by
            congr 1; funext q
            rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hMA_sq_le2 : M_A ^ 2 ≤ ∫ q : X × X, ‖B q‖ * (‖A q.1‖ * ‖A q.2‖) ∂(μ.prod μ) :=
      le_trans hMA_sq_le1 hprod_le
    have hcs_prod :
        (∫ q : X × X, ‖B q‖ * (‖A q.1‖ * ‖A q.2‖) ∂(μ.prod μ)) ^ 2 ≤ M_B * (M_A ^ 2) := by
      let I_XY : ℝ := ∫ q : X × X, ‖B q‖ * (‖A q.1‖ * ‖A q.2‖) ∂(μ.prod μ)
      have hX2_int : Integrable (fun q : X × X => ‖B q‖ ^ 2) (μ.prod μ) :=
        integrable_of_measurable_bdd (hBm.norm.pow_const 2) (C := 1) fun q => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (norm_nonneg _) (hBb q)
      have hY2_int : Integrable (fun q : X × X => (‖A q.1‖ * ‖A q.2‖) ^ 2) (μ.prod μ) :=
        integrable_of_measurable_bdd
          (((hAm.norm.comp measurable_fst).mul (hAm.norm.comp measurable_snd)).pow_const 2)
          (C := 1) fun q => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_one₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_le_one_nonneg (norm_nonneg _) (hAb q.1) (norm_nonneg _) (hAb q.2))
      have hXY_int : Integrable (fun q : X × X => ‖B q‖ * (‖A q.1‖ * ‖A q.2‖)) (μ.prod μ) :=
        integrable_of_measurable_bdd
          (hBm.norm.mul ((hAm.norm.comp measurable_fst).mul (hAm.norm.comp measurable_snd)))
          (C := 1) fun q => by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
            exact mul_le_one_nonneg (norm_nonneg _) (hBb q) (by positivity)
              (mul_le_one_nonneg (norm_nonneg _) (hAb q.1) (norm_nonneg _) (hAb q.2))
      have hY2_eq : ∫ q : X × X, (‖A q.1‖ * ‖A q.2‖) ^ 2 ∂(μ.prod μ) = M_A ^ 2 := by
        have hEq : (fun q : X × X => (‖A q.1‖ * ‖A q.2‖) ^ 2) =
            (fun q : X × X => (fun x => ‖A x‖ ^ 2) q.1 * (fun x => ‖A x‖ ^ 2) q.2) := by
          funext q; dsimp only; ring
        rw [hEq, integral_prod_mul (μ := μ) (ν := μ) (fun x => ‖A x‖ ^ 2) (fun x => ‖A x‖ ^ 2)]
        dsimp [M_A]; ring
      have hquad : 0 ≤ ∫ q : X × X,
          ((M_A ^ 2) * ‖B q‖ - I_XY * (‖A q.1‖ * ‖A q.2‖)) ^ 2 ∂(μ.prod μ) :=
        integral_nonneg fun _ => sq_nonneg _
      have hquad_eq :
          ∫ q : X × X, ((M_A ^ 2) * ‖B q‖ - I_XY * (‖A q.1‖ * ‖A q.2‖)) ^ 2 ∂(μ.prod μ) =
            (M_A ^ 2) ^ 2 * M_B - 2 * (M_A ^ 2) * (I_XY ^ 2) + (I_XY ^ 2) * (M_A ^ 2) := by
        have hfn : (fun q : X × X => ((M_A ^ 2) * ‖B q‖ - I_XY * (‖A q.1‖ * ‖A q.2‖)) ^ 2) =
            (fun q : X × X =>
              (((M_A ^ 2) ^ 2 * ‖B q‖ ^ 2) -
                (2 * (M_A ^ 2) * I_XY) * (‖B q‖ * (‖A q.1‖ * ‖A q.2‖))) +
              (I_XY ^ 2) * (‖A q.1‖ * ‖A q.2‖) ^ 2) := by
          funext q; ring
        have hadd : ∫ q : X × X,
            ((((M_A ^ 2) ^ 2 * ‖B q‖ ^ 2) -
              (2 * (M_A ^ 2) * I_XY) * (‖B q‖ * (‖A q.1‖ * ‖A q.2‖))) +
              (I_XY ^ 2) * (‖A q.1‖ * ‖A q.2‖) ^ 2) ∂(μ.prod μ) =
            (∫ q : X × X, (((M_A ^ 2) ^ 2 * ‖B q‖ ^ 2) -
              (2 * (M_A ^ 2) * I_XY) * (‖B q‖ * (‖A q.1‖ * ‖A q.2‖))) ∂(μ.prod μ)) +
            ∫ q : X × X, (I_XY ^ 2) * (‖A q.1‖ * ‖A q.2‖) ^ 2 ∂(μ.prod μ) :=
          integral_add
            ((hX2_int.const_mul ((M_A ^ 2) ^ 2)).sub (hXY_int.const_mul (2 * (M_A ^ 2) * I_XY)))
            (hY2_int.const_mul (I_XY ^ 2))
        have hsub : ∫ q : X × X,
            (((M_A ^ 2) ^ 2 * ‖B q‖ ^ 2) -
              (2 * (M_A ^ 2) * I_XY) * (‖B q‖ * (‖A q.1‖ * ‖A q.2‖))) ∂(μ.prod μ) =
            (∫ q : X × X, (M_A ^ 2) ^ 2 * ‖B q‖ ^ 2 ∂(μ.prod μ)) -
            ∫ q : X × X, (2 * (M_A ^ 2) * I_XY) * (‖B q‖ * (‖A q.1‖ * ‖A q.2‖)) ∂(μ.prod μ) :=
          integral_sub
            (hX2_int.const_mul ((M_A ^ 2) ^ 2))
            (hXY_int.const_mul (2 * (M_A ^ 2) * I_XY))
        rw [hfn, hadd, hsub, integral_const_mul, integral_const_mul, integral_const_mul, hY2_eq]
        dsimp [M_B, I_XY]
        ring
      rw [hquad_eq] at hquad
      have hpos_sq : 0 < M_A ^ 2 := sq_pos_of_pos hMA_pos
      have h1 : (M_A ^ 2) * (I_XY ^ 2) ≤ (M_A ^ 2) * (M_B * (M_A ^ 2)) := by nlinarith
      exact le_of_mul_le_mul_left h1 hpos_sq
    have hpos_sq : 0 < M_A ^ 2 := sq_pos_of_pos hMA_pos
    have h4 : (M_A ^ 2) * (M_A ^ 2) ≤ M_B * (M_A ^ 2) := by
      calc (M_A ^ 2) * (M_A ^ 2) = (M_A ^ 2) ^ 2 := (sq _).symm
        _ ≤ (∫ q : X × X, ‖B q‖ * (‖A q.1‖ * ‖A q.2‖) ∂(μ.prod μ)) ^ 2 :=
            pow_le_pow_left₀ hpos_sq.le hMA_sq_le2 2
        _ ≤ M_B * (M_A ^ 2) := hcs_prod
    exact le_of_mul_le_mul_right h4 hpos_sq


/-! ## Section 4: Box accumulation, Stage 1 analytic reduction, and Stage 2 central PET -/

/-- Prepend-first helper `α → (Fin q → α) → (Fin (q + 1) → α)`. -/
def consVec {α : Type*} {q : ℕ} (x : α) (v : Fin q → α) : Fin (q + 1) → α :=
  fun i => if h : i.1 = 0 then x else v ⟨i.1 - 1, by omega⟩

@[simp] lemma consVec_zero {α : Type*} {q : ℕ} (x : α) (v : Fin q → α) :
    consVec x v 0 = x := rfl

lemma consVec_zero_mk {α : Type*} {q : ℕ} (x : α) (v : Fin q → α) :
    consVec x v ⟨0, Nat.zero_lt_succ q⟩ = x := rfl

@[simp] lemma consVec_succ {α : Type*} {q : ℕ} (x : α) (v : Fin q → α) (i : Fin q) :
    consVec x v i.succ = v i := by
  simp [consVec]

lemma consVec_head_tail {α : Type*} {q : ℕ} (w : Fin (q + 1) → α) :
    consVec (w 0) (fun i : Fin q => w i.succ) = w := by
  funext i
  dsimp [consVec]
  split_ifs with h
  · congr 1; exact (Fin.ext h).symm
  · congr 1; apply Fin.ext; dsimp; omega

def consVecEquiv (α : Type*) (q : ℕ) : (α × (Fin q → α)) ≃ (Fin (q + 1) → α) where
  toFun p := consVec p.1 p.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv p := by rcases p with ⟨x, v⟩; simp
  right_inv w := consVec_head_tail w

lemma bitWeight_consVec {q : ℕ} (b : Bool) (ω : Fin q → Bool) :
    bitWeight (consVec b ω) = (if b then 1 else 0) + bitWeight ω := by
  unfold bitWeight
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  cases b <;> simp

lemma orderedBitProd_succ {G : Type*} [Group G] {n : ℕ}
    (d : Fin (n + 1) → G) (τ : Fin (n + 1) → Bool) :
    orderedBitProd d τ =
      orderedBitProd (fun i : Fin n => d i.castSucc) (fun i : Fin n => τ i.castSucc) *
        (if τ ⟨n, Nat.lt_succ_self n⟩ then d ⟨n, Nat.lt_succ_self n⟩ else 1) := rfl

lemma orderedBitProd_consVec {G : Type*} [Group G] {n : ℕ}
    (d₀ : G) (d : Fin n → G) (b : Bool) (τ : Fin n → Bool) :
    orderedBitProd (consVec d₀ d) (consVec b τ) =
      (if b then d₀ else 1) * orderedBitProd d τ := by
  induction n with
  | zero =>
    rw [orderedBitProd_succ]
    change 1 * (if consVec b τ 0 = true then consVec d₀ d 0 else 1) =
      (if b = true then d₀ else 1) * 1
    rw [one_mul, mul_one, consVec_zero, consVec_zero]
  | succ n ih =>
    rw [orderedBitProd_succ (consVec d₀ d) (consVec b τ), orderedBitProd_succ d τ]
    have h1 : (fun i : Fin (n + 1) => consVec d₀ d i.castSucc) =
        consVec d₀ (fun i : Fin n => d i.castSucc) := by funext i; rfl
    have h2 : (fun i : Fin (n + 1) => consVec b τ i.castSucc) =
        consVec b (fun i : Fin n => τ i.castSucc) := by funext i; rfl
    have h3 : consVec d₀ d ⟨n + 1, Nat.lt_succ_self _⟩ = d ⟨n, Nat.lt_succ_self n⟩ :=
      consVec_succ d₀ d ⟨n, Nat.lt_succ_self n⟩
    have h4 : consVec b τ ⟨n + 1, Nat.lt_succ_self _⟩ = τ ⟨n, Nat.lt_succ_self n⟩ :=
      consVec_succ b τ ⟨n, Nat.lt_succ_self n⟩
    rw [h1, h2, h3, h4, ih, mul_assoc]

lemma prod_boolCube_consVec {M : Type*} [CommMonoid M] (q : ℕ)
    (F : (Fin (q + 1) → Bool) → M) :
    (∏ ω : Fin (q + 1) → Bool, F ω) =
      ∏ ω : Fin q → Bool, (F (consVec false ω) * F (consVec true ω)) := by
  rw [← (consVecEquiv Bool q).prod_comp]
  rw [Fintype.prod_prod_type, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.prod_congr rfl
  intro ω _
  rw [Fintype.prod_bool, mul_comm]
  rfl

lemma sum_piFinset_consVec {M : Type*} [AddCommMonoid M] (q : ℕ) (S : Finset ℤ)
    (F : (Fin (q + 1) → ℤ) → M) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin (q + 1) => S), F v) =
      ∑ a ∈ S, ∑ v' ∈ Fintype.piFinset (fun _ : Fin q => S), F (consVec a v') := by
  classical
  let e := consVecEquiv ℤ q
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun v _ => e.symm v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Fintype.mem_piFinset] at hv
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hv 0, fun i => hv i.succ⟩
  · intro v₁ _ v₂ _ h
    exact e.symm.injective h
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨e p, ?_, e.left_inv p⟩
    rw [Fintype.mem_piFinset]
    intro i
    change consVec p.1 p.2 i ∈ S
    dsimp [consVec]
    split_ifs with hi
    · exact hp.1
    · exact hp.2 ⟨i.1 - 1, by omega⟩
  · intro v _
    change F v = F (e (e.symm v))
    rw [e.apply_symm_apply]

lemma avgSymBox_cons {m N : ℕ} (F : (Fin (m + 1) → ℤ) → ℝ) :
    avgSymBox N F =
      (2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N,
        avgSymBox N (fun v' : Fin m → ℤ => F (consVec a v')) := by
  unfold avgSymBox
  rw [sum_piFinset_consVec m (symBox N), pow_succ', mul_inv, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc]

lemma avgSymBox_reindex_cast {m n N : ℕ} (hmn : m = n) (F : (Fin n → ℤ) → ℝ) :
    avgSymBox N (fun v : Fin m → ℤ => F (fun i : Fin n => v ⟨i.1, by omega⟩)) =
      avgSymBox N F := by
  subst hmn; rfl

/-! ### Box product accumulator `ccBoxRaw` and `ccBoxSigned` -/

noncomputable def ccBoxRaw {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {t : ℕ} (d_vec : Fin t → G) (F₀ : X → ℂ) (y : X) : ℂ :=
  ∏ τ : Fin t → Bool, conjPow (bitWeight τ) (F₀ (S.act (orderedBitProd d_vec τ) y))

noncomputable def ccBoxSigned {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {t : ℕ} (d_vec : Fin t → G) (F₀ : X → ℂ) (y : X) : ℂ :=
  conjPow t (ccBoxRaw S d_vec F₀ y)

lemma ccBoxSigned_zero {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (d_vec : Fin 0 → G) (F₀ : X → ℂ) (y : X) :
    ccBoxSigned S d_vec F₀ y = F₀ y := by
  unfold ccBoxSigned ccBoxRaw
  rw [conjPow_zero]
  have hu0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext τ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
  rw [hu0, Finset.prod_singleton]
  have hbw : bitWeight (Fin.elim0 : Fin 0 → Bool) = 0 := rfl
  have hob : orderedBitProd d_vec Fin.elim0 = 1 := rfl
  rw [hbw, hob, conjPow_zero, S.act_one]

lemma measurable_ccBoxSigned {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {t : ℕ} (d_vec : Fin t → G) {F₀ : X → ℂ} (hF₀ : Measurable F₀) :
    Measurable (ccBoxSigned S d_vec F₀) :=
  measurable_conjPow t (Finset.measurable_prod _ fun _ _ =>
    measurable_conjPow _ (hF₀.comp (S.mp _).measurable))

lemma norm_ccBoxSigned_le_one {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {t : ℕ} (d_vec : Fin t → G) {F₀ : X → ℂ} (hF₀ : ∀ y, ‖F₀ y‖ ≤ 1)
    (y : X) :
    ‖ccBoxSigned S d_vec F₀ y‖ ≤ 1 := by
  unfold ccBoxSigned ccBoxRaw
  rw [norm_conjPow, norm_prod]
  refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun _ _ => ?_
  rw [norm_conjPow]
  exact hF₀ _

lemma ccBoxSigned_snoc {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {t : ℕ} (d_vec : Fin t → G) (d_new : G) (F₀ : X → ℂ) (y : X) :
    starRingEnd ℂ (ccBoxSigned S d_vec F₀ y) *
        ccBoxSigned S d_vec F₀ (S.act d_new y) =
      ccBoxSigned S (snocVec d_vec d_new) F₀ y := by
  unfold ccBoxSigned
  rw [star_conjPow]
  have h2 : conjPow t (ccBoxRaw S d_vec F₀ (S.act d_new y)) =
      conjPow (t + 1) (conjPow 1 (ccBoxRaw S d_vec F₀ (S.act d_new y))) := by
    rw [← conjPow_add (t + 1) 1, show (t + 1) + 1 = t + 2 by omega, conjPow_add_two]
  rw [h2, ← conjPow_mul]
  congr 1
  unfold ccBoxRaw
  rw [conjPow_prod, ← Finset.prod_mul_distrib, prod_boolCube_snocVec t]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [bitWeight_snocVec, bitWeight_snocVec, orderedBitProd_snocVec, orderedBitProd_snocVec,
    ← conjPow_add 1 (bitWeight τ), add_comm 1 (bitWeight τ)]
  have hinit : (fun i : Fin t => snocVec d_vec d_new i.castSucc) = d_vec := by
    funext i; exact snocVec_castSucc d_vec d_new i
  have hlast : snocVec d_vec d_new (Fin.last t) = d_new := snocVec_last d_vec d_new
  rw [hinit, hlast]
  simp [S.act_mul]

lemma ccBoxSigned_cons {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {t : ℕ} (d₀ : G) (d_vec : Fin t → G) (F₀ : X → ℂ) (y : X) :
    ccBoxSigned S d_vec (fun w => starRingEnd ℂ (F₀ w) * F₀ (S.act d₀ w)) y =
      ccBoxSigned S (consVec d₀ d_vec) F₀ y := by
  unfold ccBoxSigned ccBoxRaw
  rw [prod_boolCube_consVec t]
  have hinner :
      (∏ τ : Fin t → Bool,
        conjPow (bitWeight τ)
          (starRingEnd ℂ (F₀ (S.act (orderedBitProd d_vec τ) y)) *
            F₀ (S.act d₀ (S.act (orderedBitProd d_vec τ) y)))) =
      conjPow 1
        (∏ ω : Fin t → Bool,
          (conjPow (bitWeight (consVec false ω))
              (F₀ (S.act (orderedBitProd (consVec d₀ d_vec) (consVec false ω)) y)) *
            conjPow (bitWeight (consVec true ω))
              (F₀ (S.act (orderedBitProd (consVec d₀ d_vec) (consVec true ω)) y)))) := by
    rw [conjPow_prod]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [bitWeight_consVec, bitWeight_consVec, orderedBitProd_consVec, orderedBitProd_consVec,
      conjPow_mul, conjPow_mul, ← conjPow_one (F₀ (S.act (orderedBitProd d_vec ω) y)),
      ← conjPow_add (bitWeight ω) 1]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul, S.act_mul]
    rw [← conjPow_add 1 (bitWeight ω), ← conjPow_add 1 (1 + bitWeight ω),
      show 1 + (1 + bitWeight ω) = bitWeight ω + 2 by omega, conjPow_add_two,
      add_comm 1 (bitWeight ω)]
  rw [hinner, ← conjPow_add t 1]

/-- Connecting `ccBoxSigned` over `(d_vec, z_vec)` directly to `twoStepBoxIntegral`. -/
lemma norm_integral_ccBoxSigned_eq_boxIntegral
    {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {s t₀ L p : ℕ}
    (T_l : G)
    (d : Fin t₀ → (Fin p → ℤ) → G)
    (z : Fin L → (Fin p → ℤ) → G)
    (f_l : X → ℂ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ) (parity : ℕ) :
    ‖∫ w, ccBoxSigned S (fun j => z j h)
        (fun y => conjPow parity
          (ccBoxSigned S (fun t => d t h) (cubeFunc S T_l f_l v) y)) w ∂μ‖ =
      ‖twoStepBoxIntegral S T_l d z f_l v h‖ := by
  have hpt : ∀ w : X,
      ccBoxSigned S (fun j => z j h)
        (fun y => conjPow parity
          (ccBoxSigned S (fun t => d t h) (cubeFunc S T_l f_l v) y)) w =
      conjPow (L + (parity + t₀))
        (∏ ω : Fin (s + 1) → Bool,
          ∏ τ : Fin t₀ → Bool,
            ∏ ε : Fin L → Bool,
              conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
                (f_l (S.act (twoStepVertexShift T_l d z v h ω τ ε) w))) := by
    intro w
    unfold ccBoxSigned ccBoxRaw cubeFunc twoStepVertexShift
    simp_rw [← conjPow_add parity t₀]
    have hpull1 :
        (∏ ε : Fin L → Bool,
          conjPow (bitWeight ε)
            (conjPow (parity + t₀)
              (∏ τ : Fin t₀ → Bool,
                conjPow (bitWeight τ)
                  (∏ ω : Fin (s + 1) → Bool,
                    conjPow (bitWeight ω)
                      (f_l (S.act (T_l ^ bitDot ω v)
                        (S.act (orderedBitProd (fun t => d t h) τ)
                          (S.act (orderedBitProd (fun j => z j h) ε) w)))))))) =
        conjPow (parity + t₀)
          (∏ ε : Fin L → Bool,
            ∏ τ : Fin t₀ → Bool,
              ∏ ω : Fin (s + 1) → Bool,
                conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
                  (f_l (S.act (T_l ^ bitDot ω v *
                    orderedBitProd (fun t => d t h) τ *
                    orderedBitProd (fun j => z j h) ε) w))) := by
      rw [conjPow_prod]
      refine Finset.prod_congr rfl fun ε _ => ?_
      rw [← conjPow_add (bitWeight ε) (parity + t₀), add_comm (bitWeight ε) (parity + t₀),
        conjPow_add (parity + t₀) (bitWeight ε)]
      congr 1
      rw [conjPow_prod]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [← conjPow_add (bitWeight ε) (bitWeight τ), conjPow_prod]
      refine Finset.prod_congr rfl fun ω _ => ?_
      rw [← conjPow_add (bitWeight ε + bitWeight τ) (bitWeight ω)]
      have hadd_eq : (bitWeight ε + bitWeight τ) + bitWeight ω =
          bitWeight ω + bitWeight τ + bitWeight ε := by omega
      rw [hadd_eq, ← S.act_mul, ← S.act_mul, mul_assoc]
    rw [hpull1, ← conjPow_add L (parity + t₀)]
    congr 1
    rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin L → Bool)))
      (t := (Finset.univ : Finset (Fin t₀ → Bool)))]
    simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin L → Bool)))
      (t := (Finset.univ : Finset (Fin (s + 1) → Bool)))]
    rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin t₀ → Bool)))
      (t := (Finset.univ : Finset (Fin (s + 1) → Bool)))]
  simp_rw [hpt]
  rw [integral_conjPow, norm_conjPow]
  rfl

/-! ### Structure and non-degeneracy of `shiftConstPart` (`d_t` in Theorem 3(i)) -/

def shiftConstPart {G : Type*} [Group G] {k t : ℕ} {T : Fin k → G}
    (q : SymPoly T t) (h : Fin t → ℤ) (a : ℤ) : G :=
  (q.z1 h) ^ a * q.z2 ^ (binom2 a) * q.c h * q.u ^ a * (q.c h)⁻¹

lemma SymPoly.shift_ratio_eval_scp {G : Type*} [Group G]
    {k t : ℕ} {T : Fin k → G} (q : SymPoly T t) (n a : ℤ) (h : Fin t → ℤ) :
    q.eval (n + a) h * (q.eval n h)⁻¹ = q.z2 ^ (n * a) * shiftConstPart q h a :=
  q.shift_ratio_eval n a h

lemma shiftConstPart_properties {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k s p : ℕ} (T : Fin k → G) (l m_t : Fin k)
    (hm_ne : m_t ≠ l) (hcomm : Commute (T l) (T m_t))
    (q : SymPoly T s)
    (hqu : q.u = T l * (T m_t)⁻¹)
    (hqz2 : q.z2 = (⁅T l, T m_t⁆)⁻¹)
    (hs_lt : s < p) :
    let coordIdx : Fin p := ⟨s, hs_lt⟩
    let emb : Fin s → Fin p := fun i => ⟨i.1, Nat.lt_trans i.2 hs_lt⟩
    let d_map : (Fin p → ℤ) → G := fun h => shiftConstPart q (fun i => h (emb i)) (h coordIdx)
    (∀ h, d_map h ∈ Subgroup.centralizer ({T l} : Set G)) ∧
    m_t ≠ l ∧ Commute (T l) (T m_t) ∧
    (∀ h, h coordIdx = 0 → d_map h = 1) ∧
    (∀ a : ℤ, d_map (Pi.single coordIdx a) = (T l * (T m_t)⁻¹) ^ a) ∧
    (∀ h, d_map h * ((T l * (T m_t)⁻¹) ^ (h coordIdx))⁻¹ ∈ Subgroup.center G) ∧
    IsCentralPolyDegLe2 T (fun h => d_map h * ((T l * (T m_t)⁻¹) ^ (h coordIdx))⁻¹) := by
  intro coordIdx emb d_map
  have hz2_one : q.z2 = 1 := by
    rw [hqz2, commutatorElement_eq_one_iff_commute.mpr hcomm, inv_one]
  have hd_eq : ∀ h : Fin p → ℤ,
      d_map h =
        (q.z1 (fun i => h (emb i)) * ⁅q.c (fun i => h (emb i)), T l * (T m_t)⁻¹⁆) ^ (h coordIdx) *
          (T l * (T m_t)⁻¹) ^ (h coordIdx) := by
    intro h
    let h0 : Fin s → ℤ := fun i => h (emb i)
    let a : ℤ := h coordIdx
    change (q.z1 h0) ^ a * q.z2 ^ (binom2 a) * q.c h0 * q.u ^ a * (q.c h0)⁻¹ =
      (q.z1 h0 * ⁅q.c h0, T l * (T m_t)⁻¹⁆) ^ a * (T l * (T m_t)⁻¹) ^ a
    rw [hz2_one, one_zpow, mul_one, hqu]
    have hconj : q.c h0 * (T l * (T m_t)⁻¹) ^ a * (q.c h0)⁻¹ =
        ⁅q.c h0, T l * (T m_t)⁻¹⁆ ^ a * (T l * (T m_t)⁻¹) ^ a :=
      conj_zpow_eq hG (q.c h0) (T l * (T m_t)⁻¹) a
    have hc_z1 : Commute (q.z1 h0) ⁅q.c h0, T l * (T m_t)⁻¹⁆ :=
      center_commute (q.hz1_center h0) _
    calc (q.z1 h0) ^ a * q.c h0 * (T l * (T m_t)⁻¹) ^ a * (q.c h0)⁻¹
        = (q.z1 h0) ^ a * (q.c h0 * (T l * (T m_t)⁻¹) ^ a * (q.c h0)⁻¹) := by group
      _ = (q.z1 h0) ^ a * (⁅q.c h0, T l * (T m_t)⁻¹⁆ ^ a * (T l * (T m_t)⁻¹) ^ a) := by rw [hconj]
      _ = ((q.z1 h0) ^ a * ⁅q.c h0, T l * (T m_t)⁻¹⁆ ^ a) * (T l * (T m_t)⁻¹) ^ a := by group
      _ = (q.z1 h0 * ⁅q.c h0, T l * (T m_t)⁻¹⁆) ^ a * (T l * (T m_t)⁻¹) ^ a := by
          rw [← hc_z1.mul_zpow a]
  have hZ_part : ∀ h : Fin p → ℤ,
      d_map h * ((T l * (T m_t)⁻¹) ^ (h coordIdx))⁻¹ =
        (q.z1 (fun i => h (emb i)) * ⁅q.c (fun i => h (emb i)), T l * (T m_t)⁻¹⁆) ^ (h coordIdx) := by
    intro h
    rw [hd_eq h, mul_inv_cancel_right]
  have hZ_mem : ∀ h : Fin p → ℤ,
      (q.z1 (fun i => h (emb i)) * ⁅q.c (fun i => h (emb i)), T l * (T m_t)⁻¹⁆) ^ (h coordIdx) ∈
        Subgroup.center G :=
    fun h => Subgroup.zpow_mem _
      (Subgroup.mul_mem _ (q.hz1_center _) (comm_mem_center hG _ _)) _
  refine ⟨?_, hm_ne, hcomm, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hd_eq h, Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    have hw_comm : Commute (T l) ((T l * (T m_t)⁻¹) ^ (h coordIdx)) :=
      ((Commute.refl (T l)).mul_right hcomm.inv_right).zpow_right (h coordIdx)
    have hz_comm : Commute (T l)
        ((q.z1 (fun i => h (emb i)) * ⁅q.c (fun i => h (emb i)), T l * (T m_t)⁻¹⁆) ^ (h coordIdx)) :=
      (center_commute (hZ_mem h) (T l)).symm
    exact (hz_comm.mul_right hw_comm).eq
  · intro h hh0
    rw [hd_eq h, hh0, zpow_zero, zpow_zero, mul_one]
  · intro a
    rw [hd_eq (Pi.single coordIdx a)]
    have hemb0 : (fun i : Fin s => (Pi.single coordIdx a : Fin p → ℤ) (emb i)) = 0 := by
      funext i
      have hne : emb i ≠ coordIdx := by
        intro heq
        exact (Nat.ne_of_lt i.2) (congrArg Fin.val heq)
      simp [hne]
    have hcoord : (Pi.single coordIdx a : Fin p → ℤ) coordIdx = a := by simp
    rw [hemb0, hcoord, q.hz1_zero, q.hc_zero, commutatorElement_one_left, mul_one, one_zpow, one_mul]
  · intro h
    rw [hZ_part h]
    exact hZ_mem h
  · have hw_word : IsGenWord T (T l * (T m_t)⁻¹) := by
      have h1 : T l = (T l) ^ (1 : ℤ) := (zpow_one _).symm
      have h2 : (T m_t)⁻¹ = (T m_t) ^ (-1 : ℤ) := (zpow_neg_one _).symm
      rw [h1, h2]
      exact (IsGenWord.gen_zpow T l 1).mul (IsGenWord.gen_zpow T m_t (-1))
    have hcomm_lin : IsCentralLin T (fun h0 : Fin s → ℤ => ⁅q.c h0, T l * (T m_t)⁻¹⁆) := by
      have hEq : (fun h0 : Fin s → ℤ => ⁅q.c h0, T l * (T m_t)⁻¹⁆) =
          (fun h0 : Fin s → ℤ => (⁅T l * (T m_t)⁻¹, q.c h0⁆)⁻¹) := by
        funext h0; rw [commutatorElement_inv]
      rw [hEq]
      exact (IsCentralLin.comm_genWord_left hG hw_word q.hc_comm_lin).inv hG
    have htot_lin : IsCentralLin T
        (fun h0 : Fin s → ℤ => q.z1 h0 * ⁅q.c h0, T l * (T m_t)⁻¹⁆) :=
      q.hz1_lin.mul hcomm_lin
    have hEq_poly : (fun h : Fin p → ℤ => d_map h * ((T l * (T m_t)⁻¹) ^ (h coordIdx))⁻¹) =
        (fun h : Fin p → ℤ =>
          ((fun h0 : Fin s → ℤ => q.z1 h0 * ⁅q.c h0, T l * (T m_t)⁻¹⁆)
            (fun i => h (emb i))) ^ (h coordIdx)) := by
      funext h; exact hZ_part h
    rw [hEq_poly]
    exact htot_lin.to_isCentralPolyDegLe2 hG emb coordIdx

/-! ### Stage 1 non-target list product and Van der Corput splitting -/

noncomputable def evalOtherTerm {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k q t : ℕ} (T : Fin k → G) (f : Fin k → X → ℂ)
    (v : Fin q → ℤ) (β : OtherTerm T t) (h : Fin t → ℤ) (n : ℤ) (y : X) : ℂ :=
  conjPow β.conjParity (cubeFunc S (T β.slot) (f β.slot) v (S.act (β.poly.eval n h) y))

noncomputable def evalOtherList {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k q t : ℕ} (T : Fin k → G) (f : Fin k → X → ℂ)
    (v : Fin q → ℤ) (others : List (OtherTerm T t)) (h : Fin t → ℤ) (n : ℤ) (y : X) : ℂ :=
  (others.map (fun β => evalOtherTerm S T f v β h n y)).prod

lemma measurable_evalOtherList {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k q t : ℕ} (T : Fin k → G) {f : Fin k → X → ℂ}
    (hfm : ∀ m, Measurable (f m)) (v : Fin q → ℤ)
    (others : List (OtherTerm T t)) (h : Fin t → ℤ) (n : ℤ) :
    Measurable (evalOtherList S T f v others h n) := by
  induction others with
  | nil => exact measurable_const
  | cons β tl ih =>
    have hEq : evalOtherList S T f v (β :: tl) h n =
        fun y => evalOtherTerm S T f v β h n y * evalOtherList S T f v tl h n y := rfl
    rw [hEq]
    exact (measurable_conjPow _
      ((measurable_cubeFunc S (T β.slot) (hfm β.slot) v).comp (S.mp _).measurable)).mul ih

lemma norm_evalOtherList_le_one {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k q t : ℕ} (T : Fin k → G) {f : Fin k → X → ℂ}
    (hfb : ∀ m x, ‖f m x‖ ≤ 1) (v : Fin q → ℤ)
    (others : List (OtherTerm T t)) (h : Fin t → ℤ) (n : ℤ) (y : X) :
    ‖evalOtherList S T f v others h n y‖ ≤ 1 := by
  induction others with
  | nil => simp [evalOtherList]
  | cons β tl ih =>
    change ‖evalOtherTerm S T f v β h n y * evalOtherList S T f v tl h n y‖ ≤ 1
    rw [norm_mul]
    refine mul_le_one_nonneg (norm_nonneg _) ?_ (norm_nonneg _) ih
    unfold evalOtherTerm
    rw [norm_conjPow]
    exact norm_cubeFunc_le_one S _ (hfb _) v _

lemma list_prod_filter_partition {α : Type*} (L : List α) (p : α → Bool) (g : α → ℂ) :
    (L.map g).prod =
      ((L.filter (fun x => !p x)).map g).prod * ((L.filter p).map g).prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    cases hp : p hd
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.prod_cons]
      rw [ih]; ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
      rw [ih]; ring

noncomputable def evalDroppedOthers {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G)
    (S : MPSystem G X μ) {k q t : ℕ} (T : Fin k → G) (f : Fin k → X → ℂ)
    (v : Fin q → ℤ) (others : List (OtherTerm T t)) (piv : OtherTerm T t)
    (h_ext : Fin (t + 1) → ℤ) (z : X) : ℂ :=
  open Classical in
  (((rawChildren hG others piv).filter (fun c => !decide (1 ≤ petWeight c.poly))).map
    (fun c => conjPow c.conjParity
      (cubeFunc S (T c.slot) (f c.slot) v
        (S.act (c.poly.z0 h_ext * c.poly.c h_ext) z)))).prod

lemma norm_evalDroppedOthers_le_one {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G)
    (S : MPSystem G X μ) {k q t : ℕ} (T : Fin k → G) {f : Fin k → X → ℂ}
    (hfb : ∀ m x, ‖f m x‖ ≤ 1) (v : Fin q → ℤ)
    (others : List (OtherTerm T t)) (piv : OtherTerm T t)
    (h_ext : Fin (t + 1) → ℤ) (z : X) :
    ‖evalDroppedOthers hG S T f v others piv h_ext z‖ ≤ 1 := by
  classical
  unfold evalDroppedOthers
  generalize ((rawChildren hG others piv).filter _) = L
  induction L with
  | nil => simp
  | cons c tl ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul]
    refine mul_le_one_nonneg (norm_nonneg _) ?_ (norm_nonneg _) ih
    rw [norm_conjPow]
    exact norm_cubeFunc_le_one S _ (hfb _) v _

lemma otherList_vdc_split {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G)
    (S : MPSystem G X μ) {k q t : ℕ} (T : Fin k → G) (f : Fin k → X → ℂ)
    (v : Fin q → ℤ) (others : List (OtherTerm T t)) (piv : OtherTerm T t)
    (h : Fin t → ℤ) (a n : ℤ) (z : X) :
    starRingEnd ℂ (evalOtherList S T f v others h n (S.act ((piv.poly.eval n h)⁻¹) z)) *
        evalOtherList S T f v others h (n + a) (S.act ((piv.poly.eval n h)⁻¹) z) =
      evalDroppedOthers hG S T f v others piv (snocVec h a) z *
        evalOtherList S T f v (stepOthers hG others piv) (snocVec h a) n z := by
  classical
  let h_ext : Fin (t + 1) → ℤ := snocVec h a
  have hinit : (fun s : Fin t => h_ext s.castSucc) = h := by
    funext s; exact snocVec_castSucc h a s
  have hlast : h_ext (Fin.last t) = a := snocVec_last h a
  have hraw :
      starRingEnd ℂ (evalOtherList S T f v others h n (S.act ((piv.poly.eval n h)⁻¹) z)) *
        evalOtherList S T f v others h (n + a) (S.act ((piv.poly.eval n h)⁻¹) z) =
      evalOtherList S T f v (rawChildren hG others piv) h_ext n z := by
    induction others with
    | nil => simp [evalOtherList, rawChildren]
    | cons β tl ih =>
      have h_unsh : starRingEnd ℂ
          (evalOtherTerm S T f v β h n (S.act ((piv.poly.eval n h)⁻¹) z)) =
          evalOtherTerm S T f v (unshiftedChild hG β piv) h_ext n z := by
        unfold evalOtherTerm unshiftedChild
        rw [star_conjPow, ← S.act_mul]
        congr 3
        rw [SymPoly.mul_eval hG, SymPoly.inv_eval hG, SymPoly.extend_eval, SymPoly.extend_eval,
          hinit]
      have h_sh :
          evalOtherTerm S T f v β h (n + a) (S.act ((piv.poly.eval n h)⁻¹) z) =
          evalOtherTerm S T f v (shiftedChild hG β piv) h_ext n z := by
        unfold evalOtherTerm shiftedChild
        rw [← S.act_mul]
        congr 3
        rw [SymPoly.mul_eval hG, SymPoly.inv_eval hG, SymPoly.shiftLast_eval hG,
          SymPoly.extend_eval, hinit, hlast]
      simp only [evalOtherList, rawChildren, List.map_cons, List.prod_cons, List.flatMap_cons,
        List.cons_append, List.nil_append, map_mul]
      calc (starRingEnd ℂ (evalOtherTerm S T f v β h n (S.act (piv.poly.eval n h)⁻¹ z)) *
              starRingEnd ℂ ((List.map (fun β => evalOtherTerm S T f v β h n (S.act (piv.poly.eval n h)⁻¹ z)) tl).prod)) *
            (evalOtherTerm S T f v β h (n + a) (S.act (piv.poly.eval n h)⁻¹ z) *
              (List.map (fun β => evalOtherTerm S T f v β h (n + a) (S.act (piv.poly.eval n h)⁻¹ z)) tl).prod)
          = (starRingEnd ℂ (evalOtherTerm S T f v β h n (S.act (piv.poly.eval n h)⁻¹ z)) *
              evalOtherTerm S T f v β h (n + a) (S.act (piv.poly.eval n h)⁻¹ z)) *
            (starRingEnd ℂ (evalOtherList S T f v tl h n (S.act (piv.poly.eval n h)⁻¹ z)) *
              evalOtherList S T f v tl h (n + a) (S.act (piv.poly.eval n h)⁻¹ z)) := by
              unfold evalOtherList; ring
        _ = (evalOtherTerm S T f v (unshiftedChild hG β piv) h_ext n z *
              evalOtherTerm S T f v (shiftedChild hG β piv) h_ext n z) *
            evalOtherList S T f v (rawChildren hG tl piv) h_ext n z := by
              rw [h_unsh, h_sh, ih]
        _ = _ := by unfold evalOtherList rawChildren; ring
  rw [hraw]
  unfold evalOtherList stepOthers evalDroppedOthers
  rw [list_prod_filter_partition (rawChildren hG others piv)
    (fun c => decide (1 ≤ petWeight c.poly))]
  congr 1
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_filter] at hc
  have hw0 : petWeight c.poly = 0 := by
    have hnot : ¬ (1 ≤ petWeight c.poly) := by simpa using hc.2
    omega
  unfold evalOtherTerm
  rw [eval_const_of_petWeight_zero c.poly hw0 n h_ext]

/-! ### Stage 2 closed-form central PET (`stage2_central_pet`) -/

def stage2Shifts {G : Type*} [Group G] :
    {m : ℕ} → (Fin m → G) → G → (Fin (m + 1) → ℤ) → Fin (m + 1) → G
  | 0, _, B_tar, u => fun _ => B_tar ^ (u 0)
  | m + 1, B, B_tar, u =>
      consVec (B_tar ^ (u 0))
        (stage2Shifts
          (fun i : Fin m => B i.succ * (B 0)⁻¹)
          (B_tar * (B 0)⁻¹)
          (fun i : Fin (m + 1) => u i.succ))

lemma stage2Shifts_eq_closed_form {G : Type*} [Group G]
    {m : ℕ} (B : Fin m → G) (B_tar : G)
    (hB : ∀ i, B i ∈ Subgroup.center G) (hB_tar : B_tar ∈ Subgroup.center G)
    (u : Fin (m + 1) → ℤ) (j : Fin (m + 1)) :
    stage2Shifts B B_tar u j =
      (if hj : j.1 = 0 then B_tar else B_tar * (B ⟨j.1 - 1, by omega⟩)⁻¹) ^ (u j) := by
  induction m generalizing B_tar with
  | zero =>
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    rfl
  | succ m ih =>
    dsimp [stage2Shifts]
    by_cases hj0 : j.1 = 0
    · have hjeq : j = 0 := Fin.ext hj0
      subst hjeq
      simp
    · let j' : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
      have hjeq : j = j'.succ := by apply Fin.ext; dsimp [j']; omega
      rw [hjeq, consVec_succ]
      have hB' : ∀ i : Fin m, B i.succ * (B 0)⁻¹ ∈ Subgroup.center G :=
        fun i => Subgroup.mul_mem _ (hB i.succ) (Subgroup.inv_mem _ (hB 0))
      have hBt' : B_tar * (B 0)⁻¹ ∈ Subgroup.center G :=
        Subgroup.mul_mem _ hB_tar (Subgroup.inv_mem _ (hB 0))
      rw [ih _ _ hB' hBt' (fun i => u i.succ) j']
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hj'0 : j'.1 = 0
      · simp only [hj'0, ↓reduceDIte]
        rfl
      · simp only [hj'0, ↓reduceDIte]
        congr 1
        let k : Fin m := ⟨j'.1 - 1, by omega⟩
        have hks : k.succ = (⟨j'.1, by omega⟩ : Fin (m + 1)) := by
          apply Fin.ext; dsimp [k]; omega
        change B_tar * (B 0)⁻¹ * (B k.succ * (B 0)⁻¹)⁻¹ = B_tar * (B ⟨j'.1, _⟩)⁻¹
        calc B_tar * (B 0)⁻¹ * (B k.succ * (B 0)⁻¹)⁻¹
            = B_tar * (B 0)⁻¹ * (B 0 * (B k.succ)⁻¹) := by rw [mul_inv_rev, inv_inv]
          _ = B_tar * (B k.succ)⁻¹ := by group
          _ = B_tar * (B ⟨j'.1, by omega⟩)⁻¹ := by rw [hks]

/-- Helper step inequality `2 * √(𝔼_a (4 * (avgSymBox G_a)^(2^(-r)))) ≤ 4 * (avgSymBox G)^(2^(-(r+1)))`. -/
lemma two_mul_sqrt_four_avg {m N : ℕ} (hN : 1 ≤ N) (r : ℕ)
    (X_a : ℤ → ℝ) (G : (Fin (m + 1) → ℤ) → ℝ)
    (hG0 : ∀ u, 0 ≤ G u)
    (hXG : ∀ a ∈ symBox N,
      X_a a ≤ 4 * (avgSymBox N (fun v' : Fin m → ℤ => G (consVec a v'))) ^ ((2 : ℝ) ^ (-(r : ℤ)))) :
    2 * Real.sqrt ((2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N, X_a a) ≤
      4 * (avgSymBox N G) ^ ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) := by
  have hpos := two_mul_sub_one_pos hN
  have hsum_le :
      (2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N, X_a a ≤
      4 * ((2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N,
        (avgSymBox N (fun v' : Fin m → ℤ => G (consVec a v'))) ^ ((2 : ℝ) ^ (-(r : ℤ)))) := by
    calc (2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N, X_a a
        ≤ (2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N,
            4 * (avgSymBox N (fun v' : Fin m → ℤ => G (consVec a v'))) ^ ((2 : ℝ) ^ (-(r : ℤ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hXG) (inv_nonneg.mpr hpos.le)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hconc :
      (2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N,
        (avgSymBox N (fun v' : Fin m → ℤ => G (consVec a v'))) ^ ((2 : ℝ) ^ (-(r : ℤ))) ≤
      (avgSymBox N G) ^ ((2 : ℝ) ^ (-(r : ℤ))) := by
    let H : (Fin 1 → ℤ) → ℝ := fun u =>
      avgSymBox N (fun v' : Fin m → ℤ => G (consVec (u 0) v'))
    have hH0 : ∀ u, 0 ≤ H u := fun u => avgSymBox_nonneg hN fun _ => hG0 _
    have h1 := avgSymBox_rpow_two_neg_le hN r H hH0
    have havg0 : ∀ K : (Fin 0 → ℤ) → ℝ, avgSymBox N K = K Fin.elim0 := by
      intro K
      unfold avgSymBox
      have hpi0 : Fintype.piFinset (fun _ : Fin 0 => symBox N) = {Fin.elim0} := by
        ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
      rw [hpi0, Finset.sum_singleton, pow_zero, inv_one, one_mul]
    rw [avgSymBox_cons, avgSymBox_cons] at h1
    simp_rw [havg0] at h1
    dsimp [H] at h1
    rwa [← avgSymBox_cons G] at h1
  have hexp : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(r : ℤ)) * ((1 : ℝ) / 2) := by
    have h1 : (-((r + 1 : ℕ) : ℤ)) = -(r : ℤ) + (-1 : ℤ) := by omega
    rw [h1, zpow_add₀ (by norm_num)]; norm_num
  calc 2 * Real.sqrt ((2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N, X_a a)
      ≤ 2 * Real.sqrt (4 * (avgSymBox N G) ^ ((2 : ℝ) ^ (-(r : ℤ)))) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          exact le_trans hsum_le (mul_le_mul_of_nonneg_left hconc (by norm_num))
    _ = 4 * (avgSymBox N G) ^ ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_eq_rpow, ← Real.rpow_mul (avgSymBox_nonneg hN hG0), ← hexp]
          ring

/-- Stage 2 closed-form central PET elimination of `m` auxiliary central frequencies
plus `1` target central frequency (`m` square-root steps + `1` final step). -/
lemma stage2_central_pet {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ (m : ℕ) {I : Finset ℤ} (_hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
      (B : Fin m → G) (_hB : ∀ i, B i ∈ Subgroup.center G)
      (Ψ_aux : Fin m → X → ℂ)
      (_hΨm : ∀ i, Measurable (Ψ_aux i))
      (_hΨb : ∀ i y, ‖Ψ_aux i y‖ ≤ 1)
      (B_tar : G) (_hB_tar : B_tar ∈ Subgroup.center G)
      (c₀ : G)
      (F_tar : X → ℂ) (_hFm : Measurable F_tar) (_hFb : ∀ y, ‖F_tar y‖ ≤ 1),
      ∫ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I,
          F_tar (S.act (B_tar ^ n * c₀) y) *
            (∏ i : Fin m, Ψ_aux i (S.act ((B i) ^ n) y))‖ ^ 2 ∂μ ≤
        4 * (avgSymBox N (fun u : Fin (m + 1) → ℤ =>
          ‖∫ w, ccBoxSigned S (stage2Shifts B B_tar u) F_tar w ∂μ‖)) ^
            ((2 : ℝ) ^ (-(m : ℤ))) := by
  intro m
  induction m with
  | zero =>
    intro I hI B _ Ψ_aux _ _ B_tar _ c₀ F_tar hFm hFb
    have hprod0 : ∀ (n : ℤ) (y : X), (∏ i : Fin 0, Ψ_aux i (S.act ((B i) ^ n) y)) = 1 :=
      fun _ _ => by simp
    simp_rw [hprod0, mul_one]
    have hvdc := vdc_final_step S hN hI
      (fun n y => F_tar (S.act (B_tar ^ n * c₀) y))
      (fun _ _ => hFm.comp (S.mp _).measurable)
      (fun _ _ _ => hFb _)
      (fun n => B_tar ^ n * c₀)
      (fun a z => ccBoxSigned S (fun _ : Fin 1 => B_tar ^ a) F_tar z)
      (fun a _ n _ z => by
        have h1 : (B_tar ^ n * c₀) * (B_tar ^ n * c₀)⁻¹ = 1 := mul_inv_cancel _
        have h2 : (B_tar ^ (n + a) * c₀) * (B_tar ^ n * c₀)⁻¹ = B_tar ^ a := by
          rw [add_comm n a, zpow_add, mul_assoc (B_tar ^ a), mul_inv_cancel_right]
        simp_rw [← S.act_mul, h1, h2, S.act_one]
        have hsnoc : (fun _ : Fin 1 => B_tar ^ a) = snocVec (Fin.elim0 : Fin 0 → G) (B_tar ^ a) := by
          funext j
          have hj : j = Fin.last 0 := Fin.ext (by omega)
          rw [hj, snocVec_last]
        rw [hsnoc, ← ccBoxSigned_snoc, ccBoxSigned_zero, ccBoxSigned_zero])
    have havg1 : ((2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N,
        ‖∫ z, ccBoxSigned S (fun _ : Fin 1 => B_tar ^ a) F_tar z ∂μ‖) =
        avgSymBox N (fun u : Fin 1 → ℤ =>
          ‖∫ w, ccBoxSigned S (stage2Shifts B B_tar u) F_tar w ∂μ‖) := by
      rw [avgSymBox_cons]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      unfold avgSymBox
      have hpi0 : Fintype.piFinset (fun _ : Fin 0 => symBox N) = {Fin.elim0} := by
        ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
      rw [hpi0, Finset.sum_singleton, pow_zero, inv_one, one_mul]
      rfl
    rw [havg1] at hvdc
    have hnonneg : 0 ≤ avgSymBox N (fun u : Fin 1 → ℤ =>
        ‖∫ w, ccBoxSigned S (stage2Shifts B B_tar u) F_tar w ∂μ‖) :=
      avgSymBox_nonneg hN fun _ => norm_nonneg _
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Real.rpow_one]
    linarith
  | succ m ih =>
    intro I hI B hB Ψ_aux hΨm hΨb B_tar hB_tar c₀ F_tar hFm hFb
    let B₀ : G := B 0
    have hB₀ : B₀ ∈ Subgroup.center G := hB 0
    let B' : Fin m → G := fun i => B i.succ * B₀⁻¹
    have hB' : ∀ i, B' i ∈ Subgroup.center G :=
      fun i => Subgroup.mul_mem _ (hB i.succ) (Subgroup.inv_mem _ hB₀)
    let B_tar' : G := B_tar * B₀⁻¹
    have hB_tar' : B_tar' ∈ Subgroup.center G :=
      Subgroup.mul_mem _ hB_tar (Subgroup.inv_mem _ hB₀)
    let W : ℤ → X → ℂ := fun a z =>
      starRingEnd ℂ (Ψ_aux 0 z) * Ψ_aux 0 (S.act (B₀ ^ a) z)
    let F_tar' : ℤ → X → ℂ := fun a w =>
      starRingEnd ℂ (F_tar w) * F_tar (S.act (B_tar ^ a) w)
    let Ψ_aux' : ℤ → Fin m → X → ℂ := fun a i z =>
      starRingEnd ℂ (Ψ_aux i.succ z) * Ψ_aux i.succ (S.act ((B i.succ) ^ a) z)
    let Φ : ℤ → ℤ → X → ℂ := fun a n z =>
      F_tar' a (S.act (B_tar' ^ n * c₀) z) *
        (∏ i : Fin m, Ψ_aux' a i (S.act ((B' i) ^ n) z))
    have hvdc := vdc_cs_step S hN hI
      (fun n y => F_tar (S.act (B_tar ^ n * c₀) y) *
        (∏ i : Fin (m + 1), Ψ_aux i (S.act ((B i) ^ n) y)))
      (fun _ _ => (hFm.comp (S.mp _).measurable).mul
        (Finset.measurable_prod _ fun i _ => (hΨm i).comp (S.mp _).measurable))
      (fun _ _ _ => by
        rw [norm_mul]
        refine mul_le_one_nonneg (norm_nonneg _) (hFb _) (norm_nonneg _) ?_
        rw [norm_prod]
        exact finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun i _ => hΨb i _)
      (fun n => B₀ ^ n)
      W Φ
      (fun a _ z => by
        dsimp [W]; rw [norm_mul, RCLike.norm_conj]
        exact mul_le_one_nonneg (norm_nonneg _) (hΨb _ _) (norm_nonneg _) (hΨb _ _))
      (fun _ _ _ _ =>
        (((continuous_star.measurable.comp hFm).mul (hFm.comp (S.mp _).measurable)).comp
          (S.mp _).measurable).mul
          (Finset.measurable_prod _ fun i _ =>
            (((continuous_star.measurable.comp (hΨm i.succ)).mul
              ((hΨm i.succ).comp (S.mp _).measurable)).comp (S.mp _).measurable)))
      (fun a _ n _ z => by
        dsimp [Φ, F_tar', Ψ_aux']
        rw [norm_mul]
        refine mul_le_one_nonneg (norm_nonneg _) ?_ (norm_nonneg _) ?_
        · rw [norm_mul, RCLike.norm_conj]
          exact mul_le_one_nonneg (norm_nonneg _) (hFb _) (norm_nonneg _) (hFb _)
        · rw [norm_prod]
          refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun i _ => ?_
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_one_nonneg (norm_nonneg _) (hΨb _ _) (norm_nonneg _) (hΨb _ _))
      (fun a _ n _ z => by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [map_mul, map_prod, ← S.act_mul]
        have h0_un : B₀ ^ n * (B₀ ^ n)⁻¹ = 1 := mul_inv_cancel _
        have h0_sh : B₀ ^ (n + a) * (B₀ ^ n)⁻¹ = B₀ ^ a := by
          rw [add_comm n a, zpow_add, mul_inv_cancel_right]
        have htar_un : (B_tar ^ n * c₀) * (B₀ ^ n)⁻¹ = B_tar' ^ n * c₀ := by
          have hc1 : Commute c₀ ((B₀⁻¹) ^ n) :=
            (center_commute (Subgroup.zpow_mem _ (Subgroup.inv_mem _ hB₀) n) c₀).symm
          have hc2 : Commute B_tar B₀⁻¹ := center_commute hB_tar B₀⁻¹
          rw [← inv_zpow, mul_assoc, hc1.eq, ← mul_assoc, ← hc2.mul_zpow n]
        have htar_sh : (B_tar ^ (n + a) * c₀) * (B₀ ^ n)⁻¹ = B_tar ^ a * (B_tar' ^ n * c₀) := by
          rw [add_comm n a, zpow_add, mul_assoc (B_tar ^ a), mul_assoc (B_tar ^ a), htar_un]
        have haux_un : ∀ i : Fin m, (B i.succ) ^ n * (B₀ ^ n)⁻¹ = (B' i) ^ n := by
          intro i
          rw [← inv_zpow, ← (center_commute (hB i.succ) B₀⁻¹).mul_zpow n]
        have haux_sh : ∀ i : Fin m, (B i.succ) ^ (n + a) * (B₀ ^ n)⁻¹ =
            (B i.succ) ^ a * (B' i) ^ n := by
          intro i
          rw [add_comm n a, zpow_add, mul_assoc, haux_un i]
        change (starRingEnd ℂ (F_tar (S.act ((B_tar ^ n * c₀) * (B₀ ^ n)⁻¹) z)) *
            (starRingEnd ℂ (Ψ_aux 0 (S.act (B₀ ^ n * (B₀ ^ n)⁻¹) z)) *
              ∏ i : Fin m, starRingEnd ℂ (Ψ_aux i.succ (S.act ((B i.succ) ^ n * (B₀ ^ n)⁻¹) z)))) *
          (F_tar (S.act ((B_tar ^ (n + a) * c₀) * (B₀ ^ n)⁻¹) z) *
            (Ψ_aux 0 (S.act (B₀ ^ (n + a) * (B₀ ^ n)⁻¹) z) *
              ∏ i : Fin m, Ψ_aux i.succ (S.act ((B i.succ) ^ (n + a) * (B₀ ^ n)⁻¹) z))) =
          W a z * Φ a n z
        rw [h0_un, h0_sh, htar_un, htar_sh, S.act_one]
        simp_rw [haux_un, haux_sh]
        dsimp [W, Φ, F_tar', Ψ_aux']
        have hact_tar : S.act (B_tar ^ a * (B_tar' ^ n * c₀)) z =
            S.act (B_tar ^ a) (S.act (B_tar' ^ n * c₀) z) := S.act_mul _ _ _
        have hact_aux : ∀ i : Fin m, S.act ((B i.succ) ^ a * (B' i) ^ n) z =
            S.act ((B i.succ) ^ a) (S.act ((B' i) ^ n) z) := fun i => S.act_mul _ _ _
        rw [hact_tar]
        simp_rw [hact_aux]
        rw [Finset.prod_mul_distrib]
        ring)
    refine le_trans hvdc ?_
    refine two_mul_sqrt_four_avg hN m
      (fun a => ∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ)
      (fun u => ‖∫ w, ccBoxSigned S (stage2Shifts B B_tar u) F_tar w ∂μ‖)
      (fun _ => norm_nonneg _) fun a _ => ?_
    have hih := ih (le_trans (shiftInter_subset a) hI) B' hB' (Ψ_aux' a)
      (fun i => (continuous_star.measurable.comp (hΨm i.succ)).mul
        ((hΨm i.succ).comp (S.mp _).measurable))
      (fun i y => by
        dsimp [Ψ_aux']; rw [norm_mul, RCLike.norm_conj]
        exact mul_le_one_nonneg (norm_nonneg _) (hΨb _ _) (norm_nonneg _) (hΨb _ _))
      B_tar' hB_tar' c₀ (F_tar' a)
      ((continuous_star.measurable.comp hFm).mul (hFm.comp (S.mp _).measurable))
      (fun y => by
        dsimp [F_tar']; rw [norm_mul, RCLike.norm_conj]
        exact mul_le_one_nonneg (norm_nonneg _) (hFb _) (norm_nonneg _) (hFb _))
    refine le_trans hih (le_of_eq ?_)
    congr 2
    unfold avgSymBox
    congr 1
    refine Finset.sum_congr rfl fun u' _ => ?_
    dsimp only
    congr 1; congr 1; funext w
    rw [ccBoxSigned_cons]
    rfl

/-! ### Explicit binary enumeration of non-trivial Boolean vectors for Stage 2 -/

def boolVecEquiv : (n : ℕ) → ((Fin n → Bool) ≃ Fin (2 ^ n))
  | 0 =>
    { toFun := fun _ => ⟨0, by decide⟩
      invFun := fun _ => Fin.elim0
      left_inv := fun σ => funext fun i => Fin.elim0 i
      right_inv := fun k => Fin.ext (by omega) }
  | n + 1 =>
    let ih := boolVecEquiv n
    { toFun := fun σ =>
        if σ (Fin.last n) then
          ⟨2 ^ n + (ih (fun i => σ i.castSucc)).1, by
            have := (ih (fun i => σ i.castSucc)).2; rw [Nat.pow_succ]; omega⟩
        else
          ⟨(ih (fun i => σ i.castSucc)).1, by
            have := (ih (fun i => σ i.castSucc)).2; rw [Nat.pow_succ]; omega⟩
      invFun := fun k =>
        if hk : k.1 < 2 ^ n then
          snocVec (ih.symm ⟨k.1, hk⟩) false
        else
          snocVec (ih.symm ⟨k.1 - 2 ^ n, by
            have hk2 : k.1 < 2 ^ n * 2 := by simpa [Nat.pow_succ] using k.2
            omega⟩) true
      left_inv := fun σ => by
        dsimp
        have hlt := (ih (fun i => σ i.castSucc)).2
        cases hlast : σ (Fin.last n)
        · simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, Fin.eta,
            Equiv.symm_apply_apply]
          rw [← hlast, snocVec_init_last]
        · have hnot : ¬ (2 ^ n + (ih (fun i => σ i.castSucc)).1 < 2 ^ n) := by omega
          simp only [↓reduceIte, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta,
            Equiv.symm_apply_apply]
          rw [← hlast, snocVec_init_last]
      right_inv := fun k => by
        dsimp
        by_cases hk : k.1 < 2 ^ n
        · simp only [hk, ↓reduceDIte, snocVec_last, Bool.false_eq_true, ↓reduceIte]
          apply Fin.ext; dsimp
          have hinit : (fun i : Fin n => snocVec (ih.symm ⟨k.1, hk⟩) false i.castSucc) =
              ih.symm ⟨k.1, hk⟩ := funext fun i => snocVec_castSucc _ _ i
          rw [hinit, Equiv.apply_symm_apply]
        · simp only [hk, ↓reduceDIte, snocVec_last, ↓reduceIte]
          apply Fin.ext; dsimp
          have hk2 : k.1 < 2 ^ n * 2 := by simpa [Nat.pow_succ] using k.2
          have hinit : (fun i : Fin n =>
              snocVec (ih.symm ⟨k.1 - 2 ^ n, by omega⟩) true i.castSucc) =
              ih.symm ⟨k.1 - 2 ^ n, by omega⟩ := funext fun i => snocVec_castSucc _ _ i
          rw [hinit, Equiv.apply_symm_apply]
          dsimp; omega }

lemma boolVecEquiv_zero_vec (n : ℕ) :
    (boolVecEquiv n (fun _ => false)).1 = 0 := by
  induction n with
  | zero => simp [boolVecEquiv]
  | succ n ih =>
    dsimp [boolVecEquiv]
    exact ih

lemma boolVecEquiv_eq_zero_iff (n : ℕ) (σ : Fin n → Bool) :
    (boolVecEquiv n σ).1 = 0 ↔ σ = (fun _ => false) := by
  constructor
  · intro h
    apply (boolVecEquiv n).injective
    apply Fin.ext
    rw [h, boolVecEquiv_zero_vec]
  · rintro rfl
    exact boolVecEquiv_zero_vec n

/-- Bijection between `Fin (2 * (2 ^ M₂ - 1))` and `{ (σ, δ) : (Fin M₂ → Bool) × Bool | σ ≠ 0 }`. -/
def auxPairEquiv (M₂ : ℕ) :
    Fin (2 * (2 ^ M₂ - 1)) ≃ { p : (Fin M₂ → Bool) × Bool // p.1 ≠ (fun _ => false) } where
  toFun idx :=
    let K := 2 ^ M₂
    have hK : 1 ≤ K := Nat.one_le_two_pow
    if hlt : idx.1 < K - 1 then
      let σ := (boolVecEquiv M₂).symm ⟨idx.1 + 1, by omega⟩
      ⟨(σ, false), by
        intro h0
        have := (boolVecEquiv_eq_zero_iff M₂ σ).mpr h0
        rw [Equiv.apply_symm_apply] at this
        dsimp at this; omega⟩
    else
      let σ := (boolVecEquiv M₂).symm ⟨idx.1 - (K - 1) + 1, by have := idx.2; omega⟩
      ⟨(σ, true), by
        intro h0
        have := (boolVecEquiv_eq_zero_iff M₂ σ).mpr h0
        rw [Equiv.apply_symm_apply] at this
        dsimp at this; omega⟩
  invFun p :=
    let K := 2 ^ M₂
    let k := (boolVecEquiv M₂ p.1.1).1
    have hk_lt : k < K := (boolVecEquiv M₂ p.1.1).2
    have hk_ne : k ≠ 0 := fun h0 => p.2 ((boolVecEquiv_eq_zero_iff M₂ p.1.1).mp h0)
    if p.1.2 then
      ⟨(K - 1) + (k - 1), by omega⟩
    else
      ⟨k - 1, by omega⟩
  left_inv idx := by
    dsimp
    by_cases hlt : idx.1 < 2 ^ M₂ - 1
    · simp only [hlt, ↓reduceDIte, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte]
      apply Fin.ext; exact Nat.add_sub_cancel idx.1 1
    · simp only [hlt, ↓reduceDIte, Equiv.apply_symm_apply, ↓reduceIte]
      apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨⟨σ, δ⟩, hσ⟩
    have hk_lt : (boolVecEquiv M₂ σ).1 < 2 ^ M₂ := (boolVecEquiv M₂ σ).2
    have hk_ne : (boolVecEquiv M₂ σ).1 ≠ 0 :=
      fun h0 => hσ ((boolVecEquiv_eq_zero_iff M₂ σ).mp h0)
    cases δ
    · have hlt : (boolVecEquiv M₂ σ).1 - 1 < 2 ^ M₂ - 1 := by omega
      apply Subtype.ext
      dsimp
      simp only [hlt, ↓reduceDIte]
      congr 1
      have hfin : (⟨(boolVecEquiv M₂ σ).1 - 1 + 1, by omega⟩ : Fin (2 ^ M₂)) =
          boolVecEquiv M₂ σ := by apply Fin.ext; dsimp; omega
      rw [hfin, Equiv.symm_apply_apply]
    · have hnot : ¬ ((2 ^ M₂ - 1) + ((boolVecEquiv M₂ σ).1 - 1) < 2 ^ M₂ - 1) := by omega
      apply Subtype.ext
      dsimp
      simp only [hnot, ↓reduceDIte]
      congr 1
      have hfin : (⟨(2 ^ M₂ - 1 + ((boolVecEquiv M₂ σ).1 - 1)) - (2 ^ M₂ - 1) + 1, by omega⟩ :
          Fin (2 ^ M₂)) = boolVecEquiv M₂ σ := by apply Fin.ext; dsimp; omega
      rw [hfin, Equiv.symm_apply_apply]

lemma prod_auxPair_split {M : Type*} [CommMonoid M] (M₂ : ℕ)
    (f : (Fin M₂ → Bool) → Bool → M) :
    (∏ i : Fin (2 * (2 ^ M₂ - 1)),
      f ((auxPairEquiv M₂ i).1.1) ((auxPairEquiv M₂ i).1.2)) =
    (∏ σ ∈ (Finset.univ : Finset (Fin M₂ → Bool)).erase (fun _ => false), f σ false) *
      (∏ σ ∈ (Finset.univ : Finset (Fin M₂ → Bool)).erase (fun _ => false), f σ true) := by
  classical
  rw [(auxPairEquiv M₂).prod_comp (fun p => f p.1.1 p.1.2)]
  rw [← Finset.prod_mul_distrib]
  have hbool : ∀ σ : Fin M₂ → Bool,
      f σ false * f σ true = ∏ δ ∈ (Finset.univ : Finset Bool), f σ δ := by
    intro σ
    rw [Fintype.prod_bool, mul_comm]
  simp_rw [hbool]
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_product, Finset.mem_erase]
    exact ⟨⟨p.2, Finset.mem_univ _⟩, Finset.mem_univ _⟩
  · intro p₁ _ p₂ _ h
    exact Subtype.ext h
  · intro q hq
    rw [Finset.mem_product, Finset.mem_erase] at hq
    exact ⟨⟨q, hq.1.1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-! ### Shift vector assembly and prefix `CC`-direction helpers -/

/-- Zero-extension of `h_past : Fin t → ℤ` to `Fin n → ℤ`. -/
def zeroExtendVec (n : ℕ) {t : ℕ} (h_past : Fin t → ℤ) (i : Fin n) : ℤ :=
  if hi : i.1 < t then h_past ⟨i.1, hi⟩ else 0

/-- Assemble a full shift vector in `Fin (M₁ + 1 + L) → ℤ` from `h_past : Fin t → ℤ`
and remaining coordinates `u_rem : Fin ((L + 1) + r) → ℤ` when `t + r = M₁`. -/
def assembleFullShift {M₁ L t r : ℕ} (_htr : t + r = M₁)
    (h_past : Fin t → ℤ) (u_rem : Fin ((L + 1) + r) → ℤ) :
    Fin (M₁ + 1 + L) → ℤ :=
  fun i => if hi : i.1 < t then h_past ⟨i.1, hi⟩ else u_rem ⟨i.1 - t, by omega⟩

lemma assembleFullShift_zero {M₁ L : ℕ}
    (h_past : Fin 0 → ℤ) (u_rem : Fin ((L + 1) + M₁) → ℤ) :
    assembleFullShift (Nat.zero_add M₁) h_past u_rem =
      fun i : Fin (M₁ + 1 + L) => u_rem ⟨i.1, by omega⟩ := by
  funext i
  simp [assembleFullShift]

lemma assembleFullShift_step {M₁ L t r : ℕ} (htr : t + (r + 1) = M₁)
    (h_past : Fin t → ℤ) (a : ℤ) (u' : Fin ((L + 1) + r) → ℤ) :
    assembleFullShift (by omega : (t + 1) + r = M₁) (snocVec h_past a) u' =
      assembleFullShift htr h_past (consVec a u') := by
  funext i
  dsimp [assembleFullShift, snocVec]
  by_cases h1 : i.1 < t
  · have h2 : i.1 < t + 1 := by omega
    simp only [h2, h1, ↓reduceDIte]
  · by_cases h2 : i.1 < t + 1
    · simp only [h2, h1, ↓reduceDIte]
      have hidx : (⟨i.1 - t, by omega⟩ : Fin (((L + 1) + r) + 1)) = 0 := by
        apply Fin.ext; dsimp; omega
      rw [hidx, consVec_zero]
    · simp only [h2, h1, ↓reduceDIte]
      have hidx : (⟨i.1 - t, by omega⟩ : Fin (((L + 1) + r) + 1)) =
          (⟨i.1 - (t + 1), by omega⟩ : Fin ((L + 1) + r)).succ := by
        apply Fin.ext; dsimp; omega
      rw [hidx, consVec_succ]

lemma assembleFullShift_done_proj {M₁ L t : ℕ} (htr : t + 0 = M₁)
    (h_past : Fin t → ℤ) (a' : ℤ) (u_s2 : Fin L → ℤ) (i : Fin (M₁ + 1)) :
    assembleFullShift htr h_past (consVec a' u_s2) ⟨i.1, by omega⟩ =
      if hi : i.1 < t then h_past ⟨i.1, hi⟩ else a' := by
  dsimp [assembleFullShift]
  by_cases hi : i.1 < t
  · simp only [hi, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]
    have hidx : (⟨i.1 - t, by omega⟩ : Fin (L + 1)) = 0 := by
      apply Fin.ext; dsimp; omega
    rw [hidx, consVec_zero]

lemma assembleFullShift_done_u {M₁ L t : ℕ} (htr : t + 0 = M₁)
    (h_past : Fin t → ℤ) (a' : ℤ) (u_s2 : Fin L → ℤ) (j : Fin L) :
    assembleFullShift htr h_past (consVec a' u_s2) ⟨M₁ + 1 + j.1, by omega⟩ = u_s2 j := by
  dsimp [assembleFullShift]
  have hnot : ¬ (M₁ + 1 + j.1 < t) := by omega
  simp only [hnot, ↓reduceDIte]
  have hidx : (⟨M₁ + 1 + j.1 - t, by omega⟩ : Fin (L + 1)) = j.succ := by
    apply Fin.ext; dsimp; omega
  rw [hidx, consVec_succ]

/-- Prefix of `t` `CC`-phase direction elements evaluated on `h_past : Fin t → ℤ`. -/
def dPrefix {G : Type*} {t₀ t : ℕ} (p : ℕ) (d_map : Fin t₀ → (Fin p → ℤ) → G)
    (ht_le : t ≤ t₀) (h_past : Fin t → ℤ) : Fin t → G :=
  fun s => d_map ⟨s.1, Nat.lt_of_lt_of_le s.2 ht_le⟩ (zeroExtendVec p h_past)

/-! ### Stage 1 Trace Walk I: `CC`-only regime (`¬ hasN`) -/

lemma cc_only_walk {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G)
    (S : MPSystem G X μ) {k q N : ℕ} (hN : 1 ≤ N)
    (T : Fin k → G) (l : Fin k)
    (hNoN : ∀ m : Fin k, m ≠ l → Commute (T l) (T m))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (v : Fin q → ℤ)
    (M₁ : ℕ)
    (d_map : Fin (M₁ + 1) → (Fin (M₁ + 1) → ℤ) → G)
    (hd_past : ∀ (idx : Fin (M₁ + 1)) (h₁ h₂ : Fin (M₁ + 1) → ℤ),
      (∀ i : Fin (M₁ + 1), i.1 ≤ idx.1 → h₁ i = h₂ i) → d_map idx h₁ = d_map idx h₂)
    (BoxNorm : (Fin (M₁ + 1) → ℤ) → ℝ)
    (hBox0 : ∀ h, 0 ≤ BoxNorm h)
    (hBox_eq : ∀ h : Fin (M₁ + 1) → ℤ,
      ‖∫ z, ccBoxSigned S (fun idx : Fin (M₁ + 1) => d_map idx h)
        (cubeFunc S (T l) (f l) v) z ∂μ‖ = BoxNorm h)
    {t : ℕ} {curSlot : Fin k} {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others) :
    ∀ (r : ℕ) (_hr : tr.numSteps = r) (htM : t + r = M₁)
      (_hd_tr : ∀ (u : ℕ) (hu : u ≤ tr.numSteps) (htu : t + u < M₁ + 1)
        (h : Fin (M₁ + 1) → ℤ),
        d_map ⟨t + u, htu⟩ h =
          shiftConstPart (tr.q0AtNat u hu)
            (fun i : Fin (t + u) => h ⟨i.1, by omega⟩)
            (h ⟨t + u, by omega⟩))
      (h_past : Fin t → ℤ) {I : Finset ℤ} (_hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ)),
      ∫ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I,
          ccBoxSigned S (dPrefix (M₁ + 1) d_map (by omega) h_past)
            (cubeFunc S (T l) (f l) v) (S.act (q0.eval n h_past) y) *
          evalOtherList S T f v others h_past n y‖ ^ 2 ∂μ ≤
        4 * (avgSymBox N (fun u_rem : Fin ((0 + 1) + r) → ℤ =>
          BoxNorm (assembleFullShift (L := 0) htM h_past u_rem))) ^
            ((2 : ℝ) ^ (-(r : ℤ))) := by
  induction tr with
  | @done t_cur curSlot q0 hv =>
    intro r hr htM hd_tr h_past I hI
    have hr0 : r = 0 := hr.symm
    subst hr0
    have hcomm : Commute (T l) (T curSlot) := hNoN curSlot hv.curSlot_ne
    have hz2_one : q0.z2 = 1 := by
      rw [hv.q0_z2, commutatorElement_eq_one_iff_commute.mpr hcomm, inv_one]
    have hother1 : ∀ n y, evalOtherList S T f v [] h_past n y = 1 := fun _ _ => rfl
    simp_rw [hother1, mul_one]
    let F₀ := cubeFunc S (T l) (f l) v
    let F_cur := ccBoxSigned S (dPrefix (M₁ + 1) d_map (by omega) h_past) F₀
    have hFm : Measurable F_cur :=
      measurable_ccBoxSigned S _ (measurable_cubeFunc S (T l) (hfm l) v)
    have hFb : ∀ y, ‖F_cur y‖ ≤ 1 :=
      norm_ccBoxSigned_le_one S _ (norm_cubeFunc_le_one S (T l) (hfb l) v)
    have hvdc := vdc_final_step S hN hI
      (fun n y => F_cur (S.act (q0.eval n h_past) y))
      (fun _ _ => hFm.comp (S.mp _).measurable)
      (fun _ _ _ => hFb _)
      (fun n => q0.eval n h_past)
      (fun a z =>
        ccBoxSigned S
          (fun idx : Fin (M₁ + 1) =>
            d_map idx (assembleFullShift (L := 0) htM h_past (consVec a Fin.elim0)))
          F₀ z)
      (fun a _ n _ z => by
        have h1 : q0.eval n h_past * (q0.eval n h_past)⁻¹ = 1 := mul_inv_cancel _
        have h2 : q0.eval (n + a) h_past * (q0.eval n h_past)⁻¹ = shiftConstPart q0 h_past a := by
          rw [SymPoly.shift_ratio_eval_scp, hz2_one, one_zpow, one_mul]
        simp_rw [← S.act_mul, h1, h2, S.act_one]
        dsimp [F_cur]
        rw [ccBoxSigned_snoc]
        have ht_eq : t_cur = M₁ := by omega
        subst ht_eq
        congr 1
        funext idx
        dsimp [snocVec, dPrefix]
        let h_full := assembleFullShift (L := 0) htM h_past (consVec a Fin.elim0)
        by_cases hlt : idx.1 < t_cur
        · simp only [hlt]
          refine hd_past idx _ _ fun i hi => ?_
          dsimp [zeroExtendVec, h_full, assembleFullShift]
          have hi_lt : i.1 < t_cur := Nat.lt_of_le_of_lt hi hlt
          simp only [hi_lt, ↓reduceDIte]
        · simp only [hlt]
          have hfin : idx = ⟨t_cur + 0, Nat.lt_succ_self t_cur⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
          have h0 := hd_tr 0 (Nat.zero_le _) (Nat.lt_succ_self t_cur) h_full
          rw [h0]
          dsimp [Stage1Trace.q0AtNat]
          have hp_eq : (fun i : Fin t_cur => h_full ⟨i.1, by omega⟩) = h_past := by
            funext i
            dsimp [h_full, assembleFullShift]
            simp only [i.2, ↓reduceDIte]
          have ha_eq : h_full ⟨t_cur, Nat.lt_succ_self t_cur⟩ = a := by
            dsimp [h_full, assembleFullShift]
            have hn : ¬ (t_cur < t_cur) := Nat.lt_irrefl t_cur
            simp only [hn, ↓reduceDIte]
            have h0idx : (⟨t_cur - t_cur, by omega⟩ : Fin 1) = 0 := Fin.ext (by dsimp; omega)
            rw [h0idx, consVec_zero]
          rw [hp_eq, ha_eq])
    dsimp [F₀] at hvdc
    simp_rw [hBox_eq] at hvdc
    have havg1 : ((2 * (N : ℝ) - 1)⁻¹ * ∑ a ∈ symBox N,
        BoxNorm (assembleFullShift (L := 0) htM h_past (consVec a Fin.elim0))) =
        avgSymBox N (fun u_rem : Fin ((0 + 1) + 0) → ℤ =>
          BoxNorm (assembleFullShift (L := 0) htM h_past u_rem)) := by
      rw [avgSymBox_cons]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      unfold avgSymBox
      have hpi0 : Fintype.piFinset (fun _ : Fin 0 => symBox N) = {Fin.elim0} := by
        ext u; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
      rw [hpi0, Finset.sum_singleton, pow_zero, inv_one, one_mul]
    rw [havg1] at hvdc
    have hnonneg : 0 ≤ avgSymBox N (fun u_rem : Fin ((0 + 1) + 0) → ℤ =>
        BoxNorm (assembleFullShift (L := 0) htM h_past u_rem)) :=
      avgSymBox_nonneg hN fun _ => hBox0 _
    have hexp0 : (2 : ℝ) ^ (-((0 : ℕ) : ℤ)) = 1 := by norm_num
    rw [hexp0, Real.rpow_one]
    linarith
  | @step t_cur curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    intro r hr htM hd_tr h_past I hI
    let r' := rest.numSteps
    have hr_eq : r = r' + 1 := hr.symm
    subst hr_eq
    have hcomm : Commute (T l) (T curSlot) := hNoN curSlot hv.curSlot_ne
    have hz2_one : q0.z2 = 1 := by
      rw [hv.q0_z2, commutatorElement_eq_one_iff_commute.mpr hcomm, inv_one]
    have ht_le : t_cur ≤ M₁ + 1 := by omega
    have ht1_le : t_cur + 1 ≤ M₁ + 1 := by omega
    let F₀ := cubeFunc S (T l) (f l) v
    let F_cur := ccBoxSigned S (dPrefix (M₁ + 1) d_map ht_le h_past) F₀
    have hFm : Measurable F_cur :=
      measurable_ccBoxSigned S _ (measurable_cubeFunc S (T l) (hfm l) v)
    have hFb : ∀ y, ‖F_cur y‖ ≤ 1 :=
      norm_ccBoxSigned_le_one S _ (norm_cubeFunc_le_one S (T l) (hfb l) v)
    let nextQ0 := (q0.extend).mul hG ((piv.poly.extend).inv hG)
    let nextOthers := stepOthers hG others piv
    let F_next : ℤ → X → ℂ := fun a w =>
      ccBoxSigned S (dPrefix (M₁ + 1) d_map ht1_le (snocVec h_past a)) F₀ w
    have hF_next_eq : ∀ a w,
        starRingEnd ℂ (F_cur w) * F_cur (S.act (shiftConstPart q0 h_past a) w) =
          F_next a w := by
      intro a w
      dsimp [F_cur, F_next]
      rw [ccBoxSigned_snoc]
      congr 1
      funext idx
      dsimp [snocVec, dPrefix]
      by_cases hlt : idx.1 < t_cur
      · simp only [hlt, ↓reduceDIte]
        refine hd_past ⟨idx.1, by omega⟩ _ _ fun i hi => ?_
        dsimp [zeroExtendVec, snocVec]
        have h1 : i.1 < t_cur := by dsimp at hi; omega
        have h2 : i.1 < t_cur + 1 := by omega
        simp only [h2, h1, ↓reduceDIte]
      · simp only [hlt, ↓reduceDIte]
        have hfin : (⟨idx.1, Nat.lt_of_lt_of_le idx.2 ht1_le⟩ : Fin (M₁ + 1)) =
            ⟨t_cur + 0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        have h0 := hd_tr 0 (Nat.zero_le _) (by omega)
          (zeroExtendVec (M₁ + 1) (snocVec h_past a))
        rw [h0]
        dsimp [Stage1Trace.q0AtNat]
        have hp_eq : (fun i : Fin t_cur =>
            zeroExtendVec (M₁ + 1) (snocVec h_past a) ⟨i.1, by omega⟩) = h_past := by
          funext i
          dsimp [zeroExtendVec, snocVec]
          have h1 : i.1 < t_cur := i.2
          have h2 : i.1 < t_cur + 1 := by omega
          simp only [h2, h1, ↓reduceDIte, ↓reduceIte]
        have ha_eq : zeroExtendVec (M₁ + 1) (snocVec h_past a) ⟨t_cur, by omega⟩ = a := by
          dsimp [zeroExtendVec, snocVec]
          have h1 : ¬ (t_cur < t_cur) := Nat.lt_irrefl t_cur
          have h2 : t_cur < t_cur + 1 := Nat.lt_succ_self t_cur
          simp only [h2, h1, ↓reduceDIte]
        rw [hp_eq, ha_eq]
    let W : ℤ → X → ℂ := fun a z =>
      evalDroppedOthers hG S T f v others piv (snocVec h_past a) z
    let Φ : ℤ → ℤ → X → ℂ := fun a n z =>
      F_next a (S.act (nextQ0.eval n (snocVec h_past a)) z) *
        evalOtherList S T f v nextOthers (snocVec h_past a) n z
    have hvdc := vdc_cs_step S hN hI
      (fun n y => F_cur (S.act (q0.eval n h_past) y) *
        evalOtherList S T f v others h_past n y)
      (fun n _ => (hFm.comp (S.mp _).measurable).mul
        (measurable_evalOtherList S T hfm v others h_past n))
      (fun n _ y => by
        rw [norm_mul]
        exact mul_le_one_nonneg (norm_nonneg _) (hFb _) (norm_nonneg _)
          (norm_evalOtherList_le_one S T hfb v others h_past n y))
      (fun n => piv.poly.eval n h_past)
      W Φ
      (fun a _ z => norm_evalDroppedOthers_le_one hG S T hfb v others piv (snocVec h_past a) z)
      (fun a _ n _ =>
        ((measurable_ccBoxSigned S _ (measurable_cubeFunc S (T l) (hfm l) v)).comp
          (S.mp _).measurable).mul
          (measurable_evalOtherList S T hfm v nextOthers (snocVec h_past a) n))
      (fun a _ n _ z => by
        dsimp [Φ, F_next]
        rw [norm_mul]
        exact mul_le_one_nonneg (norm_nonneg _)
          (norm_ccBoxSigned_le_one S _ (norm_cubeFunc_le_one S (T l) (hfb l) v) _)
          (norm_nonneg _)
          (norm_evalOtherList_le_one S T hfb v nextOthers (snocVec h_past a) n z))
      (fun a _ n _ z => by
        rw [map_mul]
        have hinit : (fun idx => snocVec h_past a idx.castSucc) = h_past :=
          funext fun idx => snocVec_castSucc h_past a idx
        have hq_un : q0.eval n h_past * (piv.poly.eval n h_past)⁻¹ =
            nextQ0.eval n (snocVec h_past a) := by
          dsimp [nextQ0]
          rw [SymPoly.mul_eval hG, SymPoly.inv_eval hG, SymPoly.extend_eval,
            SymPoly.extend_eval, hinit]
        have hq_sh : q0.eval (n + a) h_past * (piv.poly.eval n h_past)⁻¹ =
            shiftConstPart q0 h_past a * nextQ0.eval n (snocVec h_past a) := by
          calc q0.eval (n + a) h_past * (piv.poly.eval n h_past)⁻¹
              = (q0.eval (n + a) h_past * (q0.eval n h_past)⁻¹) *
                  (q0.eval n h_past * (piv.poly.eval n h_past)⁻¹) := by group
            _ = shiftConstPart q0 h_past a * nextQ0.eval n (snocVec h_past a) := by
                  rw [SymPoly.shift_ratio_eval_scp, hz2_one, one_zpow, one_mul, hq_un]
        have htar :
            starRingEnd ℂ (F_cur (S.act (q0.eval n h_past) (S.act ((piv.poly.eval n h_past)⁻¹) z))) *
              F_cur (S.act (q0.eval (n + a) h_past) (S.act ((piv.poly.eval n h_past)⁻¹) z)) =
            F_next a (S.act (nextQ0.eval n (snocVec h_past a)) z) := by
          rw [← S.act_mul, ← S.act_mul, hq_un, hq_sh, S.act_mul, hF_next_eq]
        calc (starRingEnd ℂ (F_cur (S.act (q0.eval n h_past) (S.act (piv.poly.eval n h_past)⁻¹ z))) *
                starRingEnd ℂ (evalOtherList S T f v others h_past n (S.act (piv.poly.eval n h_past)⁻¹ z))) *
              (F_cur (S.act (q0.eval (n + a) h_past) (S.act (piv.poly.eval n h_past)⁻¹ z)) *
                evalOtherList S T f v others h_past (n + a) (S.act (piv.poly.eval n h_past)⁻¹ z))
            = (starRingEnd ℂ (F_cur (S.act (q0.eval n h_past) (S.act (piv.poly.eval n h_past)⁻¹ z))) *
                F_cur (S.act (q0.eval (n + a) h_past) (S.act (piv.poly.eval n h_past)⁻¹ z))) *
              (starRingEnd ℂ (evalOtherList S T f v others h_past n (S.act (piv.poly.eval n h_past)⁻¹ z)) *
                evalOtherList S T f v others h_past (n + a) (S.act (piv.poly.eval n h_past)⁻¹ z)) := by
              ring
          _ = F_next a (S.act (nextQ0.eval n (snocVec h_past a)) z) *
                (W a z * evalOtherList S T f v nextOthers (snocVec h_past a) n z) := by
              rw [htar, otherList_vdc_split hG]
          _ = W a z * Φ a n z := by dsimp [Φ]; ring)
    refine le_trans hvdc ?_
    refine two_mul_sqrt_four_avg hN r'
      (fun a => ∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ)
      (fun u_rem : Fin (((0 + 1) + r') + 1) → ℤ =>
        BoxNorm (assembleFullShift (L := 0) htM h_past u_rem))
      (fun _ => hBox0 _) fun a _ => ?_
    have htM' : (t_cur + 1) + r' = M₁ := by omega
    have hd_tr' : ∀ (u : ℕ) (hu : u ≤ rest.numSteps) (htu : (t_cur + 1) + u < M₁ + 1)
        (h : Fin (M₁ + 1) → ℤ),
        d_map ⟨(t_cur + 1) + u, htu⟩ h =
          shiftConstPart (rest.q0AtNat u hu)
            (fun i : Fin ((t_cur + 1) + u) => h ⟨i.1, by omega⟩)
            (h ⟨(t_cur + 1) + u, by omega⟩) := by
      intro u hu htu h
      have h1 := hd_tr (u + 1) (Nat.succ_le_succ hu) (by omega) h
      have hadd_u : (t_cur + 1) + u = t_cur + (u + 1) := by omega
      have hfin : (⟨(t_cur + 1) + u, htu⟩ : Fin (M₁ + 1)) = ⟨t_cur + (u + 1), by omega⟩ :=
        Fin.ext hadd_u
      rw [hfin, h1]
      dsimp [Stage1Trace.q0AtNat]
      have hcast_scp : ∀ {a b : ℕ} (hab : a = b) (qp : SymPoly T a)
          (ha : Fin a → ℤ) (hb : Fin b → ℤ) (x y : ℤ),
          x = y → (∀ i : Fin a, ha i = hb ⟨i.1, by omega⟩) →
          shiftConstPart (hab ▸ qp) hb y = shiftConstPart qp ha x := by
        intro a b hab qp ha hb x y hxy hfg
        subst hab; subst hxy
        have : ha = hb := funext hfg
        rw [this]
      exact hcast_scp hadd_u
        (rest.q0AtNat u hu) _ _ _ _
        rfl
        (fun _ => rfl)
    have hih := ih r' rfl htM' hd_tr' (snocVec h_past a)
      (le_trans (shiftInter_subset a) hI)
    have hfn_eq : (fun u' : Fin ((0 + 1) + r') → ℤ =>
        BoxNorm (assembleFullShift (L := 0) htM' (snocVec h_past a) u')) =
      (fun u' : Fin ((0 + 1) + r') → ℤ =>
        BoxNorm (assembleFullShift (L := 0) htM h_past (consVec a u'))) := by
      funext u'
      rw [assembleFullShift_step (L := 0) htM h_past a u']
    rwa [hfn_eq] at hih

/-! ### Section 4b: Two-phase `CC + NN` trace walk and Stage 2 hook (`hasN`) -/

namespace Stage1Trace

/-- Number of initial `CC`-phase steps in `tr`. -/
noncomputable def cPhaseSteps {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)} :
    Stage1Trace hG l T t curSlot q0 others → ℕ
  | .done curSlot _ _ => open Classical in if Commute (T l) (T curSlot) then 1 else 0
  | .step curSlot _ _ _ _ _ _ _ _ rest =>
      open Classical in if Commute (T l) (T curSlot) then rest.cPhaseSteps + 1 else 0

lemma cPhaseSteps_eq_zero_of_not_comm {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others)
    (hnc : ¬ Commute (T l) (T curSlot)) :
    tr.cPhaseSteps = 0 := by
  classical
  cases tr <;> simp [cPhaseSteps, hnc]

lemma cPhaseSteps_le_numSteps {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others)
    (hFinal : ¬ Commute (T l) (T (tr.slotAtNat tr.numSteps))) :
    tr.cPhaseSteps ≤ tr.numSteps := by
  classical
  induction tr with
  | done curSlot q0 hv =>
    change ¬ Commute (T l) (T curSlot) at hFinal
    simp [cPhaseSteps, hFinal]
  | step curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    change ¬ Commute (T l) (T (rest.slotAtNat rest.numSteps)) at hFinal
    have hih := ih hFinal
    dsimp [cPhaseSteps, numSteps]
    split_ifs <;> omega

lemma cPhaseSteps_pos_of_comm {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others)
    (hFinal : ¬ Commute (T l) (T (tr.slotAtNat tr.numSteps)))
    (hc : Commute (T l) (T curSlot)) :
    1 ≤ tr.cPhaseSteps := by
  classical
  cases tr with
  | done curSlot q0 hv =>
    exact absurd hc hFinal
  | step curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest =>
    dsimp [cPhaseSteps]
    simp only [hc, ↓reduceIte]
    omega

lemma comm_iff_lt_cPhaseSteps {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k t : ℕ} {l : Fin k} {T : Fin k → G} {curSlot : Fin k}
    {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others)
    (hFinal : ¬ Commute (T l) (T (tr.slotAtNat tr.numSteps))) (s : ℕ) :
    (s < tr.cPhaseSteps → Commute (T l) (T (tr.slotAtNat s))) ∧
      (tr.cPhaseSteps ≤ s → ¬ Commute (T l) (T (tr.slotAtNat s))) := by
  classical
  induction tr generalizing s with
  | done curSlot q0 hv =>
    change ¬ Commute (T l) (T curSlot) at hFinal
    have hc0 : (Stage1Trace.done (hG := hG) curSlot q0 hv).cPhaseSteps = 0 := by
      simp [cPhaseSteps, hFinal]
    rw [hc0]
    exact ⟨fun h => absurd h (Nat.not_lt_zero s), fun _ => hFinal⟩
  | step curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    let trStep : Stage1Trace hG l T _ curSlot q0 others :=
      Stage1Trace.step curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest
    change (s < trStep.cPhaseSteps → Commute (T l) (T (trStep.slotAtNat s))) ∧
      (trStep.cPhaseSteps ≤ s → ¬ Commute (T l) (T (trStep.slotAtNat s)))
    change ¬ Commute (T l) (T (rest.slotAtNat rest.numSteps)) at hFinal
    by_cases hc : Commute (T l) (T curSlot)
    · have hcs : trStep.cPhaseSteps = rest.cPhaseSteps + 1 := by
        dsimp [trStep, cPhaseSteps]; simp [hc]
      rw [hcs]
      cases s with
      | zero =>
        exact ⟨fun _ => hc, fun h => absurd h (Nat.not_succ_le_zero _)⟩
      | succ s =>
        rcases ih hFinal s with ⟨h1, h2⟩
        exact ⟨fun h => h1 (Nat.lt_of_succ_lt_succ h), fun h => h2 (Nat.le_of_succ_le_succ h)⟩
    · have hcs : trStep.cPhaseSteps = 0 := by
        dsimp [trStep, cPhaseSteps]; simp [hc]
      rw [hcs]
      refine ⟨fun h => absurd h (Nat.not_lt_zero s), fun _ => ?_⟩
      have h0 : ¬ Commute (T l) (T (trStep.slotAtNat 0)) := hc
      exact trStep.slotAtNat_not_comm_mono (Nat.zero_le s) h0

end Stage1Trace

@[simp] lemma centralFormMultHom_ofAdd {G : Type*} [Group G] {n : ℕ}
    (g : Fin n → G) (hg : ∀ r, g r ∈ Subgroup.center G) (d u : Fin n → ℤ) :
    centralFormMultHom g hg d (Multiplicative.ofAdd u) = evalCentralForm g d u := rfl

lemma evalCentralForm_zero_coeff {G : Type*} [Group G] {n : ℕ}
    (g : Fin n → G) (u : Fin n → ℤ) :
    evalCentralForm g 0 u = 1 :=
  allProd_one _ (fun _ => by simp)

lemma evalCentralForm_add_coeff {G : Type*} [Group G] {n : ℕ}
    (g : Fin n → G) (hg : ∀ r, g r ∈ Subgroup.center G) (d₁ d₂ u : Fin n → ℤ) :
    evalCentralForm g (fun r => d₁ r + d₂ r) u =
      evalCentralForm g d₁ u * evalCentralForm g d₂ u := by
  unfold evalCentralForm
  rw [← allProd_mul_center _ _
    (fun r => Subgroup.zpow_mem _ (hg r) _)
    (fun r => Subgroup.zpow_mem _ (hg r) _)]
  apply allProd_congr
  intro r
  rw [add_mul, zpow_add]

lemma evalCentralForm_neg_coeff {G : Type*} [Group G] {n : ℕ}
    (g : Fin n → G) (hg : ∀ r, g r ∈ Subgroup.center G) (d u : Fin n → ℤ) :
    evalCentralForm g (fun r => - d r) u = (evalCentralForm g d u)⁻¹ := by
  have h := evalCentralForm_sub_coeff g hg 0 d u
  simpa [evalCentralForm_zero_coeff] using h

def singleCoeff {n : ℕ} (idx : Fin n) (c : ℤ) (r : Fin n) : ℤ :=
  if r = idx then c else 0

lemma evalCentralForm_singleCoeff {G : Type*} [Group G] {n : ℕ}
    (g : Fin n → G) (r₀ : Fin n) (c : ℤ) (u : Fin n → ℤ) :
    evalCentralForm g (singleCoeff r₀ c) u = (g r₀) ^ (c * u r₀) := by
  unfold evalCentralForm
  rw [allProd_single r₀ _ (fun i hi => by simp [singleCoeff, hi])]
  simp [singleCoeff]

/-- Partial `NN`-phase central frequency coefficient vector on `Fin (M₁ + 1)` (nested-`if` form). -/
def nnPartCoeff (t₀ M₁ k_N : ℕ) (σ : Fin k_N → Bool) (r : Fin (M₁ + 1)) : ℤ :=
  if ht : t₀ ≤ r.1 then
    if hr : r.1 < t₀ + k_N then
      if σ ⟨r.1 - t₀, by omega⟩ then -1 else 0
    else 0
  else 0

lemma nnPartCoeff_zero (t₀ M₁ : ℕ) (σ : Fin 0 → Bool) :
    nnPartCoeff t₀ M₁ 0 σ = 0 := by
  funext r
  change nnPartCoeff t₀ M₁ 0 σ r = 0
  dsimp [nnPartCoeff]
  by_cases ht : t₀ ≤ r.1
  · have hn : ¬ (r.1 < t₀) := by omega
    simp only [ht, hn, ↓reduceDIte]
  · simp only [ht, ↓reduceDIte]

lemma nnPartCoeff_zero_vec (t₀ M₁ k_N : ℕ) :
    nnPartCoeff t₀ M₁ k_N (fun _ => false) = 0 := by
  funext r
  change nnPartCoeff t₀ M₁ k_N (fun _ => false) r = 0
  dsimp [nnPartCoeff]
  split_ifs <;> rfl

lemma nnPartCoeff_snoc_false (t₀ M₁ k_N : ℕ) (σ : Fin k_N → Bool) :
    nnPartCoeff t₀ M₁ (k_N + 1) (snocVec σ false) = nnPartCoeff t₀ M₁ k_N σ := by
  funext r
  dsimp [nnPartCoeff, snocVec]
  by_cases ht : t₀ ≤ r.1
  · simp only [ht, ↓reduceDIte]
    by_cases hk : r.1 < t₀ + k_N
    · have hk1 : r.1 < t₀ + (k_N + 1) := by omega
      have hlt : r.1 - t₀ < k_N := by omega
      simp only [hk1, hk, hlt, ↓reduceDIte]
    · by_cases hk1 : r.1 < t₀ + (k_N + 1)
      · have hlt : ¬ (r.1 - t₀ < k_N) := by omega
        simp only [hk1, hk, hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · simp only [hk1, hk, ↓reduceDIte]
  · simp only [ht, ↓reduceDIte]

lemma nnPartCoeff_snoc_true (t₀ M₁ k_N : ℕ) (htk : t₀ + k_N ≤ M₁)
    (σ : Fin k_N → Bool) (r : Fin (M₁ + 1)) :
    nnPartCoeff t₀ M₁ (k_N + 1) (snocVec σ true) r =
      nnPartCoeff t₀ M₁ k_N σ r +
        singleCoeff (⟨t₀ + k_N, by omega⟩ : Fin (M₁ + 1)) (-1 : ℤ) r := by
  dsimp [nnPartCoeff, snocVec, singleCoeff]
  by_cases ht : t₀ ≤ r.1
  · simp only [ht, ↓reduceDIte]
    by_cases hk : r.1 < t₀ + k_N
    · have hk1 : r.1 < t₀ + (k_N + 1) := by omega
      have hlt : r.1 - t₀ < k_N := by omega
      have hne : r ≠ ⟨t₀ + k_N, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp at this; omega
      simp only [hk1, hk, hlt, ↓reduceDIte, hne, ↓reduceIte, add_zero]
    · by_cases hk1 : r.1 < t₀ + (k_N + 1)
      · have hlt : ¬ (r.1 - t₀ < k_N) := by omega
        have heq : r = ⟨t₀ + k_N, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hk1, hk, hlt, ↓reduceDIte, ↓reduceIte]
        simp only [heq, ↓reduceIte, zero_add]
      · have hne : r ≠ ⟨t₀ + k_N, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega
        simp only [hk1, hk, ↓reduceDIte, hne, ↓reduceIte, add_zero]
  · have hne : r ≠ ⟨t₀ + k_N, by omega⟩ := fun heq => by
      have := congrArg Fin.val heq; dsimp at this; omega
    simp only [ht, ↓reduceDIte, hne, ↓reduceIte, add_zero]

lemma evalCentralForm_nnPartCoeff_congr {G : Type*} [Group G]
    (t₀ M₁ k_N : ℕ) (g_vec : Fin (M₁ + 1) → G) (σ : Fin k_N → Bool)
    (w₁ w₂ : Fin (M₁ + 1) → ℤ)
    (hw : ∀ r : Fin (M₁ + 1), r.1 < t₀ + k_N → w₁ r = w₂ r) :
    evalCentralForm g_vec (nnPartCoeff t₀ M₁ k_N σ) w₁ =
      evalCentralForm g_vec (nnPartCoeff t₀ M₁ k_N σ) w₂ := by
  unfold evalCentralForm
  apply allProd_congr
  intro r
  by_cases hr : r.1 < t₀ + k_N
  · rw [hw r hr]
  · have hc0 : nnPartCoeff t₀ M₁ k_N σ r = 0 := by
      dsimp [nnPartCoeff]
      by_cases ht : t₀ ≤ r.1
      · simp only [ht, hr, ↓reduceDIte]
      · simp only [ht, ↓reduceDIte]
    rw [hc0, zero_mul, zero_mul]

/-- Closed-form Stage-2 central frequency coefficient vectors on `Fin (M₁ + 1)`
for `L = 2 * (2 ^ (M₁ - t₀) - 1) + 1`. -/
def stage2CoeffAux (t₀ M₁ : ℕ)
    (j : Fin (2 * (2 ^ (M₁ - t₀) - 1) + 1)) : Fin (M₁ + 1) → ℤ :=
  let bFinal : Fin (M₁ + 1) → ℤ := singleCoeff ⟨M₁, Nat.lt_succ_self M₁⟩ (-1 : ℤ)
  if hj : j.1 = 0 then
    bFinal
  else
    let p := (auxPairEquiv (M₁ - t₀) ⟨j.1 - 1, by omega⟩).1
    if p.2 then
      fun r => - nnPartCoeff t₀ M₁ (M₁ - t₀) p.1 r
    else
      fun r => bFinal r - nnPartCoeff t₀ M₁ (M₁ - t₀) p.1 r

/-- Stage-2 central direction maps `z_j(h) = b_j(proj(h))^{u_j}` on `Fin (M₁ + 1 + L) → ℤ`. -/
def stage2DirMap {G : Type*} [Group G] (t₀ M₁ : ℕ)
    (g_vec : Fin (M₁ + 1) → G) (hg_center : ∀ i, g_vec i ∈ Subgroup.center G)
    (j : Fin (2 * (2 ^ (M₁ - t₀) - 1) + 1))
    (h : Fin (M₁ + 1 + (2 * (2 ^ (M₁ - t₀) - 1) + 1)) → ℤ) : G :=
  (centralFormMultHom g_vec hg_center (stage2CoeffAux t₀ M₁ j)
    (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) => h ⟨i.1, by omega⟩))) ^
      (h ⟨M₁ + 1 + j.1, by omega⟩)

/-- `NN`-phase + Stage-2 analytic walk (atomic `mAux` and `r`). -/
lemma nn_phase_walk {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G)
    (S : MPSystem G X μ) {k q N : ℕ} (hN : 1 ≤ N)
    (T : Fin k → G) (l : Fin k)
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (v : Fin q → ℤ)
    (t₀ M₁ mAux : ℕ) (hmAux : mAux = 2 * (2 ^ (M₁ - t₀) - 1))
    (g_vec : Fin (M₁ + 1) → G) (hg_center : ∀ i, g_vec i ∈ Subgroup.center G)
    (z_map : Fin (mAux + 1) → (Fin (M₁ + 1 + (mAux + 1)) → ℤ) → G)
    (hz_map : ∀ (h : Fin (M₁ + 1 + (mAux + 1)) → ℤ) (j : Fin (mAux + 1)),
      z_map j h =
        (evalCentralForm g_vec (stage2CoeffAux t₀ M₁ ⟨j.1, by omega⟩)
          (fun i : Fin (M₁ + 1) => h ⟨i.1, by omega⟩)) ^ (h ⟨M₁ + 1 + j.1, by omega⟩))
    (F₁ : X → ℂ) (hF₁m : Measurable F₁) (hF₁b : ∀ y, ‖F₁ y‖ ≤ 1)
    {t : ℕ} {curSlot : Fin k} {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others) :
    ∀ (r : ℕ) (_hr : tr.numSteps = r)
      (k_N : ℕ) (_ht_eq : t = t₀ + k_N) (htM : t + r = M₁)
      (_hg_tr : ∀ (u : ℕ) (_hu : u ≤ r), g_vec ⟨t + u, by omega⟩ = ⁅T l, T (tr.slotAtNat u)⁆)
      (h_past : Fin t → ℤ)
      (c_cur : (Fin k_N → Bool) → G) (_hc_zero : c_cur (fun _ => false) = 1)
      {I : Finset ℤ} (_hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ)),
      ∫ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I,
          (∏ σ : Fin k_N → Bool,
            conjPow (k_N + bitWeight σ)
              (F₁ (S.act ((evalCentralForm g_vec (nnPartCoeff t₀ M₁ k_N σ)
                (zeroExtendVec (M₁ + 1) h_past)) ^ n * c_cur σ * q0.eval n h_past) y))) *
          evalOtherList S T f v others h_past n y‖ ^ 2 ∂μ ≤
        4 * (avgSymBox N (fun u_rem : Fin (((mAux + 1) + 1) + r) → ℤ =>
          ‖∫ w, ccBoxSigned S
            (fun j => z_map j (assembleFullShift htM h_past u_rem))
            (fun y => conjPow (M₁ - t₀) (F₁ y)) w ∂μ‖)) ^
          ((2 : ℝ) ^ (-(((mAux + 1) + r : ℕ) : ℤ))) := by
  induction tr with
  | @done t_cur curSlot q0 hv =>
    intro r hr k_N ht_eq htM hg_tr h_past c_cur hc_zero I hI
    have hr0 : r = 0 := hr.symm
    subst hr0
    have ht_M₁ : t_cur = M₁ := by omega
    have hk_eq : k_N = M₁ - t₀ := by omega
    subst hk_eq
    subst hmAux
    let M₂ := M₁ - t₀
    let a_cur : (Fin M₂ → Bool) → G := fun σ =>
      evalCentralForm g_vec (nnPartCoeff t₀ M₁ M₂ σ) (zeroExtendVec (M₁ + 1) h_past)
    have ha_center : ∀ σ, a_cur σ ∈ Subgroup.center G :=
      fun σ => evalCentralForm_mem_center g_vec hg_center _ _
    let σ₀ : Fin M₂ → Bool := fun _ => false
    have ha_zero : a_cur σ₀ = 1 := by
      dsimp [a_cur, σ₀]
      rw [nnPartCoeff_zero_vec, evalCentralForm_zero_coeff]
    have hbw_zero : bitWeight σ₀ = 0 := by simp [bitWeight, σ₀]
    have hother1 : ∀ n y, evalOtherList S T f v [] h_past n y = 1 := fun _ _ => rfl
    simp_rw [hother1, mul_one]
    have hg_last : g_vec ⟨M₁, Nat.lt_succ_self M₁⟩ = ⁅T l, T curSlot⁆ := by
      have h0 := hg_tr 0 (Nat.zero_le _)
      have hidx : (⟨t_cur + 0, by omega⟩ : Fin (M₁ + 1)) = ⟨M₁, Nat.lt_succ_self M₁⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h0
      exact h0
    have hqz2 : q0.z2 = (g_vec ⟨M₁, Nat.lt_succ_self M₁⟩)⁻¹ := by
      rw [hv.q0_z2, hg_last]
    let b_final : ℤ → G := fun a' => (g_vec ⟨M₁, Nat.lt_succ_self M₁⟩) ^ (-a')
    have hbf_center : ∀ a', b_final a' ∈ Subgroup.center G :=
      fun a' => Subgroup.zpow_mem _ (hg_center _) _
    let c₀ : ℤ → G := fun a' => shiftConstPart q0 h_past a'
    let F_tar : X → ℂ := fun y => conjPow M₂ (F₁ y)
    let W : ℤ → X → ℂ := fun _ z => conjPow (M₂ + 1) (F₁ z)
    let B : ℤ → Fin (2 * (2 ^ M₂ - 1)) → G := fun a' i =>
      let p := (auxPairEquiv M₂ i).1
      if p.2 then a_cur p.1 * b_final a' else a_cur p.1
    have hB_center : ∀ a' i, B a' i ∈ Subgroup.center G := by
      intro a' i
      dsimp [B]
      split_ifs
      · exact Subgroup.mul_mem _ (ha_center _) (hbf_center a')
      · exact ha_center _
    let Ψ_aux : ℤ → Fin (2 * (2 ^ M₂ - 1)) → X → ℂ := fun a' i y =>
      let p := (auxPairEquiv M₂ i).1
      if p.2 then
        conjPow (M₂ + bitWeight p.1)
          (F₁ (S.act ((a_cur p.1) ^ a' * c_cur p.1 * c₀ a') y))
      else
        conjPow (M₂ + bitWeight p.1 + 1)
          (F₁ (S.act (c_cur p.1) y))
    let Φ : ℤ → ℤ → X → ℂ := fun a' n z =>
      F_tar (S.act ((b_final a') ^ n * c₀ a') z) *
        (∏ i : Fin (2 * (2 ^ M₂ - 1)), Ψ_aux a' i (S.act ((B a' i) ^ n) z))
    have hvdc := vdc_cs_step S hN hI
      (fun n y => ∏ σ : Fin M₂ → Bool,
        conjPow (M₂ + bitWeight σ)
          (F₁ (S.act ((a_cur σ) ^ n * c_cur σ * q0.eval n h_past) y)))
      (fun _ _ => Finset.measurable_prod _ fun _ _ =>
        measurable_conjPow _ (hF₁m.comp (S.mp _).measurable))
      (fun _ _ _ => by
        rw [norm_prod]
        refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun _ _ => ?_
        rw [norm_conjPow]; exact hF₁b _)
      (fun n => q0.eval n h_past)
      W Φ
      (fun _ _ z => by dsimp [W]; rw [norm_conjPow]; exact hF₁b z)
      (fun a' _ _ _ =>
        ((measurable_conjPow M₂ hF₁m).comp (S.mp _).measurable).mul
          (Finset.measurable_prod _ fun i _ => by
            dsimp [Ψ_aux]
            split_ifs <;> exact (measurable_conjPow _ (hF₁m.comp (S.mp _).measurable)).comp (S.mp _).measurable))
      (fun a' _ _ _ z => by
        dsimp [Φ, F_tar]
        rw [norm_mul, norm_conjPow]
        refine mul_le_one_nonneg (norm_nonneg _) (hF₁b _) (norm_nonneg _) ?_
        rw [norm_prod]
        refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun i _ => ?_
        dsimp [Ψ_aux]
        split_ifs <;> rw [norm_conjPow] <;> exact hF₁b _)
      (fun a' _ n _ z => by
        rw [map_prod]
        have hun : ∀ σ : Fin M₂ → Bool,
            starRingEnd ℂ (conjPow (M₂ + bitWeight σ)
              (F₁ (S.act ((a_cur σ) ^ n * c_cur σ * q0.eval n h_past)
                (S.act ((q0.eval n h_past)⁻¹) z)))) =
            conjPow (M₂ + bitWeight σ + 1)
              (F₁ (S.act (c_cur σ) (S.act ((a_cur σ) ^ n) z))) := by
          intro σ
          rw [star_conjPow, ← S.act_mul, mul_inv_cancel_right]
          have hcomm_ac : (a_cur σ) ^ n * c_cur σ = c_cur σ * (a_cur σ) ^ n :=
            (center_commute (Subgroup.zpow_mem _ (ha_center σ) n) (c_cur σ)).eq
          rw [hcomm_ac, S.act_mul]
        have hsh : ∀ σ : Fin M₂ → Bool,
            conjPow (M₂ + bitWeight σ)
              (F₁ (S.act ((a_cur σ) ^ (n + a') * c_cur σ * q0.eval (n + a') h_past)
                (S.act ((q0.eval n h_past)⁻¹) z))) =
            conjPow (M₂ + bitWeight σ)
              (F₁ (S.act ((a_cur σ) ^ a' * c_cur σ * c₀ a')
                (S.act ((a_cur σ * b_final a') ^ n) z))) := by
          intro σ
          rw [← S.act_mul]
          have hq_rat : q0.eval (n + a') h_past * (q0.eval n h_past)⁻¹ =
              (b_final a') ^ n * c₀ a' := by
            rw [SymPoly.shift_ratio_eval_scp, hqz2, inv_zpow, ← zpow_neg,
              show -(n * a') = (-a') * n by ring, zpow_mul]
          have hgrp : ((a_cur σ) ^ (n + a') * c_cur σ * q0.eval (n + a') h_past) *
              (q0.eval n h_past)⁻¹ =
              ((a_cur σ) ^ a' * c_cur σ * c₀ a') * (a_cur σ * b_final a') ^ n := by
            rw [mul_assoc ((a_cur σ) ^ (n + a') * c_cur σ), hq_rat, zpow_add]
            have hc2 : Commute ((b_final a') ^ n) (c₀ a') :=
              center_commute (Subgroup.zpow_mem _ (hbf_center a') n) _
            have hc3 : Commute (a_cur σ) (b_final a') :=
              center_commute (ha_center σ) _
            calc (a_cur σ) ^ n * (a_cur σ) ^ a' * c_cur σ * ((b_final a') ^ n * c₀ a')
                = ((a_cur σ) ^ n * ((a_cur σ) ^ a' * c_cur σ)) * ((b_final a') ^ n * c₀ a') := by
                    group
              _ = (((a_cur σ) ^ a' * c_cur σ) * (a_cur σ) ^ n) * (c₀ a' * (b_final a') ^ n) := by
                    rw [(center_commute (Subgroup.zpow_mem _ (ha_center σ) n)
                      ((a_cur σ) ^ a' * c_cur σ)).eq, hc2.eq]
              _ = ((a_cur σ) ^ a' * c_cur σ) * ((a_cur σ) ^ n * c₀ a') * (b_final a') ^ n := by
                    group
              _ = ((a_cur σ) ^ a' * c_cur σ) * (c₀ a' * (a_cur σ) ^ n) * (b_final a') ^ n := by
                    rw [(center_commute (Subgroup.zpow_mem _ (ha_center σ) n) (c₀ a')).eq]
              _ = ((a_cur σ) ^ a' * c_cur σ * c₀ a') * ((a_cur σ) ^ n * (b_final a') ^ n) := by
                    group
              _ = ((a_cur σ) ^ a' * c_cur σ * c₀ a') * (a_cur σ * b_final a') ^ n := by
                    rw [← hc3.mul_zpow n]
          rw [hgrp, S.act_mul]
        simp_rw [hun, hsh]
        have herase1 := (Finset.mul_prod_erase (Finset.univ : Finset (Fin M₂ → Bool))
          (fun σ => conjPow (M₂ + bitWeight σ + 1)
            (F₁ (S.act (c_cur σ) (S.act ((a_cur σ) ^ n) z))))
          (Finset.mem_univ σ₀)).symm
        have herase2 := (Finset.mul_prod_erase (Finset.univ : Finset (Fin M₂ → Bool))
          (fun σ => conjPow (M₂ + bitWeight σ)
            (F₁ (S.act ((a_cur σ) ^ a' * c_cur σ * c₀ a')
              (S.act ((a_cur σ * b_final a') ^ n) z))))
          (Finset.mem_univ σ₀)).symm
        rw [herase1, herase2]
        have h0_un : conjPow (M₂ + bitWeight σ₀ + 1)
            (F₁ (S.act (c_cur σ₀) (S.act ((a_cur σ₀) ^ n) z))) = W a' z := by
          rw [hbw_zero, add_zero, hc_zero, ha_zero, one_zpow, S.act_one, S.act_one]
        have h0_sh : conjPow (M₂ + bitWeight σ₀)
            (F₁ (S.act ((a_cur σ₀) ^ a' * c_cur σ₀ * c₀ a')
              (S.act ((a_cur σ₀ * b_final a') ^ n) z))) =
            F_tar (S.act ((b_final a') ^ n * c₀ a') z) := by
          rw [hbw_zero, add_zero, hc_zero, ha_zero, one_zpow, one_mul, one_mul, one_mul,
            ← S.act_mul]
          have hc_bf : c₀ a' * (b_final a') ^ n = (b_final a') ^ n * c₀ a' :=
            (center_commute (Subgroup.zpow_mem _ (hbf_center a') n) (c₀ a')).symm.eq
          rw [hc_bf]
        rw [h0_un, h0_sh]
        have haux_prod :
            (∏ i : Fin (2 * (2 ^ M₂ - 1)), Ψ_aux a' i (S.act ((B a' i) ^ n) z)) =
            (∏ σ ∈ (Finset.univ : Finset (Fin M₂ → Bool)).erase σ₀,
              conjPow (M₂ + bitWeight σ + 1)
                (F₁ (S.act (c_cur σ) (S.act ((a_cur σ) ^ n) z)))) *
            (∏ σ ∈ (Finset.univ : Finset (Fin M₂ → Bool)).erase σ₀,
              conjPow (M₂ + bitWeight σ)
                (F₁ (S.act ((a_cur σ) ^ a' * c_cur σ * c₀ a')
                  (S.act ((a_cur σ * b_final a') ^ n) z)))) := by
          let f_pair : (Fin M₂ → Bool) → Bool → ℂ := fun σ δ =>
            if δ then
              conjPow (M₂ + bitWeight σ)
                (F₁ (S.act ((a_cur σ) ^ a' * c_cur σ * c₀ a')
                  (S.act ((a_cur σ * b_final a') ^ n) z)))
            else
              conjPow (M₂ + bitWeight σ + 1)
                (F₁ (S.act (c_cur σ) (S.act ((a_cur σ) ^ n) z)))
          have hEq : (∏ i : Fin (2 * (2 ^ M₂ - 1)), Ψ_aux a' i (S.act ((B a' i) ^ n) z)) =
              ∏ i : Fin (2 * (2 ^ M₂ - 1)),
                f_pair ((auxPairEquiv M₂ i).1.1) ((auxPairEquiv M₂ i).1.2) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp [Ψ_aux, B, f_pair]
            cases ((auxPairEquiv M₂ i).1.2) <;> rfl
          rw [hEq, prod_auxPair_split M₂ f_pair]
          rfl
        dsimp [Φ]
        rw [haux_prod]
        ring)
    refine le_trans hvdc ?_
    refine two_mul_sqrt_four_avg hN (2 * (2 ^ M₂ - 1))
      (fun a' => ∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a', Φ a' n z‖ ^ 2 ∂μ)
      (fun u_rem : Fin (((2 * (2 ^ M₂ - 1) + 1) + 1) + 0) → ℤ =>
        ‖∫ w, ccBoxSigned S
          (fun j => z_map j (assembleFullShift htM h_past u_rem))
          F_tar w ∂μ‖)
      (fun _ => norm_nonneg _) fun a' _ => ?_
    have hs2 := stage2_central_pet S hN (2 * (2 ^ M₂ - 1)) (le_trans (shiftInter_subset a') hI)
      (B a') (hB_center a') (Ψ_aux a')
      (fun i => by
        dsimp [Ψ_aux]
        split_ifs <;> exact measurable_conjPow _ (hF₁m.comp (S.mp _).measurable))
      (fun i y => by
        dsimp [Ψ_aux]; split_ifs <;> rw [norm_conjPow] <;> exact hF₁b _)
      (b_final a') (hbf_center a') (c₀ a') F_tar
      (measurable_conjPow M₂ hF₁m) (fun y => by dsimp [F_tar]; rw [norm_conjPow]; exact hF₁b y)
    have hshifts : ∀ u_s2 : Fin (2 * (2 ^ M₂ - 1) + 1) → ℤ,
        stage2Shifts (B a') (b_final a') u_s2 =
        fun j : Fin (2 * (2 ^ M₂ - 1) + 1) =>
          z_map j (assembleFullShift htM h_past (consVec a' u_s2)) := by
      intro u_s2
      funext j
      rw [stage2Shifts_eq_closed_form (B a') (b_final a') (hB_center a') (hbf_center a') u_s2 j,
        hz_map (assembleFullShift htM h_past (consVec a' u_s2)) j,
        assembleFullShift_done_u htM h_past a' u_s2 j]
      congr 1
      let w_proj : Fin (M₁ + 1) → ℤ := fun i =>
        assembleFullShift htM h_past (consVec a' u_s2) ⟨i.1, by omega⟩
      have hw_last : w_proj ⟨M₁, Nat.lt_succ_self M₁⟩ = a' := by
        change assembleFullShift htM h_past (consVec a' u_s2) ⟨M₁, _⟩ = a'
        rw [assembleFullShift_done_proj htM h_past a' u_s2 ⟨M₁, Nat.lt_succ_self M₁⟩]
        have hnot : ¬ (M₁ < t_cur) := by omega
        simp only [hnot, ↓reduceDIte]
      have ha_eq : ∀ σ : Fin M₂ → Bool,
          a_cur σ = evalCentralForm g_vec (nnPartCoeff t₀ M₁ M₂ σ) w_proj := by
        intro σ
        refine evalCentralForm_nnPartCoeff_congr t₀ M₁ M₂ g_vec σ _ _ fun r hr => ?_
        change zeroExtendVec (M₁ + 1) h_past r =
          assembleFullShift htM h_past (consVec a' u_s2) ⟨r.1, _⟩
        rw [assembleFullShift_done_proj htM h_past a' u_s2 r]
        dsimp [zeroExtendVec]
        have hlt : r.1 < t_cur := by omega
        simp only [hlt, ↓reduceDIte]
      have hbf_eq : b_final a' =
          evalCentralForm g_vec (singleCoeff ⟨M₁, Nat.lt_succ_self M₁⟩ (-1 : ℤ)) w_proj := by
        rw [evalCentralForm_singleCoeff, hw_last, neg_one_mul]
      have hj_eta : (⟨j.1, j.2⟩ : Fin (2 * (2 ^ M₂ - 1) + 1)) = j := rfl
      rw [hj_eta]
      unfold stage2CoeffAux
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        exact hbf_eq
      · simp only [hj0, ↓reduceDIte]
        dsimp [B, M₂] at j ⊢
        let σ_j := (auxPairEquiv (M₁ - t₀) ⟨j.1 - 1, by have := j.2; omega⟩).1.1
        cases hp2 : ((auxPairEquiv (M₁ - t₀) ⟨j.1 - 1, by have := j.2; omega⟩).1.2)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalCentralForm_sub_coeff g_vec hg_center, ← hbf_eq, ← ha_eq σ_j]
        · simp only [↓reduceIte]
          have hgrp : b_final a' * (a_cur σ_j * b_final a')⁻¹ = (a_cur σ_j)⁻¹ := by group
          rw [hgrp, evalCentralForm_neg_coeff g_vec hg_center, ← ha_eq σ_j]
    simp_rw [hshifts] at hs2
    exact hs2
  | @step t_cur curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    intro r hr k_N ht_eq htM hg_tr h_past c_cur hc_zero I hI
    let r' := rest.numSteps
    have hr_eq : r = r' + 1 := hr.symm
    subst hr_eq
    let a_cur : (Fin k_N → Bool) → G := fun σ =>
      evalCentralForm g_vec (nnPartCoeff t₀ M₁ k_N σ) (zeroExtendVec (M₁ + 1) h_past)
    have ha_center : ∀ σ, a_cur σ ∈ Subgroup.center G :=
      fun σ => evalCentralForm_mem_center g_vec hg_center _ _
    have ht_le_M₁ : t_cur < M₁ := by omega
    have hg_cur : g_vec ⟨t_cur, by omega⟩ = ⁅T l, T curSlot⁆ := by
      have h0 := hg_tr 0 (Nat.zero_le _)
      have hidx : (⟨t_cur + 0, by omega⟩ : Fin (M₁ + 1)) = ⟨t_cur, by omega⟩ :=
        Fin.ext rfl
      rw [hidx] at h0
      exact h0
    have hqz2 : q0.z2 = (g_vec ⟨t_cur, by omega⟩)⁻¹ := by
      rw [hv.q0_z2, hg_cur]
    let nextQ0 := (q0.extend).mul hG ((piv.poly.extend).inv hG)
    let nextOthers := stepOthers hG others piv
    let a_next : ℤ → (Fin (k_N + 1) → Bool) → G := fun a σ' =>
      evalCentralForm g_vec (nnPartCoeff t₀ M₁ (k_N + 1) σ')
        (zeroExtendVec (M₁ + 1) (snocVec h_past a))
    let c_next : ℤ → (Fin (k_N + 1) → Bool) → G := fun a σ' =>
      if σ' (Fin.last k_N) then
        (a_cur (fun i => σ' i.castSucc)) ^ a * c_cur (fun i => σ' i.castSucc) *
          shiftConstPart q0 h_past a
      else
        c_cur (fun i => σ' i.castSucc)
    let W : ℤ → X → ℂ := fun a z =>
      evalDroppedOthers hG S T f v others piv (snocVec h_past a) z
    let Φ : ℤ → ℤ → X → ℂ := fun a n z =>
      (∏ σ' : Fin (k_N + 1) → Bool,
        conjPow ((k_N + 1) + bitWeight σ')
          (F₁ (S.act ((a_next a σ') ^ n * c_next a σ' *
            nextQ0.eval n (snocVec h_past a)) z))) *
        evalOtherList S T f v nextOthers (snocVec h_past a) n z
    have hvdc := vdc_cs_step S hN hI
      (fun n y =>
        (∏ σ : Fin k_N → Bool,
          conjPow (k_N + bitWeight σ)
            (F₁ (S.act ((a_cur σ) ^ n * c_cur σ * q0.eval n h_past) y))) *
        evalOtherList S T f v others h_past n y)
      (fun n _ =>
        (Finset.measurable_prod _ fun _ _ =>
          measurable_conjPow _ (hF₁m.comp (S.mp _).measurable)).mul
          (measurable_evalOtherList S T hfm v others h_past n))
      (fun n _ y => by
        rw [norm_mul]
        refine mul_le_one_nonneg (norm_nonneg _) ?_ (norm_nonneg _)
          (norm_evalOtherList_le_one S T hfb v others h_past n y)
        rw [norm_prod]
        refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun _ _ => ?_
        rw [norm_conjPow]; exact hF₁b _)
      (fun n => piv.poly.eval n h_past)
      W Φ
      (fun a _ z => norm_evalDroppedOthers_le_one hG S T hfb v others piv (snocVec h_past a) z)
      (fun a _ n _ =>
        (Finset.measurable_prod _ fun _ _ =>
          measurable_conjPow _ (hF₁m.comp (S.mp _).measurable)).mul
          (measurable_evalOtherList S T hfm v nextOthers (snocVec h_past a) n))
      (fun a _ n _ z => by
        dsimp [Φ]
        rw [norm_mul]
        refine mul_le_one_nonneg (norm_nonneg _) ?_ (norm_nonneg _)
          (norm_evalOtherList_le_one S T hfb v nextOthers (snocVec h_past a) n z)
        rw [norm_prod]
        refine finset_prod_le_one_nonneg _ _ (fun _ _ => norm_nonneg _) fun _ _ => ?_
        rw [norm_conjPow]; exact hF₁b _)
      (fun a _ n _ z => by
        rw [map_mul]
        have hinit : (fun idx => snocVec h_past a idx.castSucc) = h_past :=
          funext fun idx => snocVec_castSucc h_past a idx
        have hq_un : q0.eval n h_past * (piv.poly.eval n h_past)⁻¹ =
            nextQ0.eval n (snocVec h_past a) := by
          dsimp [nextQ0]
          rw [SymPoly.mul_eval hG, SymPoly.inv_eval hG, SymPoly.extend_eval,
            SymPoly.extend_eval, hinit]
        have hq_sh : q0.eval (n + a) h_past * (piv.poly.eval n h_past)⁻¹ =
            (q0.z2 ^ a) ^ n * shiftConstPart q0 h_past a * nextQ0.eval n (snocVec h_past a) := by
          calc q0.eval (n + a) h_past * (piv.poly.eval n h_past)⁻¹
              = (q0.eval (n + a) h_past * (q0.eval n h_past)⁻¹) *
                  (q0.eval n h_past * (piv.poly.eval n h_past)⁻¹) := by group
            _ = (q0.z2 ^ (n * a) * shiftConstPart q0 h_past a) *
                  nextQ0.eval n (snocVec h_past a) := by
                  rw [SymPoly.shift_ratio_eval_scp, hq_un]
            _ = (q0.z2 ^ a) ^ n * shiftConstPart q0 h_past a *
                  nextQ0.eval n (snocVec h_past a) := by
                  rw [mul_comm n a, zpow_mul]
        have ha_ext_eq : ∀ σ : Fin k_N → Bool,
            evalCentralForm g_vec (nnPartCoeff t₀ M₁ k_N σ)
              (zeroExtendVec (M₁ + 1) (snocVec h_past a)) = a_cur σ := by
          intro σ
          refine evalCentralForm_nnPartCoeff_congr t₀ M₁ k_N g_vec σ _ _ fun idx hidx => ?_
          dsimp [zeroExtendVec, snocVec]
          have h1 : idx.1 < t_cur := by omega
          have h2 : idx.1 < t_cur + 1 := by omega
          simp only [h2, h1, ↓reduceDIte]
        have ha_false : ∀ σ : Fin k_N → Bool, a_next a (snocVec σ false) = a_cur σ := by
          intro σ
          dsimp [a_next]
          rw [nnPartCoeff_snoc_false, ha_ext_eq σ]
        have ha_true : ∀ σ : Fin k_N → Bool,
            a_next a (snocVec σ true) = a_cur σ * q0.z2 ^ a := by
          intro σ
          dsimp [a_next]
          have htk : t₀ + k_N ≤ M₁ := by omega
          have hcoeff : nnPartCoeff t₀ M₁ (k_N + 1) (snocVec σ true) =
              fun idx => nnPartCoeff t₀ M₁ k_N σ idx +
                singleCoeff (⟨t₀ + k_N, by omega⟩ : Fin (M₁ + 1)) (-1 : ℤ) idx :=
            funext fun idx => nnPartCoeff_snoc_true t₀ M₁ k_N htk σ idx
          rw [hcoeff, evalCentralForm_add_coeff g_vec hg_center, ha_ext_eq σ,
            evalCentralForm_singleCoeff]
          have hval : zeroExtendVec (M₁ + 1) (snocVec h_past a) ⟨t₀ + k_N, by omega⟩ = a := by
            dsimp [zeroExtendVec, snocVec]
            have hlt : t₀ + k_N < t_cur + 1 := by omega
            have hnot : ¬ (t₀ + k_N < t_cur) := by omega
            simp only [hlt, hnot, ↓reduceDIte]
          have hg_tk : g_vec ⟨t₀ + k_N, by omega⟩ = g_vec ⟨t_cur, by omega⟩ := by
            congr 1; apply Fin.ext; dsimp; omega
          rw [hval, hg_tk, hqz2, inv_zpow, ← zpow_neg, neg_one_mul]
        have htar_prod :
            starRingEnd ℂ
                (∏ σ : Fin k_N → Bool,
                  conjPow (k_N + bitWeight σ)
                    (F₁ (S.act ((a_cur σ) ^ n * c_cur σ * q0.eval n h_past)
                      (S.act ((piv.poly.eval n h_past)⁻¹) z)))) *
              (∏ σ : Fin k_N → Bool,
                conjPow (k_N + bitWeight σ)
                  (F₁ (S.act ((a_cur σ) ^ (n + a) * c_cur σ * q0.eval (n + a) h_past)
                    (S.act ((piv.poly.eval n h_past)⁻¹) z)))) =
            ∏ σ' : Fin (k_N + 1) → Bool,
              conjPow ((k_N + 1) + bitWeight σ')
                (F₁ (S.act ((a_next a σ') ^ n * c_next a σ' *
                  nextQ0.eval n (snocVec h_past a)) z)) := by
          rw [map_prod, ← Finset.prod_mul_distrib, prod_boolCube_snocVec k_N]
          refine Finset.prod_congr rfl fun σ _ => ?_
          have hcs : (fun i : Fin k_N => snocVec σ false i.castSucc) = σ :=
            funext fun i => snocVec_castSucc σ false i
          have hct : (fun i : Fin k_N => snocVec σ true i.castSucc) = σ :=
            funext fun i => snocVec_castSucc σ true i
          have hc_f : c_next a (snocVec σ false) = c_cur σ := by
            dsimp [c_next]
            rw [snocVec_last]
            simp only [Bool.false_eq_true, ↓reduceIte, hcs]
          have hc_t : c_next a (snocVec σ true) =
              (a_cur σ) ^ a * c_cur σ * shiftConstPart q0 h_past a := by
            dsimp [c_next]
            rw [snocVec_last]
            simp only [↓reduceIte, hct]
          rw [star_conjPow, bitWeight_snocVec, bitWeight_snocVec,
            ha_false, ha_true, hc_f, hc_t]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have hpar1 : (k_N + 1) + bitWeight σ = k_N + bitWeight σ + 1 := by omega
          have hpar2 : (k_N + 1) + (bitWeight σ + 1) = (k_N + bitWeight σ) + 2 := by omega
          rw [hpar1, hpar2, conjPow_add_two, ← S.act_mul, ← S.act_mul]
          have hgrp1 : ((a_cur σ) ^ n * c_cur σ * q0.eval n h_past) *
              (piv.poly.eval n h_past)⁻¹ =
              (a_cur σ) ^ n * c_cur σ * nextQ0.eval n (snocVec h_past a) := by
            rw [mul_assoc ((a_cur σ) ^ n * c_cur σ), hq_un]
          have hgrp2 : ((a_cur σ) ^ (n + a) * c_cur σ * q0.eval (n + a) h_past) *
              (piv.poly.eval n h_past)⁻¹ =
              (a_cur σ * q0.z2 ^ a) ^ n *
                ((a_cur σ) ^ a * c_cur σ * shiftConstPart q0 h_past a) *
                nextQ0.eval n (snocVec h_past a) := by
            rw [mul_assoc ((a_cur σ) ^ (n + a) * c_cur σ), hq_sh, zpow_add]
            have hz2n_c : Commute ((q0.z2 ^ a) ^ n) ((a_cur σ) ^ a * c_cur σ) :=
              center_commute (Subgroup.zpow_mem _ (Subgroup.zpow_mem _ q0.hz2_center a) n) _
            have haz2 : Commute (a_cur σ) (q0.z2 ^ a) :=
              center_commute (ha_center σ) _
            calc (a_cur σ) ^ n * (a_cur σ) ^ a * c_cur σ *
                  ((q0.z2 ^ a) ^ n * shiftConstPart q0 h_past a * nextQ0.eval n (snocVec h_past a))
                = (a_cur σ) ^ n * (((a_cur σ) ^ a * c_cur σ) * (q0.z2 ^ a) ^ n) *
                    shiftConstPart q0 h_past a * nextQ0.eval n (snocVec h_past a) := by group
              _ = (a_cur σ) ^ n * ((q0.z2 ^ a) ^ n * ((a_cur σ) ^ a * c_cur σ)) *
                    shiftConstPart q0 h_past a * nextQ0.eval n (snocVec h_past a) := by
                    rw [hz2n_c.symm.eq]
              _ = ((a_cur σ) ^ n * (q0.z2 ^ a) ^ n) *
                    ((a_cur σ) ^ a * c_cur σ * shiftConstPart q0 h_past a) *
                    nextQ0.eval n (snocVec h_past a) := by group
              _ = (a_cur σ * q0.z2 ^ a) ^ n *
                    ((a_cur σ) ^ a * c_cur σ * shiftConstPart q0 h_past a) *
                    nextQ0.eval n (snocVec h_past a) := by rw [← haz2.mul_zpow n]
          rw [hgrp1, hgrp2]
        calc (starRingEnd ℂ
                  (∏ σ : Fin k_N → Bool,
                    conjPow (k_N + bitWeight σ)
                      (F₁ (S.act ((a_cur σ) ^ n * c_cur σ * q0.eval n h_past)
                        (S.act ((piv.poly.eval n h_past)⁻¹) z)))) *
                starRingEnd ℂ
                  (evalOtherList S T f v others h_past n (S.act ((piv.poly.eval n h_past)⁻¹) z))) *
              ((∏ σ : Fin k_N → Bool,
                  conjPow (k_N + bitWeight σ)
                    (F₁ (S.act ((a_cur σ) ^ (n + a) * c_cur σ * q0.eval (n + a) h_past)
                      (S.act ((piv.poly.eval n h_past)⁻¹) z)))) *
                evalOtherList S T f v others h_past (n + a) (S.act ((piv.poly.eval n h_past)⁻¹) z))
            = (starRingEnd ℂ
                  (∏ σ : Fin k_N → Bool,
                    conjPow (k_N + bitWeight σ)
                      (F₁ (S.act ((a_cur σ) ^ n * c_cur σ * q0.eval n h_past)
                        (S.act ((piv.poly.eval n h_past)⁻¹) z)))) *
                (∏ σ : Fin k_N → Bool,
                  conjPow (k_N + bitWeight σ)
                    (F₁ (S.act ((a_cur σ) ^ (n + a) * c_cur σ * q0.eval (n + a) h_past)
                      (S.act ((piv.poly.eval n h_past)⁻¹) z))))) *
              (starRingEnd ℂ
                  (evalOtherList S T f v others h_past n (S.act ((piv.poly.eval n h_past)⁻¹) z)) *
                evalOtherList S T f v others h_past (n + a) (S.act ((piv.poly.eval n h_past)⁻¹) z)) := by
              ring
          _ = (∏ σ' : Fin (k_N + 1) → Bool,
                conjPow ((k_N + 1) + bitWeight σ')
                  (F₁ (S.act ((a_next a σ') ^ n * c_next a σ' *
                    nextQ0.eval n (snocVec h_past a)) z))) *
              (W a z * evalOtherList S T f v nextOthers (snocVec h_past a) n z) := by
              rw [htar_prod, otherList_vdc_split hG]
          _ = W a z * Φ a n z := by dsimp [Φ]; ring)
    refine le_trans hvdc ?_
    refine two_mul_sqrt_four_avg hN ((mAux + 1) + r')
      (fun a => ∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ)
      (fun u_rem : Fin ((((mAux + 1) + 1) + r') + 1) → ℤ =>
        ‖∫ w, ccBoxSigned S
          (fun j => z_map j (assembleFullShift htM h_past u_rem))
          (fun y => conjPow (M₁ - t₀) (F₁ y)) w ∂μ‖)
      (fun _ => norm_nonneg _) fun a _ => ?_
    have ht_eq' : t_cur + 1 = t₀ + (k_N + 1) := by omega
    have htM' : (t_cur + 1) + r' = M₁ := by omega
    have hg_tr' : ∀ (u : ℕ) (_hu : u ≤ r'),
        g_vec ⟨(t_cur + 1) + u, by omega⟩ = ⁅T l, T (rest.slotAtNat u)⁆ := by
      intro u hu
      have h1 := hg_tr (u + 1) (Nat.succ_le_succ hu)
      have hidx : (⟨(t_cur + 1) + u, by omega⟩ : Fin (M₁ + 1)) =
          ⟨t_cur + (u + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact h1
    have hc_zero' : c_next a (fun _ => false) = 1 := by
      dsimp [c_next]
      simp [hc_zero]
    have hih := ih r' rfl (k_N + 1) ht_eq' htM' hg_tr' (snocVec h_past a) (c_next a) hc_zero'
      (le_trans (shiftInter_subset a) hI)
    have hfn_eq : (fun u' : Fin (((mAux + 1) + 1) + r') → ℤ =>
        ‖∫ w, ccBoxSigned S
          (fun j => z_map j (assembleFullShift htM' (snocVec h_past a) u'))
          (fun y => conjPow (M₁ - t₀) (F₁ y)) w ∂μ‖) =
      (fun u' : Fin (((mAux + 1) + 1) + r') → ℤ =>
        ‖∫ w, ccBoxSigned S
          (fun j => z_map j (assembleFullShift htM h_past (consVec a u')))
          (fun y => conjPow (M₁ - t₀) (F₁ y)) w ∂μ‖) := by
      funext u'
      rw [assembleFullShift_step htM h_past a u']
    rwa [hfn_eq] at hih

/-- Full two-phase `CC + NN` Stage-1 + Stage-2 walk when `hasN` holds (abstract `BoxNorm`). -/
lemma two_phase_walk {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G)
    (S : MPSystem G X μ) {k q N : ℕ} (hN : 1 ≤ N)
    (T : Fin k → G) (l : Fin k)
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (v : Fin q → ℤ)
    (t₀ M₁ mAux : ℕ) (hmAux : mAux = 2 * (2 ^ (M₁ - t₀) - 1))
    (g_vec : Fin (M₁ + 1) → G) (hg_center : ∀ i, g_vec i ∈ Subgroup.center G)
    (d_map : Fin t₀ → (Fin (M₁ + 1 + (mAux + 1)) → ℤ) → G)
    (hd_past : ∀ (idx : Fin t₀) (h₁ h₂ : Fin (M₁ + 1 + (mAux + 1)) → ℤ),
      (∀ i : Fin (M₁ + 1 + (mAux + 1)), i.1 ≤ idx.1 → h₁ i = h₂ i) →
      d_map idx h₁ = d_map idx h₂)
    (z_map : Fin (mAux + 1) → (Fin (M₁ + 1 + (mAux + 1)) → ℤ) → G)
    (hz_map : ∀ (h : Fin (M₁ + 1 + (mAux + 1)) → ℤ) (j : Fin (mAux + 1)),
      z_map j h =
        (evalCentralForm g_vec (stage2CoeffAux t₀ M₁ ⟨j.1, by omega⟩)
          (fun i : Fin (M₁ + 1) => h ⟨i.1, by omega⟩)) ^ (h ⟨M₁ + 1 + j.1, by omega⟩))
    (BoxNorm : (Fin (M₁ + 1 + (mAux + 1)) → ℤ) → ℝ)
    (hBox0 : ∀ h, 0 ≤ BoxNorm h)
    (hBox_eq : ∀ h : Fin (M₁ + 1 + (mAux + 1)) → ℤ,
      ‖∫ w, ccBoxSigned S (fun j => z_map j h)
        (fun y => conjPow (M₁ - t₀)
          (ccBoxSigned S (fun idx => d_map idx h) (cubeFunc S (T l) (f l) v) y)) w ∂μ‖ =
      BoxNorm h)
    {t : ℕ} {curSlot : Fin k} {q0 : SymPoly T t} {others : List (OtherTerm T t)}
    (tr : Stage1Trace hG l T t curSlot q0 others) :
    ∀ (r : ℕ) (_hr : tr.numSteps = r)
      (_hFinalN : ¬ Commute (T l) (T (tr.slotAtNat tr.numSteps)))
      (_ht_c : t + tr.cPhaseSteps = t₀)
      (htM : t + r = M₁)
      (_hg_tr : ∀ (u : ℕ) (_hu : u ≤ r), g_vec ⟨t + u, by omega⟩ = ⁅T l, T (tr.slotAtNat u)⁆)
      (_hd_tr : ∀ (u : ℕ) (hu : u ≤ tr.numSteps) (htu : t + u < t₀)
        (h : Fin (M₁ + 1 + (mAux + 1)) → ℤ),
        d_map ⟨t + u, htu⟩ h =
          shiftConstPart (tr.q0AtNat u hu)
            (fun i : Fin (t + u) => h ⟨i.1, by omega⟩)
            (h ⟨t + u, by omega⟩))
      (h_past : Fin t → ℤ)
      {I : Finset ℤ} (_hI : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ)),
      ∫ y, ‖((N : ℂ))⁻¹ * ∑ n ∈ I,
          ccBoxSigned S (dPrefix (M₁ + 1 + (mAux + 1)) d_map (by omega) h_past)
            (cubeFunc S (T l) (f l) v) (S.act (q0.eval n h_past) y) *
          evalOtherList S T f v others h_past n y‖ ^ 2 ∂μ ≤
        4 * (avgSymBox N (fun u_rem : Fin (((mAux + 1) + 1) + r) → ℤ =>
          BoxNorm (assembleFullShift htM h_past u_rem))) ^
          ((2 : ℝ) ^ (-(((mAux + 1) + r : ℕ) : ℤ))) := by
  induction tr with
  | @done t_cur curSlot q0 hv =>
    intro r hr hFinalN ht_c htM hg_tr _ h_past I hI
    let trDone : Stage1Trace hG l T t_cur curSlot q0 [] := Stage1Trace.done curSlot q0 hv
    have hnc : ¬ Commute (T l) (T curSlot) := hFinalN
    have hc0 : trDone.cPhaseSteps = 0 := trDone.cPhaseSteps_eq_zero_of_not_comm hnc
    have ht_t₀ : t_cur = t₀ := by
      change t_cur + trDone.cPhaseSteps = t₀ at ht_c
      omega
    let p := M₁ + 1 + (mAux + 1)
    let F₁ : X → ℂ :=
      ccBoxSigned S (dPrefix p d_map (by omega) h_past) (cubeFunc S (T l) (f l) v)
    have hF₁m : Measurable F₁ :=
      measurable_ccBoxSigned S _ (measurable_cubeFunc S (T l) (hfm l) v)
    have hF₁b : ∀ y, ‖F₁ y‖ ≤ 1 :=
      norm_ccBoxSigned_le_one S _ (norm_cubeFunc_le_one S (T l) (hfb l) v)
    have hnn := nn_phase_walk hG S hN T l f hfm hfb v t₀ M₁ mAux hmAux g_vec hg_center
      z_map hz_map F₁ hF₁m hF₁b trDone r hr 0 (by omega) htM hg_tr h_past (fun _ => 1) rfl hI
    have hprod0 : ∀ (n : ℤ) (y : X),
        (∏ σ : Fin 0 → Bool,
          conjPow (0 + bitWeight σ)
            (F₁ (S.act ((evalCentralForm g_vec (nnPartCoeff t₀ M₁ 0 σ)
              (zeroExtendVec (M₁ + 1) h_past)) ^ n * 1 * q0.eval n h_past) y))) =
        F₁ (S.act (q0.eval n h_past) y) := by
      intro n y
      have hu0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [hu0, Finset.prod_singleton, nnPartCoeff_zero, evalCentralForm_zero_coeff,
        one_zpow, mul_one, one_mul]
      have hbw0 : bitWeight (Fin.elim0 : Fin 0 → Bool) = 0 := rfl
      rw [hbw0, add_zero, conjPow_zero]
    simp_rw [hprod0] at hnn
    have hfn_eq : (fun u_rem : Fin (((mAux + 1) + 1) + r) → ℤ =>
        ‖∫ w, ccBoxSigned S
          (fun j => z_map j (assembleFullShift htM h_past u_rem))
          (fun y => conjPow (M₁ - t₀) (F₁ y)) w ∂μ‖) =
      (fun u_rem : Fin (((mAux + 1) + 1) + r) → ℤ =>
        BoxNorm (assembleFullShift htM h_past u_rem)) := by
      funext u_rem
      let h := assembleFullShift htM h_past u_rem
      have hF₁_eq : F₁ = ccBoxSigned S (fun idx : Fin t₀ => d_map idx h)
          (cubeFunc S (T l) (f l) v) := by
        subst ht_t₀
        dsimp [F₁]
        congr 1
        funext idx
        dsimp [dPrefix]
        refine hd_past idx _ _ fun i hi => ?_
        dsimp [zeroExtendVec, h, assembleFullShift]
        have hlt : i.1 < t_cur := Nat.lt_of_le_of_lt hi idx.2
        simp only [hlt, ↓reduceDIte]
      rw [hF₁_eq]
      exact hBox_eq h
    rwa [hfn_eq] at hnn
  | @step t_cur curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest ih =>
    intro r hr hFinalN ht_c htM hg_tr hd_tr h_past I hI
    let trStep : Stage1Trace hG l T t_cur curSlot q0 others :=
      Stage1Trace.step curSlot q0 others hv piv hpiv hmin nextSlot hSlot rest
    let p := M₁ + 1 + (mAux + 1)
    by_cases hcomm : Commute (T l) (T curSlot)
    · let r' := rest.numSteps
      have hr_eq : r = r' + 1 := hr.symm
      subst hr_eq
      have hcs : trStep.cPhaseSteps = rest.cPhaseSteps + 1 := by
        classical
        dsimp [trStep, Stage1Trace.cPhaseSteps]; simp [hcomm]
      have ht_c' : (t_cur + 1) + rest.cPhaseSteps = t₀ := by
        change t_cur + trStep.cPhaseSteps = t₀ at ht_c; omega
      have ht_lt : t_cur < t₀ := by omega
      have ht_le : t_cur ≤ t₀ := Nat.le_of_lt ht_lt
      have ht1_le : t_cur + 1 ≤ t₀ := ht_lt
      have hz2_one : q0.z2 = 1 := by
        rw [hv.q0_z2, commutatorElement_eq_one_iff_commute.mpr hcomm, inv_one]
      let F₀ := cubeFunc S (T l) (f l) v
      let F_cur := ccBoxSigned S (dPrefix p d_map ht_le h_past) F₀
      have hFm : Measurable F_cur :=
        measurable_ccBoxSigned S _ (measurable_cubeFunc S (T l) (hfm l) v)
      have hFb : ∀ y, ‖F_cur y‖ ≤ 1 :=
        norm_ccBoxSigned_le_one S _ (norm_cubeFunc_le_one S (T l) (hfb l) v)
      let nextQ0 := (q0.extend).mul hG ((piv.poly.extend).inv hG)
      let nextOthers := stepOthers hG others piv
      let F_next : ℤ → X → ℂ := fun a w =>
        ccBoxSigned S (dPrefix p d_map ht1_le (snocVec h_past a)) F₀ w
      have hF_next_eq : ∀ a w,
          starRingEnd ℂ (F_cur w) * F_cur (S.act (shiftConstPart q0 h_past a) w) =
            F_next a w := by
        intro a w
        dsimp [F_cur, F_next]
        rw [ccBoxSigned_snoc]
        congr 1
        funext idx
        dsimp [snocVec, dPrefix]
        by_cases hlt : idx.1 < t_cur
        · simp only [hlt, ↓reduceDIte]
          refine hd_past ⟨idx.1, by omega⟩ _ _ fun i hi => ?_
          dsimp [zeroExtendVec, snocVec]
          have h1 : i.1 < t_cur := by dsimp at hi; omega
          have h2 : i.1 < t_cur + 1 := by omega
          simp only [h2, h1, ↓reduceDIte]
        · simp only [hlt, ↓reduceDIte]
          have hfin : (⟨idx.1, Nat.lt_of_lt_of_le idx.2 ht1_le⟩ : Fin t₀) = ⟨t_cur + 0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
          have h0 := hd_tr 0 (Nat.zero_le _) (by omega) (zeroExtendVec p (snocVec h_past a))
          rw [h0]
          dsimp [Stage1Trace.q0AtNat]
          have hp_eq : (fun i : Fin t_cur =>
              zeroExtendVec p (snocVec h_past a) ⟨i.1, by omega⟩) = h_past := by
            funext i
            dsimp [zeroExtendVec, snocVec]
            have h1 : i.1 < t_cur := i.2
            have h2 : i.1 < t_cur + 1 := by omega
            simp only [h2, h1, ↓reduceDIte, ↓reduceIte]
          have ha_eq : zeroExtendVec p (snocVec h_past a) ⟨t_cur, by omega⟩ = a := by
            dsimp [zeroExtendVec, snocVec]
            have h1 : ¬ (t_cur < t_cur) := Nat.lt_irrefl t_cur
            have h2 : t_cur < t_cur + 1 := Nat.lt_succ_self t_cur
            simp only [h2, h1, ↓reduceDIte]
          rw [hp_eq, ha_eq]
      let W : ℤ → X → ℂ := fun a z =>
        evalDroppedOthers hG S T f v others piv (snocVec h_past a) z
      let Φ : ℤ → ℤ → X → ℂ := fun a n z =>
        F_next a (S.act (nextQ0.eval n (snocVec h_past a)) z) *
          evalOtherList S T f v nextOthers (snocVec h_past a) n z
      have hvdc := vdc_cs_step S hN hI
        (fun n y => F_cur (S.act (q0.eval n h_past) y) *
          evalOtherList S T f v others h_past n y)
        (fun n _ => (hFm.comp (S.mp _).measurable).mul
          (measurable_evalOtherList S T hfm v others h_past n))
        (fun n _ y => by
          rw [norm_mul]
          exact mul_le_one_nonneg (norm_nonneg _) (hFb _) (norm_nonneg _)
            (norm_evalOtherList_le_one S T hfb v others h_past n y))
        (fun n => piv.poly.eval n h_past)
        W Φ
        (fun a _ z => norm_evalDroppedOthers_le_one hG S T hfb v others piv (snocVec h_past a) z)
        (fun a _ n _ =>
          ((measurable_ccBoxSigned S _ (measurable_cubeFunc S (T l) (hfm l) v)).comp
            (S.mp _).measurable).mul
            (measurable_evalOtherList S T hfm v nextOthers (snocVec h_past a) n))
        (fun a _ n _ z => by
          dsimp [Φ, F_next]
          rw [norm_mul]
          exact mul_le_one_nonneg (norm_nonneg _)
            (norm_ccBoxSigned_le_one S _ (norm_cubeFunc_le_one S (T l) (hfb l) v) _)
            (norm_nonneg _)
            (norm_evalOtherList_le_one S T hfb v nextOthers (snocVec h_past a) n z))
        (fun a _ n _ z => by
          rw [map_mul]
          have hinit : (fun idx => snocVec h_past a idx.castSucc) = h_past :=
            funext fun idx => snocVec_castSucc h_past a idx
          have hq_un : q0.eval n h_past * (piv.poly.eval n h_past)⁻¹ =
              nextQ0.eval n (snocVec h_past a) := by
            dsimp [nextQ0]
            rw [SymPoly.mul_eval hG, SymPoly.inv_eval hG, SymPoly.extend_eval,
              SymPoly.extend_eval, hinit]
          have hq_sh : q0.eval (n + a) h_past * (piv.poly.eval n h_past)⁻¹ =
              shiftConstPart q0 h_past a * nextQ0.eval n (snocVec h_past a) := by
            calc q0.eval (n + a) h_past * (piv.poly.eval n h_past)⁻¹
                = (q0.eval (n + a) h_past * (q0.eval n h_past)⁻¹) *
                    (q0.eval n h_past * (piv.poly.eval n h_past)⁻¹) := by group
              _ = shiftConstPart q0 h_past a * nextQ0.eval n (snocVec h_past a) := by
                    rw [SymPoly.shift_ratio_eval_scp, hz2_one, one_zpow, one_mul, hq_un]
          have htar :
              starRingEnd ℂ (F_cur (S.act (q0.eval n h_past) (S.act ((piv.poly.eval n h_past)⁻¹) z))) *
                F_cur (S.act (q0.eval (n + a) h_past) (S.act ((piv.poly.eval n h_past)⁻¹) z)) =
              F_next a (S.act (nextQ0.eval n (snocVec h_past a)) z) := by
            rw [← S.act_mul, ← S.act_mul, hq_un, hq_sh, S.act_mul, hF_next_eq]
          calc (starRingEnd ℂ (F_cur (S.act (q0.eval n h_past) (S.act (piv.poly.eval n h_past)⁻¹ z))) *
                  starRingEnd ℂ (evalOtherList S T f v others h_past n (S.act (piv.poly.eval n h_past)⁻¹ z))) *
                (F_cur (S.act (q0.eval (n + a) h_past) (S.act (piv.poly.eval n h_past)⁻¹ z)) *
                  evalOtherList S T f v others h_past (n + a) (S.act (piv.poly.eval n h_past)⁻¹ z))
              = (starRingEnd ℂ (F_cur (S.act (q0.eval n h_past) (S.act (piv.poly.eval n h_past)⁻¹ z))) *
                  F_cur (S.act (q0.eval (n + a) h_past) (S.act (piv.poly.eval n h_past)⁻¹ z))) *
                (starRingEnd ℂ (evalOtherList S T f v others h_past n (S.act (piv.poly.eval n h_past)⁻¹ z)) *
                  evalOtherList S T f v others h_past (n + a) (S.act (piv.poly.eval n h_past)⁻¹ z)) := by
                ring
            _ = F_next a (S.act (nextQ0.eval n (snocVec h_past a)) z) *
                  (W a z * evalOtherList S T f v nextOthers (snocVec h_past a) n z) := by
                rw [htar, otherList_vdc_split hG]
            _ = W a z * Φ a n z := by dsimp [Φ]; ring)
      refine le_trans hvdc ?_
      refine two_mul_sqrt_four_avg hN ((mAux + 1) + r')
        (fun a => ∫ z, ‖((N : ℂ))⁻¹ * ∑ n ∈ shiftInter I a, Φ a n z‖ ^ 2 ∂μ)
        (fun u_rem : Fin ((((mAux + 1) + 1) + r') + 1) → ℤ =>
          BoxNorm (assembleFullShift htM h_past u_rem))
        (fun _ => hBox0 _) fun a _ => ?_
      have htM' : (t_cur + 1) + r' = M₁ := by omega
      have hg_tr' : ∀ (u : ℕ) (_hu : u ≤ r'),
          g_vec ⟨(t_cur + 1) + u, by omega⟩ = ⁅T l, T (rest.slotAtNat u)⁆ := by
        intro u hu
        have h1 := hg_tr (u + 1) (Nat.succ_le_succ hu)
        have hidx : (⟨(t_cur + 1) + u, by omega⟩ : Fin (M₁ + 1)) =
            ⟨t_cur + (u + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact h1
      have hd_tr' : ∀ (u : ℕ) (hu : u ≤ rest.numSteps) (htu : (t_cur + 1) + u < t₀)
          (h : Fin p → ℤ),
          d_map ⟨(t_cur + 1) + u, htu⟩ h =
            shiftConstPart (rest.q0AtNat u hu)
              (fun i : Fin ((t_cur + 1) + u) => h ⟨i.1, by omega⟩)
              (h ⟨(t_cur + 1) + u, by omega⟩) := by
        intro u hu htu h
        have h1 := hd_tr (u + 1) (Nat.succ_le_succ hu) (by omega) h
        have hadd_u : (t_cur + 1) + u = t_cur + (u + 1) := by omega
        have hfin : (⟨(t_cur + 1) + u, htu⟩ : Fin t₀) = ⟨t_cur + (u + 1), by omega⟩ :=
          Fin.ext hadd_u
        rw [hfin, h1]
        dsimp [Stage1Trace.q0AtNat]
        have hcast_scp : ∀ {a b : ℕ} (hab : a = b) (qp : SymPoly T a)
            (ha : Fin a → ℤ) (hb : Fin b → ℤ) (x y : ℤ),
            x = y → (∀ i : Fin a, ha i = hb ⟨i.1, by omega⟩) →
            shiftConstPart (hab ▸ qp) hb y = shiftConstPart qp ha x := by
          intro a b hab qp ha hb x y hxy hfg
          subst hab; subst hxy
          have : ha = hb := funext hfg
          rw [this]
        exact hcast_scp hadd_u
          (rest.q0AtNat u hu) _ _ _ _
          (congrArg h (Fin.ext (by dsimp; omega)))
          (fun _ => rfl)
      have hih := ih r' rfl hFinalN ht_c' htM' hg_tr' hd_tr' (snocVec h_past a)
        (le_trans (shiftInter_subset a) hI)
      have hfn_eq : (fun u' : Fin (((mAux + 1) + 1) + r') → ℤ =>
          BoxNorm (assembleFullShift htM' (snocVec h_past a) u')) =
        (fun u' : Fin (((mAux + 1) + 1) + r') → ℤ =>
          BoxNorm (assembleFullShift htM h_past (consVec a u'))) := by
        funext u'
        rw [assembleFullShift_step htM h_past a u']
      rwa [hfn_eq] at hih
    · have hc0 : trStep.cPhaseSteps = 0 := trStep.cPhaseSteps_eq_zero_of_not_comm hcomm
      have ht_t₀ : t_cur = t₀ := by
        change t_cur + trStep.cPhaseSteps = t₀ at ht_c
        omega
      let F₁ : X → ℂ :=
        ccBoxSigned S (dPrefix p d_map (by omega) h_past) (cubeFunc S (T l) (f l) v)
      have hF₁m : Measurable F₁ :=
        measurable_ccBoxSigned S _ (measurable_cubeFunc S (T l) (hfm l) v)
      have hF₁b : ∀ y, ‖F₁ y‖ ≤ 1 :=
        norm_ccBoxSigned_le_one S _ (norm_cubeFunc_le_one S (T l) (hfb l) v)
      have hnn := nn_phase_walk hG S hN T l f hfm hfb v t₀ M₁ mAux hmAux g_vec hg_center
        z_map hz_map F₁ hF₁m hF₁b trStep r hr 0 (by omega) htM hg_tr h_past (fun _ => 1) rfl hI
      have hprod0 : ∀ (n : ℤ) (y : X),
          (∏ σ : Fin 0 → Bool,
            conjPow (0 + bitWeight σ)
              (F₁ (S.act ((evalCentralForm g_vec (nnPartCoeff t₀ M₁ 0 σ)
                (zeroExtendVec (M₁ + 1) h_past)) ^ n * 1 * q0.eval n h_past) y))) =
          F₁ (S.act (q0.eval n h_past) y) := by
        intro n y
        have hu0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
        rw [hu0, Finset.prod_singleton, nnPartCoeff_zero, evalCentralForm_zero_coeff,
          one_zpow, mul_one, one_mul]
        have hbw0 : bitWeight (Fin.elim0 : Fin 0 → Bool) = 0 := rfl
        rw [hbw0, add_zero, conjPow_zero]
      simp_rw [hprod0] at hnn
      have hfn_eq : (fun u_rem : Fin (((mAux + 1) + 1) + r) → ℤ =>
          ‖∫ w, ccBoxSigned S
            (fun j => z_map j (assembleFullShift htM h_past u_rem))
            (fun y => conjPow (M₁ - t₀) (F₁ y)) w ∂μ‖) =
        (fun u_rem : Fin (((mAux + 1) + 1) + r) → ℤ =>
          BoxNorm (assembleFullShift htM h_past u_rem)) := by
        funext u_rem
        let h := assembleFullShift htM h_past u_rem
        have hF₁_eq : F₁ = ccBoxSigned S (fun idx : Fin t₀ => d_map idx h)
            (cubeFunc S (T l) (f l) v) := by
          subst ht_t₀
          dsimp [F₁]
          congr 1
          funext idx
          dsimp [dPrefix]
          refine hd_past idx _ _ fun i hi => ?_
          dsimp [zeroExtendVec, h, assembleFullShift]
          have hlt : i.1 < t_cur := Nat.lt_of_le_of_lt hi idx.2
          simp only [hlt, ↓reduceDIte]
        rw [hF₁_eq]
        exact hBox_eq h
      rwa [hfn_eq] at hnn

/-! ### Universal deduction of Gowers `U^{s+1}` and weighted `L²` bounds -/

lemma gowers_from_v_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s N p Q : ℕ} (hN : 1 ≤ N)
    (u : X → ℤ → ℂ)
    (Av : (Fin (s + 1) → ℤ) → ℝ)
    (Box : (Fin (s + 1) → ℤ) → (Fin p → ℤ) → ℝ)
    (hBox0 : ∀ v h, 0 ≤ Box v h)
    (hStep0 : ∫ x, (gowersNorm (s + 1) N (u x)) ^ (2 ^ (s + 1)) ∂μ ≤
      (2 : ℝ) ^ (s + 1) * Real.sqrt (avgSymBox N Av))
    (hAv : ∀ v, Av v ≤ 4 * (avgSymBox N (Box v)) ^ ((2 : ℝ) ^ (-(Q : ℤ)))) :
    ∫ x, (gowersNorm (s + 1) N (u x)) ^ (2 ^ (s + 1)) ∂μ ≤
      (2 : ℝ) ^ (s + 2) *
        (avgSymBox N (fun v => avgSymBox N (Box v))) ^ ((2 : ℝ) ^ (-((Q + 1 : ℕ) : ℤ))) := by
  have havg_le : avgSymBox N Av ≤
      4 * (avgSymBox N (fun v => avgSymBox N (Box v))) ^ ((2 : ℝ) ^ (-(Q : ℤ))) := by
    calc avgSymBox N Av
        ≤ avgSymBox N (fun v => 4 * (avgSymBox N (Box v)) ^ ((2 : ℝ) ^ (-(Q : ℤ)))) :=
          avgSymBox_mono hN fun v _ => hAv v
      _ = 4 * avgSymBox N (fun v => (avgSymBox N (Box v)) ^ ((2 : ℝ) ^ (-(Q : ℤ)))) :=
          avgSymBox_const_mul 4 _
      _ ≤ 4 * (avgSymBox N (fun v => avgSymBox N (Box v))) ^ ((2 : ℝ) ^ (-(Q : ℤ))) :=
          mul_le_mul_of_nonneg_left
            (avgSymBox_rpow_two_neg_le hN Q _ fun v => avgSymBox_nonneg hN (hBox0 v))
            (by norm_num)
  have hnonneg : 0 ≤ avgSymBox N (fun v => avgSymBox N (Box v)) :=
    avgSymBox_nonneg hN fun v => avgSymBox_nonneg hN (hBox0 v)
  have hexp : (2 : ℝ) ^ (-((Q + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(Q : ℤ)) * ((1 : ℝ) / 2) := by
    have h1 : (-((Q + 1 : ℕ) : ℤ)) = -(Q : ℤ) + (-1 : ℤ) := by omega
    rw [h1, zpow_add₀ (by norm_num)]; norm_num
  calc ∫ x, (gowersNorm (s + 1) N (u x)) ^ (2 ^ (s + 1)) ∂μ
      ≤ (2 : ℝ) ^ (s + 1) * Real.sqrt (avgSymBox N Av) := hStep0
    _ ≤ (2 : ℝ) ^ (s + 1) *
          Real.sqrt (4 * (avgSymBox N (fun v => avgSymBox N (Box v))) ^ ((2 : ℝ) ^ (-(Q : ℤ)))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt havg_le) (by positivity)
    _ = (2 : ℝ) ^ (s + 2) *
          (avgSymBox N (fun v => avgSymBox N (Box v))) ^ ((2 : ℝ) ^ (-((Q + 1 : ℕ) : ℤ))) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, ← Real.rpow_mul hnonneg, ← hexp,
          show s + 2 = (s + 1) + 1 by omega, pow_succ]
        ring

lemma conjPow_mul_star (r : ℕ) (a b : ℂ) :
    conjPow r (a * starRingEnd ℂ b) = conjPow r a * starRingEnd ℂ (conjPow r b) := by
  rw [conjPow_mul, ← conjPow_one b, ← conjPow_add r 1, add_comm r 1, conjPow_add 1 r, conjPow_one]

lemma twoStepBoxIntegral_prod_norm {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {s t₀ L p : ℕ} (T_l : G)
    (d : Fin t₀ → (Fin p → ℤ) → G) (z : Fin L → (Fin p → ℤ) → G)
    (f_l : X → ℂ)
    (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ) :
    ‖twoStepBoxIntegral (prodMPSystem S S) T_l d z
      (fun q : X × X => f_l q.1 * starRingEnd ℂ (f_l q.2)) v h‖ =
      ‖twoStepBoxIntegral S T_l d z f_l v h‖ ^ 2 := by
  have := S.isProb
  let I : X → ℂ := fun x =>
    ∏ ω : Fin (s + 1) → Bool,
      ∏ τ : Fin t₀ → Bool,
        ∏ ε : Fin L → Bool,
          conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
            (f_l (S.act (twoStepVertexShift T_l d z v h ω τ ε) x))
  have hpt : ∀ q : X × X,
      (∏ ω : Fin (s + 1) → Bool,
        ∏ τ : Fin t₀ → Bool,
          ∏ ε : Fin L → Bool,
            conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
              ((fun q : X × X => f_l q.1 * starRingEnd ℂ (f_l q.2))
                ((prodMPSystem S S).act (twoStepVertexShift T_l d z v h ω τ ε) q))) =
      I q.1 * starRingEnd ℂ (I q.2) := by
    intro q
    dsimp [I, prodMPSystem]
    simp_rw [conjPow_mul_star, Finset.prod_mul_distrib, map_prod]
  unfold twoStepBoxIntegral
  change ‖∫ q : X × X, _ ∂(μ.prod μ)‖ = ‖∫ x, I x ∂μ‖ ^ 2
  simp_rw [hpt]
  rw [integral_prod_mul (μ := μ) (ν := μ) I (fun x => starRingEnd ℂ (I x)),
    norm_mul, integral_conj, RCLike.norm_conj, sq]

lemma weighted_L2_from_s0_gowers {G X : Type*} [Group G] [MeasurableSpace X]
    {k t₀ L R p N : ℕ} (hN : 1 ≤ N) (T : Fin k → G) (l : Fin k)
    (d : Fin t₀ → (Fin p → ℤ) → G) (z : Fin L → (Fin p → ℤ) → G)
    (μ : Measure X) (S : MPSystem G X μ)
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (hGowProd :
      ∫ y : X × X, (gowersNorm 1 N (orbitProd (prodMPSystem S S) T
          (fun m q => f m q.1 * starRingEnd ℂ (f m q.2)) y)) ^ 2 ∂(μ.prod μ) ≤
        (2 : ℝ) ^ 2 *
          (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
            avgSymBox N (fun h : Fin p → ℤ =>
              ‖twoStepBoxIntegral (prodMPSystem S S) (T l) d z
                (fun q : X × X => f l q.1 * starRingEnd ℂ (f l q.2)) v₁ h‖))) ^
            ((2 : ℝ) ^ (-(R : ℤ))))
    (w : ℤ → ℂ) (hw : ∀ n : ℤ, ‖w n‖ ≤ 1) :
    ∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ ≤
      2 *
        (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
          avgSymBox N (fun h : Fin p → ℤ =>
            ‖twoStepBoxIntegral S (T l) d z (f l) v₁ h‖ ^ 2))) ^
          ((2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ))) := by
  have huw := universal_weight_elim_sq S hN T f hfm hfb w hw
  simp_rw [← gowersNorm_one_sq_eq N] at huw
  have hs0 := hGowProd
  simp_rw [twoStepBoxIntegral_prod_norm] at hs0
  have hsq_le : (∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ) ^ 2 ≤
      4 *
        (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
          avgSymBox N (fun h : Fin p → ℤ =>
            ‖twoStepBoxIntegral S (T l) d z (f l) v₁ h‖ ^ 2))) ^
          ((2 : ℝ) ^ (-(R : ℤ))) := by
    calc _ ≤ _ := huw
      _ ≤ _ := by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hs0
  have hnonneg_lhs : 0 ≤ ∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hnonneg_avg : 0 ≤ avgSymBox N (fun v₁ : Fin 1 → ℤ =>
      avgSymBox N (fun h : Fin p → ℤ =>
        ‖twoStepBoxIntegral S (T l) d z (f l) v₁ h‖ ^ 2)) :=
    avgSymBox_nonneg hN fun _ => avgSymBox_nonneg hN fun _ => sq_nonneg _
  have hexp : (2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(R : ℤ)) * ((1 : ℝ) / 2) := by
    have h1 : (-((R + 1 : ℕ) : ℤ)) = -(R : ℤ) + (-1 : ℤ) := by omega
    rw [h1, zpow_add₀ (by norm_num)]; norm_num
  rw [← Real.sqrt_sq hnonneg_lhs]
  calc Real.sqrt ((∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ) ^ 2)
      ≤ Real.sqrt (4 * (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
          avgSymBox N (fun h : Fin p → ℤ =>
            ‖twoStepBoxIntegral S (T l) d z (f l) v₁ h‖ ^ 2))) ^
          ((2 : ℝ) ^ (-(R : ℤ)))) := Real.sqrt_le_sqrt hsq_le
    _ = 2 *
        (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
          avgSymBox N (fun h : Fin p → ℤ =>
            ‖twoStepBoxIntegral S (T l) d z (f l) v₁ h‖ ^ 2))) ^
          ((2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ))) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, ← Real.rpow_mul hnonneg_avg, ← hexp]

/-! ## Section 5: Proof of Theorem 3 (`thm_2step`) -/

lemma orderedBitProd_eq_one_of_zero {G : Type*} [Group G] {n : ℕ} (hn : n = 0)
    (d : Fin n → G) (τ : Fin n → Bool) :
    orderedBitProd d τ = 1 := by
  subst hn; rfl

lemma orderedBitProd_mem {G : Type*} [Group G] (H : Subgroup G) {n : ℕ}
    (d : Fin n → G) (hd : ∀ i, d i ∈ H) (τ : Fin n → Bool) :
    orderedBitProd d τ ∈ H := by
  induction n with
  | zero =>
    change (1 : G) ∈ H
    exact H.one_mem
  | succ n ih =>
    rw [orderedBitProd_succ]
    refine H.mul_mem (ih (fun i => d i.castSucc) (fun i => hd i.castSucc) _) ?_
    split_ifs
    · exact hd _
    · exact H.one_mem

/-- Root trace accessor returning `SymPoly T s` (eliminating `0 + s` vs `s`). -/
def q0RootAt {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k : ℕ} {l : Fin k} {T : Fin k → G} {m₀ : Fin k}
    {q0 : SymPoly T 0} {others : List (OtherTerm T 0)}
    (tr : Stage1Trace hG l T 0 m₀ q0 others) (s : ℕ) (hs : s ≤ tr.numSteps) :
    SymPoly T s :=
  (Nat.zero_add s) ▸ tr.q0AtNat s hs

lemma q0RootAt_u_z2 {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k : ℕ} {l : Fin k} {T : Fin k → G} {m₀ : Fin k}
    {q0 : SymPoly T 0} {others : List (OtherTerm T 0)}
    (tr : Stage1Trace hG l T 0 m₀ q0 others) (s : ℕ) (hs : s ≤ tr.numSteps) :
    (q0RootAt tr s hs).u = T l * (T (tr.slotAtNat s))⁻¹ ∧
      (q0RootAt tr s hs).z2 = (⁅T l, T (tr.slotAtNat s)⁆)⁻¹ := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) (p : SymPoly T a),
      (hab ▸ p).u = p.u ∧ (hab ▸ p).z2 = p.z2 := by
    intro a b hab p; subst hab; exact ⟨rfl, rfl⟩
  rcases hcast (Nat.zero_add s) (tr.q0AtNat s hs) with ⟨hu, hz2⟩
  rcases tr.q0AtNat_u_z2 s hs with ⟨hu0, hz20⟩
  exact ⟨hu.trans hu0, hz2.trans hz20⟩

lemma shiftConstPart_q0RootAt_zero_add {G : Type*} [Group G] {hG : IsNilpotentOfStep 2 G}
    {k p : ℕ} {l : Fin k} {T : Fin k → G} {m₀ : Fin k}
    {q0 : SymPoly T 0} {others : List (OtherTerm T 0)}
    (tr : Stage1Trace hG l T 0 m₀ q0 others)
    (u : ℕ) (hu : u ≤ tr.numSteps) (hp : 0 + u < p) (h : Fin p → ℤ) :
    shiftConstPart (q0RootAt tr (0 + u) (by omega))
        (fun i : Fin (0 + u) => h ⟨i.1, Nat.lt_trans i.2 hp⟩)
        (h ⟨0 + u, hp⟩) =
      shiftConstPart (tr.q0AtNat u hu)
        (fun i : Fin (0 + u) => h ⟨i.1, Nat.lt_trans i.2 hp⟩)
        (h ⟨0 + u, hp⟩) := by
  have hcast : ∀ {a b c : ℕ} (hab : a = b) (hbc : b = c)
      (qp : SymPoly T a) (qp' : SymPoly T b)
      (heq : hab ▸ qp = qp')
      (hc : Fin c → ℤ) (x : ℤ),
      shiftConstPart (hbc ▸ qp') hc x =
        shiftConstPart ((hab.trans hbc) ▸ qp) hc x := by
    intro a b c hab hbc qp qp' heq hc x
    subst hab; subst hbc; subst heq; rfl
  have h1 : q0RootAt tr (0 + u) (by omega) =
      (Nat.zero_add u).symm ▸ q0RootAt tr u hu := by
    have hgen : ∀ {x y : ℕ} (hxy : x = y) (hx : x ≤ tr.numSteps) (hy : y ≤ tr.numSteps),
        q0RootAt tr x hx = hxy ▸ q0RootAt tr y hy := by
      intro x y hxy hx hy; subst hxy; rfl
    exact hgen (Nat.zero_add u) _ hu
  rw [h1]
  unfold q0RootAt
  have h2 := hcast (Nat.zero_add u) (Nat.zero_add u).symm (tr.q0AtNat u hu)
    ((Nat.zero_add u) ▸ tr.q0AtNat u hu) rfl
    (fun i : Fin (0 + u) => h ⟨i.1, Nat.lt_trans i.2 hp⟩) (h ⟨0 + u, hp⟩)
  simpa using h2

/-- Theorem 3: For a `2`-step nilpotent group `G`, `k ≥ 2`, pairwise distinct `T_1, ..., T_k ∈ G`,
and target slot `l` with `T_l ≠ 1`, there exist `(k, T, l)`-dependent integers `M₁, t₀, L, R`
(`R ≥ 1`) and explicit box-direction maps `d_t` (into `C_G(T_l)`) and `z_j` (into `Z(G)`)
satisfying structure/non-degeneracy (i) and the `s`-independent Gowers `U^{s+1}` and uniformly
weighted `L²` bounds (ii) for every measure-preserving left `G`-system. -/
lemma evalOtherList_init_eq {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G) (S : MPSystem G X μ)
    {k q : ℕ} (T : Fin k → G) (f : Fin k → X → ℂ) (m₀ : Fin k)
    (remSlots : Finset (Fin k)) (v : Fin q → ℤ) (n : ℤ) (y : X) :
    evalOtherList S T f v
        (remSlots.toList.map (fun m => (⟨m, 0, SymPoly.initPair hG T m m₀⟩ : OtherTerm T 0)))
        Fin.elim0 n y =
      ∏ m ∈ remSlots, cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y) := by
  unfold evalOtherList
  rw [List.map_map]
  have hfn : ((fun β : OtherTerm T 0 => evalOtherTerm S T f v β Fin.elim0 n y) ∘
      (fun m : Fin k => (⟨m, 0, SymPoly.initPair hG T m m₀⟩ : OtherTerm T 0))) =
      (fun m : Fin k => cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y)) := by
    funext m
    dsimp [evalOtherTerm]
    rw [conjPow_zero, SymPoly.initPair_eval]
  rw [hfn]
  let g : Fin k → ℂ := fun m => cubeFunc S (T m) (f m) v (S.act ((T m) ^ n * (T m₀) ^ (-n)) y)
  change (List.map g remSlots.toList).prod = ∏ m ∈ remSlots, g m
  rw [← Multiset.prod_coe]
  have hm : ((List.map g remSlots.toList : List ℂ) : Multiset ℂ) = remSlots.val.map g := by
    rw [← Finset.coe_toList remSlots]; rfl
  rw [hm]; rfl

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
                 ((2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ))))) := by
  classical
  have _ := hTl
  let hasC : Prop := ∃ m : Fin k, m ≠ l ∧ Commute (T l) (T m)
  let hasN : Prop := ∃ m : Fin k, m ≠ l ∧ ¬ Commute (T l) (T m)
  let m_alt : Fin k := if l.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hm_alt_ne : m_alt ≠ l := by
    dsimp [m_alt]
    split_ifs with hl0
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
  let m₀ : Fin k := if hC : hasC then Classical.choose hC else m_alt
  have hm₀_ne : m₀ ≠ l := by
    dsimp [m₀]
    split_ifs with hC
    · exact (Classical.choose_spec hC).1
    · exact hm_alt_ne
  have hm₀_comm : hasC → Commute (T l) (T m₀) := by
    intro hC
    dsimp [m₀]
    simp only [hC, ↓reduceDIte]
    exact (Classical.choose_spec hC).2
  have hquot_ne_one : ∀ {a b : Fin k}, a ≠ b → T a * (T b)⁻¹ ≠ 1 := by
    intro a b hab h1
    have heq : T a = T b := by
      calc T a = (T a * (T b)⁻¹) * T b := by group
        _ = T b := by rw [h1, one_mul]
    exact hab (hT heq)
  let remSlots : Finset (Fin k) := (Finset.univ.erase l).erase m₀
  let q0_init : SymPoly T 0 := SymPoly.initPair hG T l m₀
  let others_init : List (OtherTerm T 0) :=
    remSlots.toList.map (fun m => ⟨m, 0, SymPoly.initPair hG T m m₀⟩)
  have hv₀ : ValidStage1 l T 0 m₀ q0_init others_init := by
    refine ⟨hm₀_ne, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro β hβ
      rcases List.mem_map.mp hβ with ⟨m, hm, rfl⟩
      rw [Finset.mem_toList, Finset.mem_erase, Finset.mem_erase] at hm
      have hu_ne : (SymPoly.initPair hG T m m₀).u ≠ 1 := hquot_ne_one hm.1
      by_contra hlt
      have hw0 : petWeight (SymPoly.initPair hG T m m₀) = 0 :=
        Nat.eq_zero_of_not_pos hlt
      rcases (petWeight_eq_zero_iff _).mp hw0 with ⟨_, _, hall⟩
      have h0 := hall 0
      change 1 * (SymPoly.initPair hG T m m₀).u = 1 at h0
      rw [one_mul] at h0
      exact hu_ne h0
    · intro β hβ
      rcases List.mem_map.mp hβ with ⟨m, hm, rfl⟩
      rw [Finset.mem_toList, Finset.mem_erase, Finset.mem_erase] at hm
      exact hm.2.1
    · intro β hβ
      rcases List.mem_map.mp hβ with ⟨m, _, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩
    · intro _ β hβ _ hz
      rcases List.mem_map.mp hβ with ⟨m, hm, rfl⟩
      rw [Finset.mem_toList, Finset.mem_erase] at hm
      exact hquot_ne_one hm.1 hz.1
    · intro hnc β hβ
      have hnoC : ¬ hasC := fun hC => hnc (hm₀_comm hC)
      rcases List.mem_map.mp hβ with ⟨m, hm, rfl⟩
      rw [Finset.mem_toList, Finset.mem_erase, Finset.mem_erase] at hm
      exact fun hc => hnoC ⟨m, hm.2.1, hc⟩

  generalize htr₀_def : buildStage1Trace hG l T m₀ q0_init others_init hv₀ = tr₀
  clear htr₀_def
  generalize hM₁_def : tr₀.numSteps = M₁
  by_cases hN_ex : hasN
  · -- Branch 2 (`hasN`): two-phase `CC + NN` + Stage 2
    have hFinalN : ¬ Commute (T l) (T (tr₀.slotAtNat tr₀.numSteps)) := by
      rcases hN_ex with ⟨mN, hmN_ne, hmN_nc⟩
      by_cases hm0 : mN = m₀
      · subst hm0
        have h0 : ¬ Commute (T l) (T (tr₀.slotAtNat 0)) := by
          rw [tr₀.slotAtNat_zero]; exact hmN_nc
        exact tr₀.slotAtNat_not_comm_mono (Nat.zero_le _) h0
      · apply tr₀.final_slot_not_comm_of_exists_N mN hmN_nc
        refine ⟨⟨mN, 0, SymPoly.initPair hG T mN m₀⟩, ?_, rfl⟩
        dsimp [others_init]
        refine List.mem_map.mpr ⟨mN, ?_, rfl⟩
        rw [Finset.mem_toList, Finset.mem_erase, Finset.mem_erase]
        exact ⟨hm0, hmN_ne, Finset.mem_univ mN⟩
    have hFinalN_M₁ : ¬ Commute (T l) (T (tr₀.slotAtNat M₁)) := hM₁_def ▸ hFinalN
    have hc_le : tr₀.cPhaseSteps ≤ M₁ := hM₁_def ▸ tr₀.cPhaseSteps_le_numSteps hFinalN
    generalize ht₀_def : tr₀.cPhaseSteps = t₀
    have ht₀_le_M₁ : t₀ ≤ M₁ := ht₀_def ▸ hc_le
    let g_vec : Fin (M₁ + 1) → G := fun i => ⁅T l, T (tr₀.slotAtNat i.1)⁆
    have hg_center : ∀ i, g_vec i ∈ Subgroup.center G :=
      fun _ => comm_mem_center hG _ _
    generalize hmAux_def : 2 * (2 ^ (M₁ - t₀) - 1) = mAux
    let L : ℕ := mAux + 1
    let R : ℕ := M₁ + L + 1
    let p : ℕ := M₁ + 1 + L
    let d_map : Fin t₀ → (Fin p → ℤ) → G := fun t h =>
      shiftConstPart (q0RootAt tr₀ t.1 (by omega))
        (fun i : Fin t.1 => h ⟨i.1, by omega⟩)
        (h ⟨t.1, by omega⟩)
    let b_map : Fin L → Multiplicative (Fin (M₁ + 1) → ℤ) →* G := fun j =>
      centralFormMultHom g_vec hg_center (stage2CoeffAux t₀ M₁ ⟨j.1, by omega⟩)
    let z_map : Fin L → (Fin p → ℤ) → G := fun j h =>
      (b_map j (Multiplicative.ofAdd (fun i : Fin (M₁ + 1) => h ⟨i.1, by omega⟩))) ^
        (h ⟨M₁ + 1 + j.1, by omega⟩)
    have hd_past : ∀ (t : Fin t₀) (h₁ h₂ : Fin p → ℤ),
        (∀ i : Fin p, i.1 ≤ t.1 → h₁ i = h₂ i) → d_map t h₁ = d_map t h₂ := by
      intro t h₁ h₂ hEq
      dsimp [d_map]
      have h1 : (fun i : Fin t.1 => h₁ ⟨i.1, by omega⟩) =
          (fun i : Fin t.1 => h₂ ⟨i.1, by omega⟩) :=
        funext fun i => hEq ⟨i.1, by omega⟩ (Nat.le_of_lt i.2)
      have h2 : h₁ ⟨t.1, by omega⟩ = h₂ ⟨t.1, by omega⟩ := hEq ⟨t.1, by omega⟩ le_rfl
      rw [h1, h2]
    refine ⟨M₁, t₀, L, R, p, by omega, rfl, d_map, z_map, b_map, by omega,
      ?_, ?_, ?_, ?_⟩
    · -- Regime assertions
      refine ⟨?_, ?_, fun hnoN => absurd hN_ex hnoN⟩
      · intro hnoC
        have hnc0 : ¬ Commute (T l) (T m₀) := fun hc => hnoC ⟨m₀, hm₀_ne, hc⟩
        have ht₀0 : t₀ = 0 := ht₀_def.symm.trans (tr₀.cPhaseSteps_eq_zero_of_not_comm hnc0)
        refine ⟨ht₀0, by dsimp [L]; omega, ?_⟩
        intro s v h ω τ ε
        unfold twoStepVertexShift
        let H := Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))
        have h1 : (T l) ^ (bitDot ω v) ∈ H :=
          H.zpow_mem (Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _))) _
        have h2 : orderedBitProd (fun t => d_map t h) τ ∈ H := by
          rw [orderedBitProd_eq_one_of_zero ht₀0]
          exact H.one_mem
        have h3 : orderedBitProd (fun j => z_map j h) ε ∈ H := by
          refine orderedBitProd_mem H _ (fun j => ?_) ε
          apply Subgroup.subset_closure
          apply Set.mem_union_right
          dsimp [z_map, b_map]
          exact Subgroup.zpow_mem _ (evalCentralForm_mem_center g_vec hg_center _ _) _
        exact H.mul_mem (H.mul_mem h1 h2) h3
      · rintro ⟨hC, _⟩
        have hpos : 1 ≤ t₀ := ht₀_def ▸ tr₀.cPhaseSteps_pos_of_comm hFinalN (hm₀_comm hC)
        exact ⟨hpos, ht₀_le_M₁, by dsimp [L]; omega⟩
    · -- (i) Structure and non-degeneracy of `d_t`
      intro t
      have ht_lt : t.1 < tr₀.cPhaseSteps := ht₀_def.symm ▸ t.2
      have hcomm_t : Commute (T l) (T (tr₀.slotAtNat t.1)) :=
        (tr₀.comm_iff_lt_cPhaseSteps hFinalN t.1).1 ht_lt
      rcases q0RootAt_u_z2 tr₀ t.1 (by omega) with ⟨hqu, hqz2⟩
      have hprops := shiftConstPart_properties hG T l (tr₀.slotAtNat t.1)
        (tr₀.slotAtNat_ne_l t.1) hcomm_t (q0RootAt tr₀ t.1 (by omega)) hqu hqz2
        (by omega : t.1 < p)
      exact ⟨hprops.1, hd_past t, tr₀.slotAtNat t.1, hprops.2.1, hprops.2.2.1,
        hprops.2.2.2.1, hprops.2.2.2.2.1, hprops.2.2.2.2.2.1, hprops.2.2.2.2.2.2⟩
    · -- (i) Structure and non-degeneracy of `z_j` and `b_j`
      intro j
      have hb_center : ∀ u, b_map j u ∈ Subgroup.center G := by
        intro u
        dsimp [b_map]
        change evalCentralForm g_vec (stage2CoeffAux t₀ M₁ ⟨j.1, _⟩) (Multiplicative.toAdd u) ∈
          Subgroup.center G
        exact evalCentralForm_mem_center g_vec hg_center _ _
      refine ⟨hb_center, fun _ => rfl, fun h => Subgroup.zpow_mem _ (hb_center _) _, ?_⟩
      change (∃ m_star, m_star ≠ l ∧ ¬ Commute (T l) (T m_star) ∧
          ∀ a : ℤ,
            evalCentralForm g_vec (stage2CoeffAux t₀ M₁ ⟨j.1, by omega⟩)
              (Pi.single ⟨M₁, Nat.lt_succ_self M₁⟩ a) = ⁅T l, T m_star⁆ ^ (-a)) ∨
        (∃ (r : Fin (M₁ + 1)) (m_r : Fin k) (sgn : ℤ),
          t₀ ≤ r.1 ∧ r.1 < M₁ ∧ (sgn = 1 ∨ sgn = -1) ∧
          m_r ≠ l ∧ ¬ Commute (T l) (T m_r) ∧
          ∀ a : ℤ,
            evalCentralForm g_vec (stage2CoeffAux t₀ M₁ ⟨j.1, by omega⟩)
              (Pi.single r a) = ⁅T l, T m_r⁆ ^ (sgn * a))
      unfold stage2CoeffAux
      by_cases hj0 : j.1 = 0
      · left
        refine ⟨tr₀.slotAtNat M₁, tr₀.slotAtNat_ne_l M₁, hFinalN_M₁, fun a => ?_⟩
        simp only [hj0, ↓reduceDIte, evalCentralForm_single, singleCoeff, ↓reduceIte, neg_one_mul]
        rfl
      · simp only [hj0, ↓reduceDIte]
        let p_sub := auxPairEquiv (M₁ - t₀) ⟨j.1 - 1, by omega⟩
        cases hp2 : p_sub.1.2
        · left
          refine ⟨tr₀.slotAtNat M₁, tr₀.slotAtNat_ne_l M₁, hFinalN_M₁, fun a => ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, evalCentralForm_single, singleCoeff]
          have hnn0 : nnPartCoeff t₀ M₁ (M₁ - t₀) p_sub.1.1 ⟨M₁, Nat.lt_succ_self M₁⟩ = 0 := by
            dsimp [nnPartCoeff]
            have hn : ¬ (M₁ < t₀ + (M₁ - t₀)) := by omega
            simp only [ht₀_le_M₁, hn, ↓reduceDIte]
          change (g_vec ⟨M₁, Nat.lt_succ_self M₁⟩) ^
              ((-1 - nnPartCoeff t₀ M₁ (M₁ - t₀) p_sub.1.1 ⟨M₁, Nat.lt_succ_self M₁⟩) * a) = _
          rw [hnn0, sub_zero, neg_one_mul]
        · right
          have hex_true : ∃ idx : Fin (M₁ - t₀), p_sub.1.1 idx = true := by
            by_contra hno
            apply p_sub.2
            funext idx
            cases hb : p_sub.1.1 idx
            · rfl
            · exfalso; exact hno ⟨idx, hb⟩
          rcases hex_true with ⟨idx, hidx_true⟩
          let r : Fin (M₁ + 1) := ⟨t₀ + idx.1, by omega⟩
          have hr_nc : ¬ Commute (T l) (T (tr₀.slotAtNat r.1)) :=
            (tr₀.comm_iff_lt_cPhaseSteps hFinalN r.1).2 (by dsimp [r]; omega)
          refine ⟨r, tr₀.slotAtNat r.1, 1, by dsimp [r]; omega, by dsimp [r]; omega,
            Or.inl rfl, tr₀.slotAtNat_ne_l r.1, hr_nc, fun a => ?_⟩
          simp only [↓reduceIte, evalCentralForm_single]
          have hnn_neg1 : nnPartCoeff t₀ M₁ (M₁ - t₀) p_sub.1.1 r = -1 := by
            dsimp [nnPartCoeff, r]
            have ht : t₀ ≤ t₀ + idx.1 := by omega
            have hk1 : t₀ + idx.1 < t₀ + (M₁ - t₀) := by omega
            simp only [ht, hk1, ↓reduceDIte]
            have hidx_eq : (⟨t₀ + idx.1 - t₀, by omega⟩ : Fin (M₁ - t₀)) = idx :=
              Fin.ext (Nat.add_sub_cancel_left t₀ idx.1)
            rw [hidx_eq, hidx_true]
            rfl
          change (g_vec r) ^ ((- nnPartCoeff t₀ M₁ (M₁ - t₀) p_sub.1.1 r) * a) = _
          rw [hnn_neg1, neg_neg]
    · -- (ii) Gowers `U^{s+1}` and weighted `L²` bounds (`hasN`)
      intro X _ μ S f hfm hfb
      have hGow_sys : ∀ (Y : Type _) [MeasurableSpace Y] (ν : Measure Y) (S' : MPSystem G Y ν)
          (f' : Fin k → Y → ℂ),
          (∀ m, Measurable (f' m)) → (∀ m y, ‖f' m y‖ ≤ 1) →
          ∀ (s N : ℕ), 1 ≤ N →
            ∫ y, (gowersNorm (s + 1) N (orbitProd S' T f' y)) ^ (2 ^ (s + 1)) ∂ν ≤
              (2 : ℝ) ^ (s + 2) *
                (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                  avgSymBox N (fun h : Fin p → ℤ =>
                    ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖))) ^
                  ((2 : ℝ) ^ (-(R : ℤ))) := by
        intro Y _ ν S' f' hf'm hf'b s N hN
        have hstep0 := step0_bound S' T f' hf'm hf'b l m₀ hm₀_ne s N hN
        have hexpR : (-(((L + M₁) + 1 : ℕ) : ℤ)) = -(R : ℤ) := by
          dsimp [R]; omega
        rw [← hexpR]
        refine gowers_from_v_bound ν hN (orbitProd S' T f')
          (fun v => ∫ y, ‖((N : ℂ))⁻¹ *
            ∑ n ∈ activeInterval N v,
              cubeFunc S' (T l) (f' l) v (S'.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
                (∏ m ∈ remSlots,
                  cubeFunc S' (T m) (f' m) v (S'.act ((T m) ^ n * (T m₀) ^ (-n)) y))‖ ^ 2 ∂ν)
          (fun v h => ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖)
          (fun _ _ => norm_nonneg _) hstep0 fun v => ?_
        have hwalk := two_phase_walk hG S' hN T l f' hf'm hf'b v t₀ M₁ mAux hmAux_def.symm
          g_vec hg_center d_map hd_past z_map (fun _ _ => rfl)
          (fun h => ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖)
          (fun _ => norm_nonneg _)
          (fun h => norm_integral_ccBoxSigned_eq_boxIntegral S' (T l) d_map z_map (f' l) v h (M₁ - t₀))
          tr₀ M₁ hM₁_def hFinalN (by omega) (Nat.zero_add M₁)
          (fun u _ => by
            dsimp [g_vec]
            have h0u : 0 + u = u := Nat.zero_add u
            rw [h0u])
          (fun u hu htu h => shiftConstPart_q0RootAt_zero_add tr₀ u hu (by omega) h)
          Fin.elim0 (activeInterval_subset v)
        have hlhs_eq :
            ∫ y, ‖((N : ℂ))⁻¹ *
              ∑ n ∈ activeInterval N v,
                cubeFunc S' (T l) (f' l) v (S'.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
                  (∏ m ∈ remSlots,
                    cubeFunc S' (T m) (f' m) v (S'.act ((T m) ^ n * (T m₀) ^ (-n)) y))‖ ^ 2 ∂ν =
            ∫ y, ‖((N : ℂ))⁻¹ *
              ∑ n ∈ activeInterval N v,
                ccBoxSigned S' (dPrefix p d_map (Nat.zero_le t₀) Fin.elim0)
                  (cubeFunc S' (T l) (f' l) v) (S'.act (q0_init.eval n Fin.elim0) y) *
                evalOtherList S' T f' v others_init Fin.elim0 n y‖ ^ 2 ∂ν := by
          congr 1; funext y; congr 2; congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [ccBoxSigned_zero, SymPoly.initPair_eval, evalOtherList_init_eq]
        rw [hlhs_eq]
        refine le_trans hwalk (le_of_eq ?_)
        have hreidx : avgSymBox N (fun u_rem : Fin ((L + 1) + M₁) → ℤ =>
            ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v
              (assembleFullShift (Nat.zero_add M₁) Fin.elim0 u_rem)‖) =
          avgSymBox N (fun h : Fin p → ℤ =>
            ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖) := by
          simp_rw [assembleFullShift_zero]
          exact avgSymBox_reindex_cast (m := (L + 1) + M₁) (n := p) (N := N) (by omega)
            (fun h => ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖)
        rw [hreidx]
      refine ⟨hGow_sys X μ S f hfm hfb, fun w hw N hN => ?_⟩
      let f₂ : Fin k → X × X → ℂ := fun m q => f m q.1 * starRingEnd ℂ (f m q.2)
      have hf₂m : ∀ m, Measurable (f₂ m) := fun m =>
        ((hfm m).comp measurable_fst).mul
          (continuous_star.measurable.comp ((hfm m).comp measurable_snd))
      have hf₂b : ∀ m q, ‖f₂ m q‖ ≤ 1 := fun m q => by
        dsimp [f₂]; rw [norm_mul, RCLike.norm_conj]
        exact mul_le_one_nonneg (norm_nonneg _) (hfb m q.1) (norm_nonneg _) (hfb m q.2)
      exact weighted_L2_from_s0_gowers hN T l d_map z_map μ S f hfm hfb
        (hGow_sys (X × X) (μ.prod μ) (prodMPSystem S S) f₂ hf₂m hf₂b 0 N hN) w hw
  · -- Branch 1 (`¬ hasN`): `CC`-only Stage 1 + 1 final step (`t₀ = M₁ + 1, L = 0, R = M₁ + 1`)
    have hNoN : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) := fun m hm =>
      by_contra fun hnc => hN_ex ⟨m, hm, hnc⟩
    let t₀ : ℕ := M₁ + 1
    let L : ℕ := 0
    let R : ℕ := M₁ + 1
    let p : ℕ := M₁ + 1 + 0
    let d_map : Fin (M₁ + 1) → (Fin p → ℤ) → G := fun t h =>
      shiftConstPart (q0RootAt tr₀ t.1 (by omega))
        (fun i : Fin t.1 => h ⟨i.1, by omega⟩)
        (h ⟨t.1, by omega⟩)
    let z_map : Fin 0 → (Fin p → ℤ) → G := Fin.elim0
    let b_map : Fin 0 → Multiplicative (Fin (M₁ + 1) → ℤ) →* G := Fin.elim0
    have hd_past : ∀ (t : Fin (M₁ + 1)) (h₁ h₂ : Fin p → ℤ),
        (∀ i : Fin p, i.1 ≤ t.1 → h₁ i = h₂ i) → d_map t h₁ = d_map t h₂ := by
      intro t h₁ h₂ hEq
      dsimp [d_map]
      have h1 : (fun i : Fin t.1 => h₁ ⟨i.1, by omega⟩) =
          (fun i : Fin t.1 => h₂ ⟨i.1, by omega⟩) :=
        funext fun i => hEq ⟨i.1, by omega⟩ (Nat.le_of_lt i.2)
      have h2 : h₁ ⟨t.1, by omega⟩ = h₂ ⟨t.1, by omega⟩ := hEq ⟨t.1, by omega⟩ le_rfl
      rw [h1, h2]
    refine ⟨M₁, t₀, L, R, p, le_rfl, rfl, d_map, z_map, b_map, by omega,
      ?_, ?_, fun j => Fin.elim0 j, ?_⟩
    · refine ⟨fun hnoC => absurd ⟨m_alt, hm_alt_ne, hNoN m_alt hm_alt_ne⟩ hnoC,
        fun hCN => absurd hCN.2 hN_ex,
        fun _ => ⟨rfl, rfl⟩⟩
    · intro t
      have hcomm_t : Commute (T l) (T (tr₀.slotAtNat t.1)) :=
        hNoN (tr₀.slotAtNat t.1) (tr₀.slotAtNat_ne_l t.1)
      rcases q0RootAt_u_z2 tr₀ t.1 (by omega) with ⟨hqu, hqz2⟩
      have hprops := shiftConstPart_properties hG T l (tr₀.slotAtNat t.1)
        (tr₀.slotAtNat_ne_l t.1) hcomm_t (q0RootAt tr₀ t.1 (by omega)) hqu hqz2
        (by omega : t.1 < p)
      exact ⟨hprops.1, hd_past t, tr₀.slotAtNat t.1, hprops.2.1, hprops.2.2.1,
        hprops.2.2.2.1, hprops.2.2.2.2.1, hprops.2.2.2.2.2.1, hprops.2.2.2.2.2.2⟩
    · intro X _ μ S f hfm hfb
      have hGow_sys : ∀ (Y : Type _) [MeasurableSpace Y] (ν : Measure Y) (S' : MPSystem G Y ν)
          (f' : Fin k → Y → ℂ),
          (∀ m, Measurable (f' m)) → (∀ m y, ‖f' m y‖ ≤ 1) →
          ∀ (s N : ℕ), 1 ≤ N →
            ∫ y, (gowersNorm (s + 1) N (orbitProd S' T f' y)) ^ (2 ^ (s + 1)) ∂ν ≤
              (2 : ℝ) ^ (s + 2) *
                (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                  avgSymBox N (fun h : Fin p → ℤ =>
                    ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖))) ^
                  ((2 : ℝ) ^ (-(R : ℤ))) := by
        intro Y _ ν S' f' hf'm hf'b s N hN
        have hstep0 := step0_bound S' T f' hf'm hf'b l m₀ hm₀_ne s N hN
        refine gowers_from_v_bound ν hN (orbitProd S' T f')
          (fun v => ∫ y, ‖((N : ℂ))⁻¹ *
            ∑ n ∈ activeInterval N v,
              cubeFunc S' (T l) (f' l) v (S'.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
                (∏ m ∈ remSlots,
                  cubeFunc S' (T m) (f' m) v (S'.act ((T m) ^ n * (T m₀) ^ (-n)) y))‖ ^ 2 ∂ν)
          (fun v h => ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖)
          (fun _ _ => norm_nonneg _) hstep0 fun v => ?_
        have hwalk := cc_only_walk hG S' hN T l hNoN f' hf'm hf'b v M₁ d_map hd_past
          (fun h => ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖)
          (fun _ => norm_nonneg _)
          (fun h => by
            have hcc0 : ∀ w : Y,
                ccBoxSigned S' (fun idx : Fin (M₁ + 1) => d_map idx h)
                  (cubeFunc S' (T l) (f' l) v) w =
                ccBoxSigned S' (fun j : Fin 0 => z_map j h)
                  (fun y => conjPow 0 (ccBoxSigned S' (fun idx : Fin (M₁ + 1) => d_map idx h)
                    (cubeFunc S' (T l) (f' l) v) y)) w := by
              intro w
              rw [ccBoxSigned_zero, conjPow_zero]
            have hfn_cc0 : (fun w : Y => ccBoxSigned S' (fun idx : Fin (M₁ + 1) => d_map idx h)
                (cubeFunc S' (T l) (f' l) v) w) =
              (fun w : Y => ccBoxSigned S' (fun j : Fin 0 => z_map j h)
                (fun y => conjPow 0 (ccBoxSigned S' (fun idx : Fin (M₁ + 1) => d_map idx h)
                  (cubeFunc S' (T l) (f' l) v) y)) w) := funext hcc0
            rw [congrArg (fun g : Y → ℂ => ‖∫ z, g z ∂ν‖) hfn_cc0]
            exact norm_integral_ccBoxSigned_eq_boxIntegral S' (T l) d_map z_map (f' l) v h 0)
          tr₀ M₁ hM₁_def (Nat.zero_add M₁)
          (fun u hu htu h => shiftConstPart_q0RootAt_zero_add tr₀ u hu htu h)
          Fin.elim0 (activeInterval_subset v)
        have hlhs_eq :
            ∫ y, ‖((N : ℂ))⁻¹ *
              ∑ n ∈ activeInterval N v,
                cubeFunc S' (T l) (f' l) v (S'.act ((T l) ^ n * (T m₀) ^ (-n)) y) *
                  (∏ m ∈ remSlots,
                    cubeFunc S' (T m) (f' m) v (S'.act ((T m) ^ n * (T m₀) ^ (-n)) y))‖ ^ 2 ∂ν =
            ∫ y, ‖((N : ℂ))⁻¹ *
              ∑ n ∈ activeInterval N v,
                ccBoxSigned S' (dPrefix (M₁ + 1) d_map (Nat.zero_le (M₁ + 1)) Fin.elim0)
                  (cubeFunc S' (T l) (f' l) v) (S'.act (q0_init.eval n Fin.elim0) y) *
                evalOtherList S' T f' v others_init Fin.elim0 n y‖ ^ 2 ∂ν := by
          congr 1; funext y; congr 2; congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [ccBoxSigned_zero, SymPoly.initPair_eval, evalOtherList_init_eq]
        rw [hlhs_eq]
        refine le_trans hwalk (le_of_eq ?_)
        have hreidx : avgSymBox N (fun u_rem : Fin ((0 + 1) + M₁) → ℤ =>
            ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v
              (assembleFullShift (L := 0) (Nat.zero_add M₁) Fin.elim0 u_rem)‖) =
          avgSymBox N (fun h : Fin p → ℤ =>
            ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖) := by
          simp_rw [assembleFullShift_zero]
          exact avgSymBox_reindex_cast (m := (0 + 1) + M₁) (n := p) (N := N) (by omega)
            (fun h => ‖twoStepBoxIntegral S' (T l) d_map z_map (f' l) v h‖)
        rw [hreidx]
      refine ⟨hGow_sys X μ S f hfm hfb, fun w hw N hN => ?_⟩
      let f₂ : Fin k → X × X → ℂ := fun m q => f m q.1 * starRingEnd ℂ (f m q.2)
      have hf₂m : ∀ m, Measurable (f₂ m) := fun m =>
        ((hfm m).comp measurable_fst).mul
          (continuous_star.measurable.comp ((hfm m).comp measurable_snd))
      have hf₂b : ∀ m q, ‖f₂ m q‖ ≤ 1 := fun m q => by
        dsimp [f₂]; rw [norm_mul, RCLike.norm_conj]
        exact mul_le_one_nonneg (norm_nonneg _) (hfb m q.1) (norm_nonneg _) (hfb m q.2)
      exact weighted_L2_from_s0_gowers hN T l d_map z_map μ S f hfm hfb
        (hGow_sys (X × X) (μ.prod μ) (prodMPSystem S S) f₂ hf₂m hf₂b 0 N hN) w hw

end NilpotentGowers.Proofs.TwoStepPET
