-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NilpotentGowers.Defs
import NilpotentGowers.Proofs.SmallVal

@[expose] public section
noncomputable section

open scoped BigOperators commutatorElement

namespace NilpotentGowers.Proofs

/-! ## Section 1: `orderedBitProd`, lower central series, and Three Subgroups Lemma -/

lemma orderedBitProd_true_eq_list_prod {G : Type*} [Group G] :
    ∀ {n : ℕ} (f : Fin n → G),
      orderedBitProd f (fun _ => true) = (List.ofFn f).prod
  | 0, _ => by simp [orderedBitProd]
  | n + 1, f => by
    simp only [orderedBitProd, ↓reduceIte]
    rw [orderedBitProd_true_eq_list_prod, List.ofFn_succ', List.prod_concat]
    rfl

lemma orderedBitProd_true_congr {G : Type*} [Group G] {n : ℕ} {f g : Fin n → G}
    (h : ∀ i, f i = g i) :
    orderedBitProd f (fun _ => true) = orderedBitProd g (fun _ => true) := by
  have : f = g := funext h
  rw [this]

lemma orderedBitProd_true_one {G : Type*} [Group G] :
    ∀ (n : ℕ), orderedBitProd (fun _ : Fin n => (1 : G)) (fun _ => true) = 1
  | 0 => rfl
  | n + 1 => by
    simp only [orderedBitProd, ↓reduceIte, mul_one]
    exact orderedBitProd_true_one n

lemma map_orderedBitProd_true {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    ∀ {n : ℕ} (f : Fin n → G),
      φ (orderedBitProd f (fun _ => true)) = orderedBitProd (fun i => φ (f i)) (fun _ => true)
  | 0, _ => map_one φ
  | n + 1, f => by
    simp only [orderedBitProd, ↓reduceIte, map_mul]
    rw [map_orderedBitProd_true φ]

lemma orderedBitProd_true_mem {G : Type*} [Group G] (K : Subgroup G) :
    ∀ {n : ℕ} {f : Fin n → G}, (∀ i, f i ∈ K) → orderedBitProd f (fun _ => true) ∈ K
  | 0, _, _ => K.one_mem
  | n + 1, f, hf => by
    simp only [orderedBitProd, ↓reduceIte]
    exact K.mul_mem (orderedBitProd_true_mem K (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)

lemma orderedBitProd_true_append {G : Type*} [Group G] {m n : ℕ}
    (f : Fin m → G) (g : Fin n → G) :
    orderedBitProd (Fin.append f g) (fun _ => true) =
      orderedBitProd f (fun _ => true) * orderedBitProd g (fun _ => true) := by
  rw [orderedBitProd_true_eq_list_prod, orderedBitProd_true_eq_list_prod,
    orderedBitProd_true_eq_list_prod, List.ofFn_fin_append, List.prod_append]

lemma orderedBitProd_true_finAdd {G : Type*} [Group G] {m n : ℕ} (f : Fin (m + n) → G) :
    orderedBitProd f (fun _ => true) =
      orderedBitProd (fun i : Fin m => f (Fin.castAdd n i)) (fun _ => true) *
      orderedBitProd (fun j : Fin n => f (Fin.natAdd m j)) (fun _ => true) := by
  have heq : f = Fin.append (fun i : Fin m => f (Fin.castAdd n i))
      (fun j : Fin n => f (Fin.natAdd m j)) := by
    funext x
    refine Fin.addCases ?_ ?_ x
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]
  conv_lhs => rw [heq]
  exact orderedBitProd_true_append _ _

lemma orderedBitProd_true_inv {G : Type*} [Group G] {n : ℕ} (f : Fin n → G) :
    (orderedBitProd f (fun _ => true))⁻¹ =
      orderedBitProd (fun i : Fin n => (f i.rev)⁻¹) (fun _ => true) := by
  rw [orderedBitProd_true_eq_list_prod, orderedBitProd_true_eq_list_prod,
    List.prod_inv_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.length_map, List.length_ofFn,
      List.getElem_map, List.getElem_ofFn, Fin.rev]
    congr 2
    ext
    dsimp only
    omega

lemma subgroup_fg_iff_finset {G : Type*} [Group G] (H : Subgroup G) :
    H.FG ↔ ∃ S : Finset G, Subgroup.closure (S : Set G) = H := by
  classical
  rw [Subgroup.fg_iff]
  constructor
  · rintro ⟨S, hS, hfin⟩
    exact ⟨hfin.toFinset, by simpa using hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨(S : Set G), hS, S.finite_toSet⟩

lemma mk'_eq_one_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (x : G) :
    QuotientGroup.mk' N x = 1 ↔ x ∈ N :=
  QuotientGroup.eq_one_iff x

lemma isOfFinOrder_one' {G : Type*} [Group G] : IsOfFinOrder (1 : G) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩

lemma isOfFinOrder_map {G H : Type*} [Group G] [Group H] (f : G →* H) {x : G}
    (hx : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  rcases isOfFinOrder_iff_pow_eq_one.mp hx with ⟨m, hm, hxm⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, hxm, map_one]⟩

lemma lowerCentralSeries_normal {G : Type*} [Group G] :
    ∀ k : ℕ, (Subgroup.lowerCentralSeries (⊤ : Subgroup G) k).Normal
  | 0 => by rw [Subgroup.lowerCentralSeries_zero]; infer_instance
  | k + 1 => by
    rw [Subgroup.lowerCentralSeries_succ]
    have := lowerCentralSeries_normal (G := G) k
    infer_instance

lemma map_lowerCentralSeries_of_surjective {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) :
    ∀ k : ℕ, (Subgroup.lowerCentralSeries (⊤ : Subgroup G) k).map f =
      Subgroup.lowerCentralSeries (⊤ : Subgroup Q) k
  | 0 => by
    rw [Subgroup.lowerCentralSeries_zero, Subgroup.lowerCentralSeries_zero,
      Subgroup.map_top_of_surjective f hf]
  | k + 1 => by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.map_commutator, map_lowerCentralSeries_of_surjective f hf k,
      Subgroup.map_top_of_surjective f hf]

lemma isNilpotentOfStep_of_surjective {c : ℕ} {G Q : Type*} [Group G] [Group Q]
    (hG : IsNilpotentOfStep c G) (f : G →* Q) (hf : Function.Surjective f) :
    IsNilpotentOfStep c Q := by
  refine ⟨hG.1, ?_⟩
  rw [← map_lowerCentralSeries_of_surjective f hf c, hG.2, Subgroup.map_bot]

lemma isNilpotentOfStep_subgroup {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G) (H : Subgroup G) :
    IsNilpotentOfStep c H := by
  refine ⟨hG.1, ?_⟩
  have hmap : ∀ k, (Subgroup.lowerCentralSeries (⊤ : Subgroup H) k).map H.subtype ≤
      Subgroup.lowerCentralSeries (⊤ : Subgroup G) k := by
    intro k
    induction k with
    | zero => simp [Subgroup.lowerCentralSeries_zero]
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
        Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih le_top
  have hbot : (Subgroup.lowerCentralSeries (⊤ : Subgroup H) c).map H.subtype = ⊥ :=
    le_bot_iff.mp (hG.2 ▸ hmap c)
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have hx' : H.subtype x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_map_of_mem H.subtype hx
  rw [Subgroup.mem_bot] at hx'
  exact Subtype.ext hx'

/-- Three-subgroups grading of the lower central series: `[LCS a, LCS b] ≤ LCS (a + b + 1)`. -/
lemma commutator_lowerCentralSeries_le {G : Type*} [Group G] :
    ∀ (b a : ℕ),
      ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup G) a,
        Subgroup.lowerCentralSeries (⊤ : Subgroup G) b⁆ ≤
      Subgroup.lowerCentralSeries (⊤ : Subgroup G) (a + b + 1)
  | 0, a => by
    rw [Subgroup.lowerCentralSeries_zero, add_zero, Subgroup.lowerCentralSeries_succ]
  | b + 1, a => by
    let N := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (a + (b + 1) + 1)
    have : N.Normal := lowerCentralSeries_normal _
    let π := QuotientGroup.mk' N
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
    suffices hq : (⁅Subgroup.lowerCentralSeries (⊤ : Subgroup G) a,
        Subgroup.lowerCentralSeries (⊤ : Subgroup G) (b + 1)⁆).map π = ⊥ by
      intro x hx
      have hx' : π x ∈ (⊥ : Subgroup (G ⧸ N)) := hq ▸ Subgroup.mem_map_of_mem π hx
      rw [Subgroup.mem_bot] at hx'
      exact (mk'_eq_one_iff N x).mp hx'
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator, Subgroup.map_commutator,
      map_lowerCentralSeries_of_surjective π hsurj a,
      map_lowerCentralSeries_of_surjective π hsurj b,
      Subgroup.map_top_of_surjective π hsurj]
    have hbot : Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ N)) (a + b + 2) = ⊥ := by
      rw [← map_lowerCentralSeries_of_surjective π hsurj (a + b + 2)]
      rw [Subgroup.eq_bot_iff_forall]
      rintro y ⟨x, hx, rfl⟩
      have heq : a + (b + 1) + 1 = a + b + 2 := by omega
      apply (mk'_eq_one_iff N x).mpr
      show x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (a + (b + 1) + 1)
      exact heq.symm ▸ hx
    rw [Subgroup.commutator_comm]
    refine Subgroup.commutator_commutator_eq_bot_of_rotate ?_ ?_
    · rw [Subgroup.commutator_comm (⊤ : Subgroup (G ⧸ N)),
        ← Subgroup.lowerCentralSeries_succ]
      have ih1 := commutator_lowerCentralSeries_le (G := G ⧸ N) b (a + 1)
      have heq : a + 1 + b + 1 = a + b + 2 := by omega
      rw [heq, hbot] at ih1
      exact le_bot_iff.mp ih1
    · have ih2 := commutator_lowerCentralSeries_le (G := G ⧸ N) b a
      have hle : ⁅⁅Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ N)) a,
          Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ N)) b⁆, ⊤⁆ ≤
          Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ N)) (a + b + 2) := by
        have hstep : ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ N)) (a + b + 1), ⊤⁆ =
            Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ N)) (a + b + 2) :=
          (Subgroup.lowerCentralSeries_succ (⊤ : Subgroup (G ⧸ N)) (a + b + 1)).symm
        rw [← hstep]
        exact Subgroup.commutator_mono ih2 le_rfl
      rw [hbot] at hle
      exact le_bot_iff.mp hle

/-! ## Section 2: Every subgroup of an f.g. nilpotent group is f.g.; torsion is finite normal -/

/-- Every subgroup of a finitely generated abelian group is finitely generated. -/
lemma fg_abelian_subgroup_fg {G : Type*} [Group G]
    (hcomm : ∀ a b : G, Commute a b) (hfg : (⊤ : Subgroup G).FG) (H : Subgroup G) :
    H.FG := by
  classical
  let : CommGroup G := { ‹Group G› with mul_comm := fun a b => (hcomm a b).eq }
  rcases (subgroup_fg_iff_finset ⊤).mp hfg with ⟨S, hS⟩
  have hspan_top : Submodule.span ℤ (Additive.ofMul '' (S : Set G)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : Additive.toMul x ∈ Subgroup.closure (S : Set G) := by
      rw [hS]; trivial
    refine Subgroup.closure_induction
      (p := fun g _ => Additive.ofMul g ∈ Submodule.span ℤ (Additive.ofMul '' (S : Set G)))
      (fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩)
      (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun a _ ha => Submodule.neg_mem _ ha)
      hx
  have hfin : Module.Finite ℤ (Additive G) :=
    Module.Finite.of_fg_top ⟨S.image Additive.ofMul, by simpa [Finset.coe_image] using hspan_top⟩
  have : IsNoetherian ℤ (Additive G) := isNoetherian_of_isNoetherianRing_of_finite ℤ (Additive G)
  let M : Submodule ℤ (Additive G) := AddSubgroup.toIntSubmodule H.toAddSubgroup
  rcases IsNoetherian.noetherian M with ⟨T, hT⟩
  rw [subgroup_fg_iff_finset]
  refine ⟨T.image Additive.toMul, le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le]
    rintro g hg
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨t, ht, rfl⟩
    have htM : t ∈ M := by rw [← hT]; exact Submodule.subset_span ht
    exact htM
  · intro g hg
    have hgM : Additive.ofMul g ∈ Submodule.span ℤ (T : Set (Additive G)) := by
      rw [hT]; exact hg
    refine Submodule.span_induction
      (p := fun a _ => Additive.toMul a ∈ Subgroup.closure ((T.image Additive.toMul : Finset G) : Set G))
      (fun a ha => Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
      (Subgroup.one_mem _)
      (fun a b _ _ ha hb => Subgroup.mul_mem _ ha hb)
      (fun r a _ ha => by
        change (Additive.toMul a) ^ r ∈ _
        exact Subgroup.zpow_mem _ ha r)
      hgM

/-- A finitely generated abelian group generated by torsion elements is finite. -/
lemma finite_abelian_of_fg_torsion {G : Type*} [Group G]
    (hcomm : ∀ a b : G, Commute a b) (T : Finset G)
    (hgen : Subgroup.closure (T : Set G) = ⊤) (htor : ∀ t ∈ T, IsOfFinOrder t) :
    Finite G := by
  classical
  let : CommGroup G := { ‹Group G› with mul_comm := fun a b => (hcomm a b).eq }
  have hord_pos : ∀ t : T, 0 < orderOf t.1 := fun t => (htor t.1 t.2).orderOf_pos
  let : ∀ t : T, NeZero (orderOf t.1) := fun t => ⟨(hord_pos t).ne'⟩
  let f : (∀ t : T, ZMod (orderOf t.1)) → G := fun k => ∏ t : T, t.1 ^ (ZMod.val (k t))
  have hsurj : Function.Surjective f := by
    let R : Set G := Set.range f
    have hmul : ∀ {a b : G}, a ∈ R → b ∈ R → a * b ∈ R := by
      rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
      refine ⟨k₁ + k₂, ?_⟩
      simp only [f, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [← pow_add, Pi.add_apply]
      have hmod : (ZMod.val (k₁ t + k₂ t)) ≡ ZMod.val (k₁ t) + ZMod.val (k₂ t) [MOD orderOf t.1] := by
        rw [Nat.ModEq, ← ZMod.val_natCast, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact pow_eq_pow_iff_modEq.mpr hmod
    have hone : (1 : G) ∈ R := ⟨0, by simp [f]⟩
    have hinv : ∀ {a : G}, a ∈ R → a⁻¹ ∈ R := by
      rintro _ ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      have hmul1 : f (-k) * f k = 1 := by
        simp only [f, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun t _ => ?_
        rw [← pow_add, Pi.neg_apply]
        have hmod : ZMod.val (-k t) + ZMod.val (k t) ≡ 0 [MOD orderOf t.1] := by
          rw [Nat.ModEq, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, neg_add_cancel, ZMod.val_zero, Nat.zero_mod]
        simpa using pow_eq_pow_iff_modEq.mpr hmod
      exact eq_inv_of_mul_eq_one_left hmul1
    let H : Subgroup G :=
      { carrier := R, mul_mem' := hmul, one_mem' := hone, inv_mem' := hinv }
    have hTH : (T : Set G) ⊆ (H : Set G) := by
      intro t ht
      show t ∈ R
      refine ⟨Pi.single (⟨t, ht⟩ : T) (1 : ZMod (orderOf t)), ?_⟩
      simp only [f]
      rw [Finset.prod_eq_single (⟨t, ht⟩ : T)]
      · simp only [Pi.single_eq_same]
        by_cases h1 : orderOf t = 1
        · rw [orderOf_eq_one_iff.mp h1, one_pow]
        · have hord_gt : 1 < orderOf t := by
            have := hord_pos ⟨t, ht⟩; dsimp only at this; omega
          have : Fact (1 < orderOf t) := ⟨hord_gt⟩
          rw [ZMod.val_one, pow_one]
      · intro s _ hs
        simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htop : H = ⊤ := eq_top_iff.mpr (by rw [← hgen, Subgroup.closure_le]; exact hTH)
    intro g
    have hg : g ∈ H := by rw [htop]; trivial
    exact hg
  exact Finite.of_surjective f hsurj

/-- Bilinear commutator generation: if `N = ⁅U, ⊤⁆ ≤ Z(G)` with `N ≤ U`, `U` generated by `S_U ∪ N`,
and `G` generated by `S_G`, then `N` is generated by `{⁅u, s⁆ | u ∈ S_U, s ∈ S_G}`, and
`⁅u, g^n⁆ = ⁅u, g⁆^n` for `u ∈ U`. -/
lemma commutator_central_closure {G : Type*} [Group G] [DecidableEq G] {U N : Subgroup G}
    (hUN : ⁅U, (⊤ : Subgroup G)⁆ = N) (hNZ : N ≤ Subgroup.center G) (hNU : N ≤ U)
    (S_U S_G : Finset G) (hSU_sub : (S_U : Set G) ⊆ U)
    (hSU_gen : ∀ u ∈ U, u ∈ Subgroup.closure ((S_U : Set G) ∪ (N : Set G)))
    (hSG_gen : Subgroup.closure (S_G : Set G) = ⊤) :
    N = Subgroup.closure (((S_U ×ˢ S_G).image (fun p => ⁅p.1, p.2⁆) : Finset G) : Set G) ∧
    ∀ u ∈ U, ∀ (g : G) (n : ℕ), ⁅u, g ^ n⁆ = ⁅u, g⁆ ^ n := by
  let K := Subgroup.closure (((S_U ×ˢ S_G).image (fun p => ⁅p.1, p.2⁆) : Finset G) : Set G)
  have hcomm_mem : ∀ u ∈ U, ∀ g : G, ⁅u, g⁆ ∈ N := fun u hu g =>
    hUN ▸ Subgroup.commutator_mem_commutator hu (Subgroup.mem_top g)
  have hcomm_mul_right : ∀ u ∈ U, ∀ g₁ g₂ : G, ⁅u, g₁ * g₂⁆ = ⁅u, g₁⁆ * ⁅u, g₂⁆ := by
    intro u hu g₁ g₂
    have hz : ⁅u, g₂⁆ ∈ Subgroup.center G := hNZ (hcomm_mem u hu g₂)
    have hconj : g₁ * ⁅u, g₂⁆ * g₁⁻¹ = ⁅u, g₂⁆ := by
      rw [Subgroup.mem_center_iff.mp hz g₁, mul_inv_cancel_right]
    calc ⁅u, g₁ * g₂⁆ = u * g₁ * g₂ * u⁻¹ * g₂⁻¹ * g₁⁻¹ := by
            simp [commutatorElement_def, mul_assoc]
      _ = (u * g₁ * u⁻¹ * g₁⁻¹) * (g₁ * (u * g₂ * u⁻¹ * g₂⁻¹) * g₁⁻¹) := by group
      _ = ⁅u, g₁⁆ * (g₁ * ⁅u, g₂⁆ * g₁⁻¹) := by simp [commutatorElement_def]
      _ = ⁅u, g₁⁆ * ⁅u, g₂⁆ := by rw [hconj]
  have hcomm_mul_left : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ g : G, ⁅u₁ * u₂, g⁆ = ⁅u₁, g⁆ * ⁅u₂, g⁆ := by
    intro u₁ hu₁ u₂ hu₂ g
    have hz : ⁅u₂, g⁆ ∈ Subgroup.center G := hNZ (hcomm_mem u₂ hu₂ g)
    have hconj : u₁ * ⁅u₂, g⁆ * u₁⁻¹ = ⁅u₂, g⁆ := by
      rw [Subgroup.mem_center_iff.mp hz u₁, mul_inv_cancel_right]
    calc ⁅u₁ * u₂, g⁆ = u₁ * u₂ * g * u₂⁻¹ * u₁⁻¹ * g⁻¹ := by
            simp [commutatorElement_def, mul_assoc]
      _ = (u₁ * (u₂ * g * u₂⁻¹ * g⁻¹) * u₁⁻¹) * (u₁ * g * u₁⁻¹ * g⁻¹) := by group
      _ = (u₁ * ⁅u₂, g⁆ * u₁⁻¹) * ⁅u₁, g⁆ := by simp [commutatorElement_def]
      _ = ⁅u₂, g⁆ * ⁅u₁, g⁆ := by rw [hconj]
      _ = ⁅u₁, g⁆ * ⁅u₂, g⁆ := (Subgroup.mem_center_iff.mp hz ⁅u₁, g⁆).symm
  have hpow : ∀ u ∈ U, ∀ (g : G) (n : ℕ), ⁅u, g ^ n⁆ = ⁅u, g⁆ ^ n := by
    intro u hu g n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, hcomm_mul_right u hu, ih]
  have hstep1 : ∀ u ∈ S_U, ∀ g : G, ⁅u, g⁆ ∈ K := by
    intro u hu g
    have huU : u ∈ U := hSU_sub hu
    have hg : g ∈ Subgroup.closure (S_G : Set G) := hSG_gen ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun x _ => ⁅u, x⁆ ∈ K) ?_ ?_ ?_ ?_ hg
    · intro s hs
      exact Subgroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(u, s), Finset.mem_product.mpr ⟨hu, hs⟩, rfl⟩))
    · simp [K.one_mem]
    · intro a b _ _ ha hb
      rw [hcomm_mul_right u huU a b]
      exact K.mul_mem ha hb
    · intro a _ ha
      have h1 : ⁅u, a⁆ * ⁅u, a⁻¹⁆ = 1 := by
        rw [← hcomm_mul_right u huU a a⁻¹, mul_inv_cancel, commutatorElement_one_right]
      rw [eq_inv_of_mul_eq_one_right h1]
      exact K.inv_mem ha
  have hcl_sub : Subgroup.closure ((S_U : Set G) ∪ (N : Set G)) ≤ U := by
    rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hSU_sub hx
    · exact hNU hx
  have hstep2 : ∀ g : G, ∀ u ∈ U, ⁅u, g⁆ ∈ K := by
    intro g u hu
    refine Subgroup.closure_induction
      (p := fun x hx => ⁅x, g⁆ ∈ K) ?_ ?_ ?_ ?_ (hSU_gen u hu)
    · rintro x (hx | hx)
      · exact hstep1 x hx g
      · have hz : x ∈ Subgroup.center G := hNZ hx
        have h1 : ⁅x, g⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr
          ((Subgroup.mem_center_iff.mp hz g).symm)
        rw [h1]; exact K.one_mem
    · simp [K.one_mem]
    · intro a b ha hb iha ihb
      rw [hcomm_mul_left a (hcl_sub ha) b (hcl_sub hb) g]
      exact K.mul_mem iha ihb
    · intro a ha iha
      have haU : a ∈ U := hcl_sub ha
      have h1 : ⁅a, g⁆ * ⁅a⁻¹, g⁆ = 1 := by
        rw [← hcomm_mul_left a haU a⁻¹ (U.inv_mem haU) g, mul_inv_cancel, commutatorElement_one_left]
      rw [eq_inv_of_mul_eq_one_right h1]
      exact K.inv_mem iha
  refine ⟨le_antisymm ?_ ?_, hpow⟩
  · rw [← hUN, Subgroup.commutator_le]
    intro u hu g _
    exact hstep2 g u hu
  · rw [Subgroup.closure_le]
    rintro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨⟨u, s⟩, hus, rfl⟩
    exact hcomm_mem u (hSU_sub (Finset.mem_product.mp hus).1) s

/-- Extension of FG subgroups: if `H ⊓ N` and `H.map (mk' N)` are FG, then `H` is FG. -/
lemma subgroup_fg_of_quotient_and_inf {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {H : Subgroup G} (hinf : (H ⊓ N).FG) (hquot : (H.map (QuotientGroup.mk' N)).FG) :
    H.FG := by
  classical
  rcases (subgroup_fg_iff_finset _).mp hinf with ⟨S₁, hS₁⟩
  rcases (subgroup_fg_iff_finset _).mp hquot with ⟨Q, hQ⟩
  have hQ_mem : ∀ q ∈ Q, ∃ x ∈ H, QuotientGroup.mk' N x = q := by
    intro q hq
    have : q ∈ H.map (QuotientGroup.mk' N) := hQ ▸ Subgroup.subset_closure hq
    rcases this with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  let S₂ : Finset G := Q.attach.image (fun q => (hQ_mem q.1 q.2).choose)
  have hS₂_H : (S₂ : Set G) ⊆ (H : Set G) := by
    rintro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨q, _, rfl⟩
    exact (hQ_mem q.1 q.2).choose_spec.1
  have hS₁_H : (S₁ : Set G) ⊆ (H : Set G) := by
    intro x hx
    have : x ∈ H ⊓ N := hS₁ ▸ Subgroup.subset_closure hx
    exact this.1
  rw [subgroup_fg_iff_finset]
  refine ⟨S₁ ∪ S₂, le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le, Finset.coe_union]
    exact Set.union_subset hS₁_H hS₂_H
  · intro x hx
    have hqx : QuotientGroup.mk' N x ∈ Subgroup.closure (Q : Set (G ⧸ N)) :=
      hQ.symm ▸ Subgroup.mem_map_of_mem _ hx
    have hex : ∃ y ∈ Subgroup.closure (S₂ : Set G), QuotientGroup.mk' N y = QuotientGroup.mk' N x := by
      refine Subgroup.closure_induction
        (p := fun q _ => ∃ y ∈ Subgroup.closure (S₂ : Set G), QuotientGroup.mk' N y = q)
        ?_ ?_ ?_ ?_ hqx
      · intro q hq
        refine ⟨(hQ_mem q hq).choose, Subgroup.subset_closure ?_, (hQ_mem q hq).choose_spec.2⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩)
      · exact ⟨1, Subgroup.one_mem _, map_one _⟩
      · rintro _ _ _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ * y₂, Subgroup.mul_mem _ hy₁ hy₂, map_mul _ _ _⟩
      · rintro _ _ ⟨y, hy, rfl⟩
        exact ⟨y⁻¹, Subgroup.inv_mem _ hy, map_inv _ _⟩
    rcases hex with ⟨y, hyS₂, hyq⟩
    have hyH : y ∈ H := by
      have hle : Subgroup.closure (S₂ : Set G) ≤ H := by rw [Subgroup.closure_le]; exact hS₂_H
      exact hle hyS₂
    have hdiffN : y⁻¹ * x ∈ N := by
      rw [← mk'_eq_one_iff N, map_mul, map_inv, hyq, inv_mul_cancel]
    have hdiff_inf : y⁻¹ * x ∈ H ⊓ N := ⟨H.mul_mem (H.inv_mem hyH) hx, hdiffN⟩
    have hdiffS₁ : y⁻¹ * x ∈ Subgroup.closure (S₁ : Set G) := hS₁.symm ▸ hdiff_inf
    have hsub1 : Subgroup.closure (S₁ : Set G) ≤ Subgroup.closure ((S₁ ∪ S₂ : Finset G) : Set G) :=
      Subgroup.closure_mono (by simp)
    have hsub2 : Subgroup.closure (S₂ : Set G) ≤ Subgroup.closure ((S₁ ∪ S₂ : Finset G) : Set G) :=
      Subgroup.closure_mono (by simp)
    have hx_eq : x = y * (y⁻¹ * x) := by group
    rw [hx_eq]
    exact Subgroup.mul_mem _ (hsub2 hyS₂) (hsub1 hdiffS₁)

universe u

/-- Helper for the inductive step of `nilpotent_fg_and_torsion_finite`. -/
private lemma nilpotent_step_succ_props {c : ℕ} {G : Type u} [Group G] [DecidableEq G]
    (hG : IsNilpotentOfStep (c + 2) G) (S_G : Finset G)
    (hSG : Subgroup.closure (S_G : Set G) = ⊤)
    (ih1 : ∀ {Q : Type u} [Group Q], IsNilpotentOfStep (c + 1) Q → (⊤ : Subgroup Q).FG →
      ∀ H : Subgroup Q, H.FG) :
    let N := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c + 1)
    let U := Subgroup.lowerCentralSeries (⊤ : Subgroup G) c
    N.Normal ∧ IsNilpotentOfStep (c + 1) (G ⧸ N) ∧
    N ≤ Subgroup.center G ∧ N ≤ U ∧
    ∃ S_U : Finset G, (S_U : Set G) ⊆ U ∧
      N = Subgroup.closure (((S_U ×ˢ S_G).image (fun p => ⁅p.1, p.2⁆) : Finset G) : Set G) ∧
      (∀ u ∈ U, ∀ (g : G) (n : ℕ), ⁅u, g ^ n⁆ = ⁅u, g⁆ ^ n) := by
  classical
  let N := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c + 1)
  let U := Subgroup.lowerCentralSeries (⊤ : Subgroup G) c
  have hNnorm : N.Normal := lowerCentralSeries_normal (c + 1)
  have hQstep : IsNilpotentOfStep (c + 1) (G ⧸ N) := by
    refine ⟨by omega, ?_⟩
    rw [← map_lowerCentralSeries_of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N) (c + 1), Subgroup.eq_bot_iff_forall]
    rintro y ⟨x, hx, rfl⟩
    exact (mk'_eq_one_iff N x).mpr hx
  have hNZ : N ≤ Subgroup.center G := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro g
    have hmem : ⁅x, g⁆ ∈ (⊥ : Subgroup G) := by
      rw [← hG.2, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)
    exact (commutatorElement_eq_one_iff_commute.mp (Subgroup.mem_bot.mp hmem)).symm
  have hNU : N ≤ U := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (by omega)
  have hQfg : (⊤ : Subgroup (G ⧸ N)).FG := by
    rw [subgroup_fg_iff_finset]
    refine ⟨S_G.image (QuotientGroup.mk' N), ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure, hSG,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
  have hUquot_fg : (U.map (QuotientGroup.mk' N)).FG := ih1 hQstep hQfg _
  rcases (subgroup_fg_iff_finset _).mp hUquot_fg with ⟨Q_U, hQ_U⟩
  have hQU_mem : ∀ q ∈ Q_U, ∃ u ∈ U, QuotientGroup.mk' N u = q := by
    intro q hq
    have : q ∈ U.map (QuotientGroup.mk' N) := hQ_U ▸ Subgroup.subset_closure hq
    rcases this with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  let S_U : Finset G := Q_U.attach.image (fun q => (hQU_mem q.1 q.2).choose)
  have hSU_sub : (S_U : Set G) ⊆ U := by
    rintro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨q, _, rfl⟩
    exact (hQU_mem q.1 q.2).choose_spec.1
  have hSU_gen : ∀ u ∈ U, u ∈ Subgroup.closure ((S_U : Set G) ∪ (N : Set G)) := by
    intro u hu
    have hqu : QuotientGroup.mk' N u ∈ Subgroup.closure (Q_U : Set (G ⧸ N)) :=
      hQ_U.symm ▸ Subgroup.mem_map_of_mem _ hu
    have hex : ∃ y ∈ Subgroup.closure (S_U : Set G),
        QuotientGroup.mk' N y = QuotientGroup.mk' N u := by
      refine Subgroup.closure_induction
        (p := fun q _ => ∃ y ∈ Subgroup.closure (S_U : Set G), QuotientGroup.mk' N y = q)
        ?_ ?_ ?_ ?_ hqu
      · intro q hq
        refine ⟨(hQU_mem q hq).choose, Subgroup.subset_closure ?_, (hQU_mem q hq).choose_spec.2⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩)
      · exact ⟨1, Subgroup.one_mem _, map_one _⟩
      · rintro _ _ _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ * y₂, Subgroup.mul_mem _ hy₁ hy₂, map_mul _ _ _⟩
      · rintro _ _ ⟨y, hy, rfl⟩
        exact ⟨y⁻¹, Subgroup.inv_mem _ hy, map_inv _ _⟩
    rcases hex with ⟨y, hyS, hyq⟩
    have hdiffN : y⁻¹ * u ∈ N := by
      rw [← mk'_eq_one_iff N, map_mul, map_inv, hyq, inv_mul_cancel]
    have hu_eq : u = y * (y⁻¹ * u) := by group
    rw [hu_eq]
    exact Subgroup.mul_mem _
      (Subgroup.closure_mono Set.subset_union_left hyS)
      (Subgroup.subset_closure (Or.inr hdiffN))
  have hcc := commutator_central_closure (Subgroup.lowerCentralSeries_succ (⊤ : Subgroup G) c).symm
    hNZ hNU S_U S_G hSU_sub hSU_gen hSG
  exact ⟨hNnorm, hQstep, hNZ, hNU, S_U, hSU_sub, hcc.1, hcc.2⟩

/-- Lift a finite generating set `T` of a subgroup `N` into `N` as a subtype. -/
private lemma closure_attach_subtype_top {G : Type*} [Group G] [DecidableEq G]
    (N : Subgroup G) (T : Finset G) (hNgen : N = Subgroup.closure (T : Set G))
    (hTN : ∀ t ∈ T, t ∈ N) :
    Subgroup.closure ((T.attach.image (fun t => (⟨t.1, hTN t.1 t.2⟩ : N)) : Finset N) : Set N) = ⊤ := by
  let S : Finset N := T.attach.image (fun t => (⟨t.1, hTN t.1 t.2⟩ : N))
  have hmap : (Subgroup.closure (S : Set N)).map N.subtype = N := by
    rw [MonoidHom.map_closure]
    conv_rhs => rw [hNgen]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      exact t.2
    · intro hx
      exact ⟨⟨x, hTN x hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have hx' : x ∈ (Subgroup.closure (S : Set N)).map N.subtype := by rw [hmap]; exact hx
  rcases hx' with ⟨y, hy, hyx⟩
  have : y = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [← this]

/-- Induction on nilpotency step `c`: every subgroup of an f.g. `c`-step nilpotent group is f.g.,
and every `c`-step nilpotent group generated by finitely many torsion elements is finite. -/
lemma nilpotent_fg_and_torsion_finite :
    ∀ (c : ℕ), 1 ≤ c →
      (∀ {G : Type u} [Group G], IsNilpotentOfStep c G → (⊤ : Subgroup G).FG →
        ∀ H : Subgroup G, H.FG) ∧
      (∀ {G : Type u} [Group G], IsNilpotentOfStep c G →
        ∀ (T : Finset G), Subgroup.closure (T : Set G) = ⊤ →
          (∀ t ∈ T, IsOfFinOrder t) → Finite G)
  | 0, hc => absurd hc (by omega)
  | 1, _ => by
    have hcomm_of_1 : ∀ {G : Type u} [Group G], IsNilpotentOfStep 1 G → ∀ a b : G, Commute a b := by
      intro G _ hG a b
      have hbot := hG.2
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero] at hbot
      have hmem : ⁅a, b⁆ ∈ (⊥ : Subgroup G) :=
        hbot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      exact commutatorElement_eq_one_iff_commute.mp (Subgroup.mem_bot.mp hmem)
    exact ⟨fun hG hfg H => fg_abelian_subgroup_fg (hcomm_of_1 hG) hfg H,
      fun hG T hgen htor => finite_abelian_of_fg_torsion (hcomm_of_1 hG) T hgen htor⟩
  | c + 2, _ => by
    have ih := nilpotent_fg_and_torsion_finite (c + 1) (by omega)
    constructor
    · intro G _ hG hfg H
      classical
      rcases (subgroup_fg_iff_finset ⊤).mp hfg with ⟨S_G, hSG⟩
      rcases nilpotent_step_succ_props hG S_G hSG ih.1 with
        ⟨hNnorm, hQstep, hNZ, _, S_U, _, hNgen, _⟩
      let N := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c + 1)
      have : N.Normal := hNnorm
      have hQfg : (⊤ : Subgroup (G ⧸ N)).FG := by
        rw [subgroup_fg_iff_finset]
        refine ⟨S_G.image (QuotientGroup.mk' N), ?_⟩
        rw [Finset.coe_image, ← MonoidHom.map_closure, hSG,
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
      have hHquot : (H.map (QuotientGroup.mk' N)).FG := ih.1 hQstep hQfg _
      let T := (S_U ×ˢ S_G).image (fun p => ⁅p.1, p.2⁆)
      have hTN : ∀ t ∈ T, t ∈ N := fun t ht => by
        show t ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c + 1)
        rw [hNgen]; exact Subgroup.subset_closure ht
      have hN_fg : (⊤ : Subgroup N).FG := by
        rw [subgroup_fg_iff_finset]
        exact ⟨_, closure_attach_subtype_top N T hNgen hTN⟩
      have hNcomm : ∀ a b : N, Commute a b := fun a b =>
        Subtype.ext (Subgroup.mem_center_iff.mp (hNZ b.2) a.1)
      have hinfN_fg : ((H ⊓ N).comap N.subtype).FG := fg_abelian_subgroup_fg hNcomm hN_fg _
      have hinf_fg : (H ⊓ N).FG := by
        rcases (subgroup_fg_iff_finset _).mp hinfN_fg with ⟨T', hT'⟩
        rw [subgroup_fg_iff_finset]
        refine ⟨T'.image N.subtype, le_antisymm ?_ ?_⟩
        · rw [Subgroup.closure_le]
          rintro x hx
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨t, ht, rfl⟩
          have : t ∈ (H ⊓ N).comap N.subtype := hT' ▸ Subgroup.subset_closure ht
          exact this
        · intro x hx
          have : (⟨x, hx.2⟩ : N) ∈ Subgroup.closure (T' : Set N) := hT'.symm ▸ hx
          have hmap := Subgroup.mem_map_of_mem N.subtype this
          rwa [MonoidHom.map_closure, ← Finset.coe_image] at hmap
      exact subgroup_fg_of_quotient_and_inf hinf_fg hHquot
    · intro G _ hG T hgen htor
      classical
      rcases nilpotent_step_succ_props hG T hgen ih.1 with
        ⟨hNnorm, hQstep, hNZ, _, S_U, hSU_sub, hNgen, hpow⟩
      let N := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c + 1)
      have : N.Normal := hNnorm
      have hQfin : Finite (G ⧸ N) := by
        refine ih.2 hQstep (T.image (QuotientGroup.mk' N)) ?_ ?_
        · rw [Finset.coe_image, ← MonoidHom.map_closure, hgen,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
          exact isOfFinOrder_map (QuotientGroup.mk' N) (htor t ht)
      have hNfin : Finite N := by
        let TN := (S_U ×ˢ T).image (fun p => ⁅p.1, p.2⁆)
        have hTN : ∀ x ∈ TN, x ∈ N := fun x hx => by
          show x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (c + 1)
          rw [hNgen]; exact Subgroup.subset_closure hx
        have hNcomm : ∀ a b : N, Commute a b := fun a b =>
          Subtype.ext (Subgroup.mem_center_iff.mp (hNZ b.2) a.1)
        let S_N : Finset N := TN.attach.image (fun t => ⟨t.1, hTN t.1 t.2⟩)
        have hS_N_top : Subgroup.closure (S_N : Set N) = ⊤ :=
          closure_attach_subtype_top N TN hNgen hTN
        refine finite_abelian_of_fg_torsion hNcomm S_N hS_N_top ?_
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨⟨u, s⟩, hus, rfl⟩
          have hu : u ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) c :=
            hSU_sub (Finset.mem_product.mp hus).1
          have hs : s ∈ T := (Finset.mem_product.mp hus).2
          rcases isOfFinOrder_iff_pow_eq_one.mp (htor s hs) with ⟨m, hmpos, hsm⟩
          refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hmpos, Subtype.ext ?_⟩
          change ⁅u, s⁆ ^ m = 1
          rw [← hpow u hu s m, hsm, commutatorElement_one_right]
      let f : N × (G ⧸ N) → G := fun p => p.2.out * p.1.1
      have hsurj : Function.Surjective f := by
        intro g
        let q : G ⧸ N := QuotientGroup.mk g
        have hmem : q.out⁻¹ * g ∈ N := by
          rw [← mk'_eq_one_iff N, map_mul, map_inv]
          change (QuotientGroup.mk q.out)⁻¹ * q = 1
          rw [QuotientGroup.out_eq', inv_mul_cancel]
        exact ⟨(⟨q.out⁻¹ * g, hmem⟩, q), by simp [f]⟩
      exact Finite.of_surjective f hsurj

/-- For any `c`-step nilpotent group `G`, the torsion elements form a normal subgroup `torSub G`. -/
def nilpotentTorSub {c : ℕ} {G : Type u} [Group G] (hG : IsNilpotentOfStep c G) : Subgroup G where
  carrier := torsionSet G
  one_mem' := isOfFinOrder_one'
  mul_mem' {x y} hx hy := by
    classical
    let K := Subgroup.closure ({x, y} : Set G)
    have hKstep : IsNilpotentOfStep c K := isNilpotentOfStep_subgroup hG K
    have hxK : x ∈ K := Subgroup.subset_closure (by simp)
    have hyK : y ∈ K := Subgroup.subset_closure (by simp)
    let T : Finset K := {⟨x, hxK⟩, ⟨y, hyK⟩}
    have hTgen : Subgroup.closure (T : Set K) = ⊤ := by
      refine eq_top_iff.mpr ?_
      rintro ⟨z, hz⟩ _
      refine Subgroup.closure_induction
        (p := fun w hw => (⟨w, hw⟩ : K) ∈ Subgroup.closure (T : Set K))
        ?_ ?_ ?_ ?_ hz
      · rintro w (rfl | rfl)
        · exact Subgroup.subset_closure (by simp [T])
        · exact Subgroup.subset_closure (by simp [T])
      · exact Subgroup.one_mem _
      · intro a b _ _ iha ihb; exact Subgroup.mul_mem _ iha ihb
      · intro a _ iha; exact Subgroup.inv_mem _ iha
    have hTtor : ∀ t ∈ T, IsOfFinOrder t := by
      intro t ht
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · rcases isOfFinOrder_iff_pow_eq_one.mp hx with ⟨m, hm, hxm⟩
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext hxm⟩
      · rcases isOfFinOrder_iff_pow_eq_one.mp hy with ⟨m, hm, hym⟩
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext hym⟩
    have : Finite K := (nilpotent_fg_and_torsion_finite c hG.1).2 hKstep T hTgen hTtor
    have hxyK : IsOfFinOrder (⟨x * y, K.mul_mem hxK hyK⟩ : K) := isOfFinOrder_of_finite _
    exact isOfFinOrder_map K.subtype hxyK
  inv_mem' {x} hx := hx.inv

instance nilpotentTorSub_normal {c : ℕ} {G : Type u} [Group G] (hG : IsNilpotentOfStep c G) :
    (nilpotentTorSub hG).Normal := by
  constructor
  intro x hx g
  rcases isOfFinOrder_iff_pow_eq_one.mp hx with ⟨m, hm, hxm⟩
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  rw [conj_pow, hxm, mul_one, mul_inv_cancel]

lemma nilpotentTorSub_finite {c : ℕ} {G : Type u} [Group G] (hG : IsNilpotentOfStep c G)
    (hfg : (⊤ : Subgroup G).FG) :
    Finite (nilpotentTorSub hG) := by
  classical
  have htorFG : (nilpotentTorSub hG).FG := (nilpotent_fg_and_torsion_finite c hG.1).1 hG hfg _
  rcases (subgroup_fg_iff_finset _).mp htorFG with ⟨S, hS⟩
  have hSsub : ∀ s ∈ S, s ∈ nilpotentTorSub hG := fun s hs => hS ▸ Subgroup.subset_closure hs
  let T : Finset (nilpotentTorSub hG) := S.attach.image (fun s => ⟨s.1, hSsub s.1 s.2⟩)
  refine (nilpotent_fg_and_torsion_finite c hG.1).2 (isNilpotentOfStep_subgroup hG _) T ?_ ?_
  · refine eq_top_iff.mpr ?_
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Subgroup.closure (S : Set G) := hS ▸ hx
    refine Subgroup.closure_induction
      (p := fun y hy => ∀ hyT : y ∈ nilpotentTorSub hG,
        (⟨y, hyT⟩ : nilpotentTorSub hG) ∈ Subgroup.closure (T : Set (nilpotentTorSub hG)))
      ?_ ?_ ?_ ?_ hx' hx
    · intro y hy hyT
      exact Subgroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
    · intro _; exact Subgroup.one_mem _
    · intro a b ha hb iha ihb _
      exact Subgroup.mul_mem _ (iha (hS ▸ ha)) (ihb (hS ▸ hb))
    · intro a ha iha _
      exact Subgroup.inv_mem _ (iha (hS ▸ ha))
  · intro t _
    rcases isOfFinOrder_iff_pow_eq_one.mp t.2 with ⟨m, hm, htm⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext htm⟩

lemma quotient_nilpotentTorSub_torsionFree {c : ℕ} {G : Type u} [Group G]
    (hG : IsNilpotentOfStep c G) :
    ∀ x : G ⧸ nilpotentTorSub hG, x ≠ 1 → ¬ IsOfFinOrder x := by
  intro x hne hfin
  rcases QuotientGroup.mk_surjective x with ⟨g, rfl⟩
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨m, hmpos, hgm⟩
  have hgm' : QuotientGroup.mk' (nilpotentTorSub hG) (g ^ m) = 1 := by
    rw [map_pow]; exact hgm
  have hmem : g ^ m ∈ nilpotentTorSub hG := (mk'_eq_one_iff _ _).mp hgm'
  rcases isOfFinOrder_iff_pow_eq_one.mp hmem with ⟨k, hkpos, hgk⟩
  rw [← pow_mul] at hgk
  have hg_tor : g ∈ nilpotentTorSub hG :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m * k, Nat.mul_pos hmpos hkpos, hgk⟩
  exact hne ((QuotientGroup.eq_one_iff g).mpr hg_tor)

/-! ## Section 3: Center isolation, isolated lower central series `hatG`, and free abelian quotients -/

/-- If `K` is torsion-free `c`-step nilpotent and `g^m ∈ Z(K)` for some `m ≥ 1`, then `g ∈ Z(K)`. -/
lemma center_isolated {c : ℕ} {K : Type u} [Group K] (hK : IsNilpotentOfStep c K)
    (htf : ∀ x : K, x ≠ 1 → ¬ IsOfFinOrder x) {g : K} {m : ℕ} (hm : 1 ≤ m)
    (hgm : g ^ m ∈ Subgroup.center K) :
    g ∈ Subgroup.center K := by
  classical
  by_contra hnot
  rw [Subgroup.mem_center_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨h₁, hh₁⟩
  have hcomm_ne : ⁅g, h₁⁆ ≠ 1 := by
    intro h1
    exact hh₁ (commutatorElement_eq_one_iff_commute.mp h1).symm.eq
  let seq : ℕ → K := fun j => Nat.rec h₁ (fun _ acc => ⁅g, acc⁆) j
  have hseq_lcs : ∀ j, seq j ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup K) j := by
    intro j
    induction j with
    | zero => simp [seq, Subgroup.lowerCentralSeries_zero]
    | succ j ih =>
      show ⁅g, seq j⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup K) (j + 1)
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) ih
  have hseq_c : seq c = 1 := Subgroup.mem_bot.mp (hK.2 ▸ hseq_lcs c)
  let P : ℕ → Prop := fun j => seq (j + 1) ≠ 1
  let r := Nat.findGreatest P c
  have hP0 : P 0 := hcomm_ne
  have hr_ne : seq (r + 1) ≠ 1 := Nat.findGreatest_spec (P := P) (Nat.zero_le c) hP0
  have hr_lt : r < c := by
    have hle : r ≤ c := Nat.findGreatest_le c
    by_contra hge
    have hrc : r = c := by omega
    have : seq (c + 1) = 1 := by
      show ⁅g, seq c⁆ = 1
      rw [hseq_c, commutatorElement_one_right]
    exact hr_ne (hrc ▸ this)
  have hr_next : seq (r + 2) = 1 := by
    by_contra hne
    have hle_c : r + 1 ≤ c := hr_lt
    have hmax := Nat.findGreatest_is_greatest (P := P) (lt_add_one r) hle_c
    exact hmax hne
  have hcomm_self : Commute g ⁅g, seq r⁆ :=
    commutatorElement_eq_one_iff_commute.mp hr_next
  have hpow_comm : ∀ k : ℕ, ⁅g ^ k, seq r⁆ = ⁅g, seq r⁆ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hconj : g ^ k * ⁅g, seq r⁆ * (g ^ k)⁻¹ = ⁅g, seq r⁆ := by
        rw [(hcomm_self.pow_left k).eq, mul_inv_cancel_right]
      calc ⁅g ^ (k + 1), seq r⁆ = ⁅g ^ k * g, seq r⁆ := by rw [pow_succ]
        _ = (g ^ k * ⁅g, seq r⁆ * (g ^ k)⁻¹) * ⁅g ^ k, seq r⁆ := by
              simp [commutatorElement_def]; group
        _ = ⁅g, seq r⁆ * ⁅g, seq r⁆ ^ k := by rw [hconj, ih]
        _ = ⁅g, seq r⁆ ^ (k + 1) := by rw [pow_succ']
  have h1 : ⁅g, seq r⁆ ^ m = 1 := by
    rw [← hpow_comm m]
    exact commutatorElement_eq_one_iff_commute.mpr ((Subgroup.mem_center_iff.mp hgm (seq r)).symm)
  exact htf (seq (r + 1)) hr_ne (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, h1⟩)

/-- Helper: in any torsion-free `c`-step nilpotent group `Q`, if `⁅x ^ a, y ^ b⁆ = 1` with
`a, b ≥ 1`, then `Commute x y`. -/
lemma commute_of_pow_commute_torsionFree {c : ℕ} {Q : Type u} [Group Q]
    (hQ : IsNilpotentOfStep c Q) (htf : ∀ q : Q, q ≠ 1 → ¬ IsOfFinOrder q)
    {x y : Q} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcomm_ab : Commute (x ^ a) (y ^ b)) :
    Commute x y := by
  have hcenter_of_comm : ∀ (u v : Q) (k : ℕ), 1 ≤ k → Commute (u ^ k) v → Commute u v := by
    intro u v k hk hcomm_uv
    let K := Subgroup.closure ({u, v} : Set Q)
    have hKstep : IsNilpotentOfStep c K := isNilpotentOfStep_subgroup hQ K
    have hKtf : ∀ z : K, z ≠ 1 → ¬ IsOfFinOrder z := fun z hne hfin =>
      htf z.1 (fun h1 => hne (Subtype.ext h1)) (isOfFinOrder_map K.subtype hfin)
    have huK : u ∈ K := Subgroup.subset_closure (by simp)
    have hvK : v ∈ K := Subgroup.subset_closure (by simp)
    have huk_center : (⟨u, huK⟩ : K) ^ k ∈ Subgroup.center K := by
      rw [Subgroup.mem_center_iff]
      rintro ⟨z, hz⟩
      apply Subtype.ext
      change z * u ^ k = u ^ k * z
      refine Subgroup.closure_induction
        (p := fun w _ => w * u ^ k = u ^ k * w) ?_ ?_ ?_ ?_ hz
      · rintro w (hw | hw)
        · subst hw; exact (Commute.pow_right (Commute.refl _) k).eq
        · rw [Set.mem_singleton_iff] at hw; subst hw
          exact hcomm_uv.symm.eq
      · simp
      · intro w₁ w₂ _ _ ih₁ ih₂
        calc w₁ * w₂ * u ^ k = w₁ * (w₂ * u ^ k) := mul_assoc _ _ _
          _ = w₁ * (u ^ k * w₂) := by rw [ih₂]
          _ = (w₁ * u ^ k) * w₂ := (mul_assoc _ _ _).symm
          _ = (u ^ k * w₁) * w₂ := by rw [ih₁]
          _ = u ^ k * (w₁ * w₂) := mul_assoc _ _ _
      · intro w _ ihw
        have : w⁻¹ * u ^ k = u ^ k * w⁻¹ := by
          calc w⁻¹ * u ^ k = w⁻¹ * (u ^ k * w) * w⁻¹ := by group
            _ = w⁻¹ * (w * u ^ k) * w⁻¹ := by rw [← ihw]
            _ = u ^ k * w⁻¹ := by group
        exact this
    have hu_center : (⟨u, huK⟩ : K) ∈ Subgroup.center K :=
      center_isolated hKstep hKtf hk huk_center
    have h := congrArg Subtype.val (Subgroup.mem_center_iff.mp hu_center ⟨v, hvK⟩)
    exact h.symm
  have h1 : Commute x (y ^ b) := hcenter_of_comm x (y ^ b) a ha hcomm_ab
  exact (hcenter_of_comm y x b hb h1.symm).symm

/-- The isolated lower central series `hatG r` of a torsion-free `c`-step nilpotent group `Gbar`. -/
def isolatedLCS {c : ℕ} {Gbar : Type u} [Group Gbar] (hGbar : IsNilpotentOfStep c Gbar)
    (r : ℕ) : Subgroup Gbar :=
  if r = 0 then ⊤
  else if r ≤ c + 1 then
    let L := Subgroup.lowerCentralSeries (⊤ : Subgroup Gbar) (r - 1)
    have : L.Normal := lowerCentralSeries_normal (r - 1)
    let hQ : IsNilpotentOfStep c (Gbar ⧸ L) :=
      isNilpotentOfStep_of_surjective hGbar (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L)
    (nilpotentTorSub hQ).comap (QuotientGroup.mk' L)
  else ⊥

lemma isolatedLCS_mem_iff {c : ℕ} {Gbar : Type u} [Group Gbar] (hGbar : IsNilpotentOfStep c Gbar)
    {r : ℕ} (hr1 : 1 ≤ r) (hrc : r ≤ c + 1) (x : Gbar) :
    x ∈ isolatedLCS hGbar r ↔
      ∃ m : ℕ, 1 ≤ m ∧ x ^ m ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup Gbar) (r - 1) := by
  unfold isolatedLCS
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceIte, hrc]
  let L := Subgroup.lowerCentralSeries (⊤ : Subgroup Gbar) (r - 1)
  have : L.Normal := lowerCentralSeries_normal (r - 1)
  change IsOfFinOrder (QuotientGroup.mk' L x) ↔ _
  rw [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨m, hm, hxm⟩
    rw [← map_pow, mk'_eq_one_iff L] at hxm
    exact ⟨m, by omega, hxm⟩
  · rintro ⟨m, hm, hxm⟩
    refine ⟨m, by omega, ?_⟩
    rw [← map_pow]
    exact (mk'_eq_one_iff L _).mpr hxm

instance isolatedLCS_normal {c : ℕ} {Gbar : Type u} [Group Gbar] (hGbar : IsNilpotentOfStep c Gbar)
    (r : ℕ) : (isolatedLCS hGbar r).Normal := by
  unfold isolatedLCS
  split_ifs with h0 hle
  · infer_instance
  · let L := Subgroup.lowerCentralSeries (⊤ : Subgroup Gbar) (r - 1)
    have : L.Normal := lowerCentralSeries_normal (r - 1)
    let hQ : IsNilpotentOfStep c (Gbar ⧸ L) :=
      isNilpotentOfStep_of_surjective hGbar (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L)
    exact Subgroup.Normal.comap (nilpotentTorSub_normal hQ) (QuotientGroup.mk' L)
  · infer_instance

lemma isolatedLCS_one {c : ℕ} {Gbar : Type u} [Group Gbar] (hGbar : IsNilpotentOfStep c Gbar) :
    isolatedLCS hGbar 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [isolatedLCS_mem_iff hGbar (le_refl 1) (by omega)]
  exact ⟨1, le_refl 1, by simp [Subgroup.lowerCentralSeries_zero]⟩

lemma isolatedLCS_gt {c : ℕ} {Gbar : Type u} [Group Gbar] (hGbar : IsNilpotentOfStep c Gbar)
    (htf : ∀ x : Gbar, x ≠ 1 → ¬ IsOfFinOrder x) {r : ℕ} (hr : c < r) :
    isolatedLCS hGbar r = ⊥ := by
  by_cases hle : r ≤ c + 1
  · rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    rw [isolatedLCS_mem_iff hGbar (by omega) hle] at hx
    rcases hx with ⟨m, hm, hxm⟩
    have hsub : r - 1 = c := by omega
    rw [hsub, hGbar.2, Subgroup.mem_bot] at hxm
    by_contra hne
    exact htf x hne (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, hxm⟩)
  · unfold isolatedLCS
    have hr0 : r ≠ 0 := by omega
    simp [hr0, hle]

lemma isolatedLCS_anti {c : ℕ} {Gbar : Type u} [Group Gbar] (hGbar : IsNilpotentOfStep c Gbar)
    (htf : ∀ x : Gbar, x ≠ 1 → ¬ IsOfFinOrder x) {r : ℕ} (hr : 1 ≤ r) :
    isolatedLCS hGbar (r + 1) ≤ isolatedLCS hGbar r := by
  by_cases hrc : r < c + 1
  · intro x hx
    rw [isolatedLCS_mem_iff hGbar (by omega) (by omega)] at hx
    rw [isolatedLCS_mem_iff hGbar hr (by omega)]
    rcases hx with ⟨m, hm, hxm⟩
    exact ⟨m, hm, Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup Gbar) (by omega) hxm⟩
  · rw [isolatedLCS_gt hGbar htf (by omega)]
    exact bot_le

lemma quotient_isolatedLCS_torsionFree {c : ℕ} {Gbar : Type u} [Group Gbar]
    (hGbar : IsNilpotentOfStep c Gbar) (htf : ∀ x : Gbar, x ≠ 1 → ¬ IsOfFinOrder x) (r : ℕ) :
    ∀ q : Gbar ⧸ isolatedLCS hGbar r, q ≠ 1 → ¬ IsOfFinOrder q := by
  intro q hne hfin
  rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨m, hmpos, hxm⟩
  have hxm' : QuotientGroup.mk' (isolatedLCS hGbar r) (x ^ m) = 1 := by
    rw [map_pow]; exact hxm
  have hmem : x ^ m ∈ isolatedLCS hGbar r := (mk'_eq_one_iff _ _).mp hxm'
  apply hne
  apply (QuotientGroup.eq_one_iff x).mpr
  by_cases hr0 : r = 0
  · subst hr0; unfold isolatedLCS; simp
  · by_cases hle : r ≤ c + 1
    · rw [isolatedLCS_mem_iff hGbar (by omega) hle] at hmem ⊢
      rcases hmem with ⟨k, hk, hxk⟩
      rw [← pow_mul] at hxk
      exact ⟨m * k, Nat.mul_pos (by omega) hk, hxk⟩
    · rw [isolatedLCS_gt hGbar htf (by omega), Subgroup.mem_bot] at hmem ⊢
      by_contra hxne
      exact htf x hxne (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hmpos, hmem⟩)

lemma isolatedLCS_comm {c : ℕ} {Gbar : Type u} [Group Gbar] (hGbar : IsNilpotentOfStep c Gbar)
    (htf : ∀ x : Gbar, x ≠ 1 → ¬ IsOfFinOrder x) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ⁅isolatedLCS hGbar r, isolatedLCS hGbar s⁆ ≤ isolatedLCS hGbar (r + s) := by
  have : (isolatedLCS hGbar (r + s)).Normal := isolatedLCS_normal hGbar (r + s)
  rw [Subgroup.commutator_le]
  intro x hx y hy
  by_cases hrc : c < r
  · rw [isolatedLCS_gt hGbar htf hrc, Subgroup.mem_bot] at hx
    rw [hx, commutatorElement_one_left]
    exact (isolatedLCS hGbar (r + s)).one_mem
  · by_cases hsc : c < s
    · rw [isolatedLCS_gt hGbar htf hsc, Subgroup.mem_bot] at hy
      rw [hy, commutatorElement_one_right]
      exact (isolatedLCS hGbar (r + s)).one_mem
    · rw [isolatedLCS_mem_iff hGbar hr (by omega)] at hx
      rw [isolatedLCS_mem_iff hGbar hs (by omega)] at hy
      rcases hx with ⟨a, ha, hxa⟩
      rcases hy with ⟨b, hb, hyb⟩
      let Q := Gbar ⧸ isolatedLCS hGbar (r + s)
      let π := QuotientGroup.mk' (isolatedLCS hGbar (r + s))
      have hQstep : IsNilpotentOfStep c Q :=
        isNilpotentOfStep_of_surjective hGbar π (QuotientGroup.mk'_surjective _)
      have hQtf : ∀ q : Q, q ≠ 1 → ¬ IsOfFinOrder q :=
        quotient_isolatedLCS_torsionFree hGbar htf (r + s)
      have hcomm_ab : Commute (π x ^ a) (π y ^ b) := by
        rw [← commutatorElement_eq_one_iff_commute, ← map_pow, ← map_pow, ← map_commutatorElement]
        apply (mk'_eq_one_iff _ _).mpr
        have hle := commutator_lowerCentralSeries_le (G := Gbar) (s - 1) (r - 1)
        have hmem_lcs : ⁅x ^ a, y ^ b⁆ ∈
            Subgroup.lowerCentralSeries (⊤ : Subgroup Gbar) (r - 1 + (s - 1) + 1) :=
          hle (Subgroup.commutator_mem_commutator hxa hyb)
        by_cases hrs : r + s ≤ c + 1
        · rw [isolatedLCS_mem_iff hGbar (by omega) hrs]
          refine ⟨1, le_refl 1, ?_⟩
          rw [pow_one]
          have heq : r - 1 + (s - 1) + 1 = r + s - 1 := by omega
          exact heq ▸ hmem_lcs
        · have hge : c ≤ r - 1 + (s - 1) + 1 := by omega
          have hbot : Subgroup.lowerCentralSeries (⊤ : Subgroup Gbar) (r - 1 + (s - 1) + 1) = ⊥ :=
            le_bot_iff.mp (hGbar.2 ▸ Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup Gbar) hge)
          have h1 : ⁅x ^ a, y ^ b⁆ = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem_lcs)
          rw [h1]
          exact (isolatedLCS hGbar (r + s)).one_mem
      have hcomm_xy : Commute (π x) (π y) :=
        commute_of_pow_commute_torsionFree hQstep hQtf ha hb hcomm_ab
      have h1 : π ⁅x, y⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
        exact hcomm_xy
      exact (mk'_eq_one_iff _ _).mp h1

/-- Every finitely generated torsion-free abelian group is isomorphic to `Multiplicative (Fin d → ℤ)`. -/
lemma fg_torsionFree_abelian_equiv_fin {A : Type u} [Group A]
    (hcomm : ∀ a b : A, Commute a b) (hfg : (⊤ : Subgroup A).FG)
    (htf : ∀ x : A, x ≠ 1 → ¬ IsOfFinOrder x) :
    ∃ (d : ℕ), Nonempty (A ≃* Multiplicative (Fin d → ℤ)) := by
  classical
  let : CommGroup A := { ‹Group A› with mul_comm := fun a b => (hcomm a b).eq }
  rcases (subgroup_fg_iff_finset ⊤).mp hfg with ⟨S, hS⟩
  have hfin : Module.Finite ℤ (Additive A) := by
    refine Module.Finite.of_fg_top ⟨S.image Additive.ofMul, eq_top_iff.mpr fun x _ => ?_⟩
    rw [Finset.coe_image]
    have hx : Additive.toMul x ∈ Subgroup.closure (S : Set A) := hS ▸ Subgroup.mem_top _
    refine Subgroup.closure_induction
      (p := fun g _ => Additive.ofMul g ∈ Submodule.span ℤ (Additive.ofMul '' (S : Set A)))
      (fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩)
      (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun a _ ha => Submodule.neg_mem _ ha)
      hx
  have : NoZeroSMulDivisors ℤ (Additive A) := ⟨fun {r x} hrx => by
    by_contra h
    push Not at h
    have hr0 : r ≠ 0 := h.1
    have hx0 : x ≠ 0 := h.2
    have hpow : (Additive.toMul x) ^ r.natAbs = 1 := by
      have hzpow : (Additive.toMul x) ^ r = 1 := hrx
      cases Int.natAbs_eq r with
      | inl hpos =>
        have h1 : (Additive.toMul x) ^ (r.natAbs : ℤ) = 1 := by rwa [← hpos]
        exact_mod_cast h1
      | inr hneg =>
        have h1 : ((Additive.toMul x) ^ (r.natAbs : ℤ))⁻¹ = 1 := by
          rw [← zpow_neg, ← hneg]; exact hzpow
        have h2 : (Additive.toMul x) ^ (r.natAbs : ℤ) = 1 := inv_eq_one.mp h1
        exact_mod_cast h2
    exact htf (Additive.toMul x) hx0
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨r.natAbs, Int.natAbs_pos.mpr hr0, hpow⟩)⟩
  have : Module.IsTorsionFree ℤ (Additive A) := inferInstance
  have : Module.Free ℤ (Additive A) := Module.free_of_finite_type_torsion_free'
  let B := Module.Free.chooseBasis ℤ (Additive A)
  have : Fintype (Module.Free.ChooseBasisIndex ℤ (Additive A)) := Fintype.ofFinite _
  let d := Fintype.card (Module.Free.ChooseBasisIndex ℤ (Additive A))
  let eIdx : Module.Free.ChooseBasisIndex ℤ (Additive A) ≃ Fin d := Fintype.equivFin _
  let eLin : Additive A ≃ₗ[ℤ] (Fin d → ℤ) :=
    (B.equivFun).trans (LinearEquiv.funCongrLeft ℤ ℤ eIdx.symm)
  refine ⟨d, ⟨{
    toFun := fun a => Multiplicative.ofAdd (eLin (Additive.ofMul a))
    invFun := fun v => Additive.toMul (eLin.symm (Multiplicative.toAdd v))
    left_inv := fun a => by simp
    right_inv := fun v => by simp
    map_mul' := fun a b => by
      change Multiplicative.ofAdd (eLin (Additive.ofMul a + Additive.ofMul b)) = _
      rw [map_add]
      rfl
  }⟩⟩

/-! ## Section 4: Discrete polynomial antidifference over `ℚ` / `ℤ` -/

/-- For every `k : ℕ`, there exists `q : Polynomial ℚ` with `q.eval 0 = 0` and
`q.eval (t + 1) - q.eval t = t ^ k` for all `t : ℚ`. -/
lemma exists_poly_antidiff_pow :
    ∀ k : ℕ, ∃ q : Polynomial ℚ, q.eval 0 = 0 ∧ ∀ t : ℚ, q.eval (t + 1) - q.eval t = t ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨Polynomial.X, by simp, fun t => by simp⟩
    · choose qs hqs0 hqs_diff using fun j : Fin k => ih j.1 j.2
      let q : Polynomial ℚ :=
        Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) *
          (Polynomial.X ^ (k + 1) - ∑ j : Fin k, Polynomial.C ((Nat.choose (k + 1) j.1 : ℚ)) * qs j)
      refine ⟨q, ?_, ?_⟩
      · have heval_sum : ∀ (s : ℚ),
            Polynomial.eval s (∑ j : Fin k, Polynomial.C ((Nat.choose (k + 1) j.1 : ℚ)) * qs j) =
              ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * (qs j).eval s := by
          intro s
          change Polynomial.evalRingHom s _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by simp
        simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, heval_sum]
        rw [zero_pow (by omega : k + 1 ≠ 0)]
        have hsum0 : ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * (qs j).eval 0 = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hqs0 j, mul_zero]
        rw [hsum0]; ring
      · intro t
        have heval_sum : ∀ (s : ℚ),
            Polynomial.eval s (∑ j : Fin k, Polynomial.C ((Nat.choose (k + 1) j.1 : ℚ)) * qs j) =
              ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * (qs j).eval s := by
          intro s
          change Polynomial.evalRingHom s _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by simp
        simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, heval_sum]
        have hsub_sum :
            (∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * (qs j).eval (t + 1)) -
            (∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * (qs j).eval t) =
            ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * ((qs j).eval (t + 1) - (qs j).eval t) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hsub :
            ((t + 1) ^ (k + 1) - ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * (qs j).eval (t + 1)) -
            (t ^ (k + 1) - ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * (qs j).eval t) =
            ((t + 1) ^ (k + 1) - t ^ (k + 1)) -
              ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * ((qs j).eval (t + 1) - (qs j).eval t) := by
          linarith [hsub_sum]
        rw [← mul_sub, hsub]
        have hbin : (t + 1) ^ (k + 1) =
            t ^ (k + 1) + ((k + 1 : ℕ) : ℚ) * t ^ k +
              ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * t ^ j.1 := by
          rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right]
          have hfin : ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * t ^ j.1 =
              ∑ j ∈ Finset.range k, t ^ j * (Nat.choose (k + 1) j : ℚ) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hfin]
          ring
        have hdiff_sum : ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) *
            ((qs j).eval (t + 1) - (qs j).eval t) =
            ∑ j : Fin k, (Nat.choose (k + 1) j.1 : ℚ) * t ^ j.1 :=
          Finset.sum_congr rfl fun j _ => by rw [hqs_diff j t]
        rw [hdiff_sum, hbin]
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hne]
        ring

/-- Lift a univariate polynomial `q : Polynomial ℚ` into `MvPolynomial (ι ⊕ Unit) ℚ` in the
`Sum.inr ()` variable. -/
def liftUnitPoly {ι : Type*} (q : Polynomial ℚ) : MvPolynomial (ι ⊕ Unit) ℚ :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr ())) q

lemma eval_liftUnitPoly {ι : Type*} (q : Polynomial ℚ) (x : ι → ℚ) (t : ℚ) :
    MvPolynomial.eval (Sum.elim x (fun _ => t)) (liftUnitPoly q) = q.eval t := by
  unfold liftUnitPoly
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

/-- Discrete antidifference for multivariate rational polynomials in `(x, t) : (ι → ℚ) × ℚ`. -/
lemma exists_mvPoly_antidiff {ι : Type*} (P : MvPolynomial (ι ⊕ Unit) ℚ) :
    ∃ Q : MvPolynomial (ι ⊕ Unit) ℚ,
      (∀ x : ι → ℚ, MvPolynomial.eval (Sum.elim x (fun _ => 0)) Q = 0) ∧
      (∀ (x : ι → ℚ) (t : ℚ),
        MvPolynomial.eval (Sum.elim x (fun _ => t + 1)) Q -
          MvPolynomial.eval (Sum.elim x (fun _ => t)) Q =
        MvPolynomial.eval (Sum.elim x (fun _ => t)) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨Q₁, hQ₁0, hQ₁d⟩
    rcases ih₂ with ⟨Q₂, hQ₂0, hQ₂d⟩
    refine ⟨Q₁ + Q₂, fun x => by simp [hQ₁0, hQ₂0], fun x t => ?_⟩
    simp only [map_add]
    linarith [hQ₁d x t, hQ₂d x t]
  | monomial d a =>
    let k : ℕ := d (Sum.inr ())
    rcases exists_poly_antidiff_pow k with ⟨q, hq0, hqd⟩
    let dLeft : (ι ⊕ Unit) →₀ ℕ := d.erase (Sum.inr ())
    let Mleft : MvPolynomial (ι ⊕ Unit) ℚ := MvPolynomial.monomial dLeft a
    let Q : MvPolynomial (ι ⊕ Unit) ℚ := Mleft * liftUnitPoly q
    have hMleft_indep : ∀ (x : ι → ℚ) (t : ℚ),
        MvPolynomial.eval (Sum.elim x (fun _ => t)) Mleft =
          MvPolynomial.eval (Sum.elim x (fun _ => 0)) Mleft := by
      intro x t
      simp only [Mleft, MvPolynomial.eval_monomial]
      congr 1
      refine Finsupp.prod_congr fun u hu => ?_
      cases u with
      | inl i => rfl
      | inr u =>
        exfalso
        have : u = () := rfl
        subst this
        exact (Finsupp.mem_support_iff.mp hu) (Finsupp.erase_same)
    have hmon_split : ∀ (x : ι → ℚ) (t : ℚ),
        MvPolynomial.eval (Sum.elim x (fun _ => t)) (MvPolynomial.monomial d a) =
          MvPolynomial.eval (Sum.elim x (fun _ => 0)) Mleft * t ^ k := by
      intro x t
      have hd : d = dLeft + Finsupp.single (Sum.inr ()) k := by
        ext u
        cases u with
        | inl i => simp [dLeft, Finsupp.erase_ne]
        | inr u =>
          have : u = () := rfl
          subst this
          simp [dLeft, k]
      have hmul : MvPolynomial.monomial d a = Mleft * MvPolynomial.X (Sum.inr ()) ^ k := by
        rw [hd, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmul, map_mul, map_pow, MvPolynomial.eval_X, hMleft_indep x t]
      rfl
    refine ⟨Q, ?_, ?_⟩
    · intro x
      simp [Q, eval_liftUnitPoly, hq0]
    · intro x t
      simp only [Q, map_mul, eval_liftUnitPoly, hMleft_indep x (t + 1), hMleft_indep x t]
      rw [← mul_sub, hqd t, hmon_split x t]

/-- Antidifference applied to an integer-indexed sequence `f : (ι → ℤ) → ℤ → ℤ` vanishing at `0`. -/
lemma eq_eval_of_antidiff {ι : Type*} (f : (ι → ℤ) → ℤ → ℤ) (P : MvPolynomial (ι ⊕ Unit) ℚ)
    (hf0 : ∀ x, f x 0 = 0)
    (hdiff : ∀ (x : ι → ℤ) (m : ℤ),
      (f x (m + 1) : ℚ) - (f x m : ℚ) =
        MvPolynomial.eval (Sum.elim (fun i => (x i : ℚ)) (fun _ => (m : ℚ))) P) :
    ∃ Q : MvPolynomial (ι ⊕ Unit) ℚ, ∀ (x : ι → ℤ) (m : ℤ),
      MvPolynomial.eval (Sum.elim (fun i => (x i : ℚ)) (fun _ => (m : ℚ))) Q = (f x m : ℚ) := by
  rcases exists_mvPoly_antidiff P with ⟨Q, hQ0, hQd⟩
  refine ⟨Q, fun x m => ?_⟩
  induction m using Int.induction_on with
  | zero =>
    rw [hf0 x, Int.cast_zero]
    simpa using hQ0 (fun i => (x i : ℚ))
  | succ n ih =>
    have h1 := hQd (fun i => (x i : ℚ)) ((n : ℤ) : ℚ)
    have h2 := hdiff x (n : ℤ)
    have hcast : (fun _ : Unit => (((n : ℤ) + 1 : ℤ) : ℚ)) = (fun _ : Unit => ((n : ℤ) : ℚ) + 1) := by
      funext _; push_cast; ring
    rw [hcast]
    linarith
  | pred n ih =>
    have h1 := hQd (fun i => (x i : ℚ)) ((-(n : ℤ) - 1 : ℤ) : ℚ)
    have h2 := hdiff x (-(n : ℤ) - 1)
    have hadd : (-(n : ℤ) - 1 : ℤ) + 1 = -(n : ℤ) := by omega
    rw [hadd] at h2
    have hcast : (fun _ : Unit => ((-(n : ℤ) - 1 : ℤ) : ℚ) + 1) = (fun _ : Unit => ((-(n : ℤ) : ℤ) : ℚ)) := by
      funext _; push_cast; ring
    rw [hcast] at h1
    linarith

/-! ## Section 5: Central `ℤ`-series, normal forms, and Hall–Mal'cev polynomiality -/

lemma eval_aeval_poly {σ τ : Type*} (f : σ → MvPolynomial τ ℚ) (x : τ → ℚ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun s => MvPolynomial.eval x (f s)) p := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial d a =>
    simp only [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
      MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, Finsupp.prod, map_prod, map_pow]

lemma orderedBitProd_true_cons {G : Type*} [Group G] {n : ℕ} (g : G) (f : Fin n → G) :
    orderedBitProd (Fin.cons g f) (fun _ => true) = g * orderedBitProd f (fun _ => true) := by
  rw [orderedBitProd_true_eq_list_prod, orderedBitProd_true_eq_list_prod, List.ofFn_succ,
    List.prod_cons]
  rfl

lemma orderedBitProd_true_split {G : Type*} [Group G] :
    ∀ {n : ℕ} (k : ℕ) (f : Fin n → G),
      orderedBitProd f (fun _ => true) =
        orderedBitProd (fun i : Fin n => if i.1 < k then f i else 1) (fun _ => true) *
          orderedBitProd (fun i : Fin n => if k ≤ i.1 then f i else 1) (fun _ => true)
  | 0, _, _ => by simp [orderedBitProd]
  | n + 1, k, f => by
    simp only [orderedBitProd, ↓reduceIte, Fin.val_castSucc]
    rw [orderedBitProd_true_split k (fun i : Fin n => f i.castSucc)]
    by_cases h : n < k
    · have hge : ¬ k ≤ n := by omega
      simp only [h, ↓reduceIte, hge, mul_one]
      have hright :
          orderedBitProd (fun i : Fin n => if k ≤ i.1 then f i.castSucc else 1) (fun _ => true) = 1 := by
        have hcongr : (fun i : Fin n => if k ≤ i.1 then f i.castSucc else 1) = fun _ => 1 := by
          funext i
          have : ¬ k ≤ i.1 := by omega
          simp [this]
        rw [hcongr, orderedBitProd_true_one]
      simp [hright]
    · have hge : k ≤ n := by omega
      simp only [h, ↓reduceIte, hge, mul_one, mul_assoc]

lemma orderedBitProd_true_single {G : Type*} [Group G] :
    ∀ {n : ℕ} (j : Fin n) (g : G),
      orderedBitProd (fun i : Fin n => if i = j then g else 1) (fun _ => true) = g
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, g => by
    simp only [orderedBitProd, ↓reduceIte]
    by_cases hj : j = ⟨n, Nat.lt_succ_self n⟩
    · subst hj
      simp only [↓reduceIte]
      have hcongr : (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then g else 1) =
          fun _ => 1 := by
        funext i
        have : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [this]
      rw [hcongr, orderedBitProd_true_one, one_mul]
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h => hj h.symm
      simp only [hne, ↓reduceIte, mul_one]
      let j' : Fin n := ⟨j.1, by
        have := j.2
        have hne' : j.1 ≠ n := fun h => hj (Fin.ext h)
        omega⟩
      have hcongr : (fun i : Fin n => if i.castSucc = j then g else 1) =
          (fun i : Fin n => if i = j' then g else 1) := by
        funext i
        by_cases h : i = j'
        · subst h
          have hcast : j'.castSucc = j := Fin.ext rfl
          simp [hcast]
        · have hcast : i.castSucc ≠ j := fun h1 => h (Fin.ext (by
            have := congrArg Fin.val h1; simpa [j'] using this))
          simp [h, hcast]
      rw [hcongr, orderedBitProd_true_single j' g]

lemma orderedBitProd_true_split3 {G : Type*} [Group G] {n : ℕ} (j : Fin n) (f : Fin n → G) :
    orderedBitProd f (fun _ => true) =
      orderedBitProd (fun i : Fin n => if i.1 < j.1 then f i else 1) (fun _ => true) *
        f j *
        orderedBitProd (fun i : Fin n => if j.1 < i.1 then f i else 1) (fun _ => true) := by
  rw [orderedBitProd_true_split j.1 f,
    orderedBitProd_true_split (j.1 + 1) (fun i : Fin n => if j.1 ≤ i.1 then f i else 1),
    ← mul_assoc]
  congr 1
  · congr 1
    have hmid : (fun i : Fin n => if i.1 < j.1 + 1 then (if j.1 ≤ i.1 then f i else 1) else 1) =
        (fun i : Fin n => if i = j then f j else 1) := by
      funext i
      by_cases h : i = j
      · subst h; simp
      · have hne : i.1 ≠ j.1 := fun h1 => h (Fin.ext h1)
        by_cases hlt : i.1 < j.1 + 1
        · have : ¬ j.1 ≤ i.1 := by omega
          simp [h, hlt, this]
        · simp [h, hlt]
    rw [hmid, orderedBitProd_true_single]
  · refine orderedBitProd_true_congr fun i => ?_
    by_cases h : j.1 < i.1
    · have h1 : j.1 + 1 ≤ i.1 := by omega
      have h2 : j.1 ≤ i.1 := by omega
      simp [h, h1, h2]
    · have h1 : ¬ j.1 + 1 ≤ i.1 := by omega
      simp [h, h1]

/-- A central series `K = N_0 ≥ N_1 ≥ ... ≥ N_D = ⊥` with infinite cyclic quotients `N_i / N_{i+1} ≃ ℤ`
generated by `b i`. -/
structure CentralZSeries (D : ℕ) (K : Type u) [Group K] where
  N : Fin (D + 1) → Subgroup K
  N_zero : N 0 = ⊤
  N_last : N (Fin.last D) = ⊥
  N_anti : ∀ i : Fin D, N i.succ ≤ N i.castSucc
  N_normal : ∀ i : Fin (D + 1), (N i).Normal
  N_central : ∀ i : Fin D, ⁅(⊤ : Subgroup K), N i.castSucc⁆ ≤ N i.succ
  b : Fin D → K
  b_mem : ∀ i : Fin D, b i ∈ N i.castSucc
  b_quot_equiv : ∀ i : Fin D, ∀ x ∈ N i.castSucc, ∃! a : ℤ, (b i) ^ (-a) * x ∈ N i.succ

namespace CentralZSeries

lemma N_antitone {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K) :
    Antitone S.N := by
  intro i j hij
  have haux : ∀ k : ℕ, ∀ (a b : Fin (D + 1)), b.1 = a.1 + k → S.N b ≤ S.N a := by
    intro k
    induction k with
    | zero =>
      intro a b hab
      have : b = a := Fin.ext hab
      rw [this]
    | succ k ih =>
      intro a b hab
      let m : Fin D := ⟨a.1 + k, by omega⟩
      have hm1 : m.succ = b := Fin.ext (by simp [m, hab]; omega)
      have hm2 : m.castSucc.1 = a.1 + k := rfl
      exact (hm1 ▸ S.N_anti m).trans (ih a m.castSucc hm2)
  exact haux (j.1 - i.1) i j (by have : i.1 ≤ j.1 := hij; omega)

lemma b_mem_of_le {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K)
    {k : Fin (D + 1)} {j : Fin D} (h : k.1 ≤ j.1) : S.b j ∈ S.N k :=
  S.N_antitone (show k ≤ j.castSucc from h) (S.b_mem j)

/-- Restrict a `CentralZSeries (d + 1) K` to the normal subgroup `S.N 1`. -/
def tail {d : ℕ} {K : Type u} [Group K] (S : CentralZSeries (d + 1) K) :
    CentralZSeries d (S.N 1) where
  N k := (S.N k.succ).comap (S.N 1).subtype
  N_zero := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    exact hx
  N_last := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro ⟨x, hx⟩ hxlast
    have hx' : x ∈ S.N (Fin.last (d + 1)) := hxlast
    rw [S.N_last, Subgroup.mem_bot] at hx'
    exact Subtype.ext hx'
  N_anti i := fun x hx => S.N_anti i.succ hx
  N_normal k :=
    have := S.N_normal k.succ
    Subgroup.Normal.comap inferInstance (S.N 1).subtype
  N_central i := by
    have : (S.N i.succ.succ).Normal := S.N_normal i.succ.succ
    have : ((S.N i.succ.succ).comap (S.N 1).subtype).Normal :=
      Subgroup.Normal.comap inferInstance (S.N 1).subtype
    rw [Subgroup.commutator_le]
    rintro ⟨g, hg⟩ _ ⟨x, hx⟩ hxi
    show ⁅g, x⁆ ∈ S.N i.succ.succ
    exact S.N_central i.succ (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hxi)
  b i := ⟨S.b i.succ, S.b_mem_of_le (by simp)⟩
  b_mem i := S.b_mem i.succ
  b_quot_equiv i x hx := S.b_quot_equiv i.succ x.1 hx

/-- Normal-form coordinates `S.coord : K → (Fin D → ℤ)` defined recursively along the series. -/
def coord : {D : ℕ} → {K : Type u} → [Group K] → CentralZSeries D K → K → (Fin D → ℤ)
  | 0, _, _, _, _ => Fin.elim0
  | _ + 1, _, _, S, x =>
    let h0 : x ∈ S.N 0 := S.N_zero ▸ Subgroup.mem_top x
    let a0 : ℤ := (S.b_quot_equiv 0 x h0).choose
    let u : S.N 1 := ⟨(S.b 0) ^ (-a0) * x, (S.b_quot_equiv 0 x h0).choose_spec.1⟩
    Fin.cons a0 (S.tail.coord u)

lemma normal_form :
    ∀ {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K) (x : K),
      x = orderedBitProd (fun i => (S.b i) ^ (S.coord x i)) (fun _ => true)
  | 0, _, _, S, x => by
    have hx : x ∈ S.N (Fin.last 0) := by
      have : (Fin.last 0 : Fin (0 + 1)) = 0 := Fin.ext (by simp)
      rw [this, S.N_zero]; exact Subgroup.mem_top x
    rw [S.N_last, Subgroup.mem_bot] at hx
    simpa [orderedBitProd] using hx
  | _ + 1, _, _, S, x => by
    let h0 : x ∈ S.N 0 := S.N_zero ▸ Subgroup.mem_top x
    let a0 : ℤ := (S.b_quot_equiv 0 x h0).choose
    let u : S.N 1 := ⟨(S.b 0) ^ (-a0) * x, (S.b_quot_equiv 0 x h0).choose_spec.1⟩
    have hcons : (fun i => (S.b i) ^ (S.coord x i)) =
        Fin.cons ((S.b 0) ^ a0) (fun i => ((S.tail.b i).1) ^ (S.tail.coord u i)) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    rw [hcons, orderedBitProd_true_cons]
    have hu : u.1 = orderedBitProd (fun i => ((S.tail.b i).1) ^ (S.tail.coord u i)) (fun _ => true) := by
      have := congrArg (S.N 1).subtype (S.tail.normal_form u)
      rwa [map_orderedBitProd_true (S.N 1).subtype] at this
    rw [← hu]
    change x = (S.b 0) ^ a0 * ((S.b 0) ^ (-a0) * x)
    group

lemma orderedBitProd_mem_N {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K)
    (k : Fin (D + 1)) (f : Fin D → K) (hf : ∀ i : Fin D, f i ∈ S.N k) :
    orderedBitProd f (fun _ => true) ∈ S.N k := by
  rw [orderedBitProd_true_eq_list_prod]
  refine Subgroup.list_prod_mem (S.N k) fun g hg => ?_
  rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩
  exact hf i

lemma coord_orderedBitProd :
    ∀ {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K) (v : Fin D → ℤ),
      S.coord (orderedBitProd (fun i => (S.b i) ^ (v i)) (fun _ => true)) = v
  | 0, _, _, _, v => Subsingleton.elim _ _
  | d + 1, _, _, S, v => by
    let x := orderedBitProd (fun i => (S.b i) ^ (v i)) (fun _ => true)
    let y := orderedBitProd (fun i : Fin d => (S.b i.succ) ^ (v i.succ)) (fun _ => true)
    have hx : x = (S.b 0) ^ (v 0) * y := by
      have hcons : (fun i => (S.b i) ^ (v i)) =
          Fin.cons ((S.b 0) ^ (v 0)) (fun i : Fin d => (S.b i.succ) ^ (v i.succ)) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      change orderedBitProd _ _ = _
      rw [hcons, orderedBitProd_true_cons]
    have hy : y ∈ S.N 1 := by
      dsimp only [y]
      rw [orderedBitProd_true_eq_list_prod]
      refine Subgroup.list_prod_mem (S.N 1) fun g hg => ?_
      rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩
      exact Subgroup.zpow_mem (S.N 1) (S.b_mem_of_le (by simp)) _
    have hmem : (S.b 0) ^ (-(v 0)) * x ∈ S.N 1 := by
      rw [hx, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      exact hy
    let h0 : x ∈ S.N 0 := S.N_zero ▸ Subgroup.mem_top x
    let a0 : ℤ := (S.b_quot_equiv 0 x h0).choose
    let u : S.N 1 := ⟨(S.b 0) ^ (-a0) * x, (S.b_quot_equiv 0 x h0).choose_spec.1⟩
    have ha0 : a0 = v 0 :=
      (S.b_quot_equiv 0 x h0).choose_spec.2 (v 0) hmem |>.symm
    have hu : u = orderedBitProd (fun i : Fin d => (S.tail.b i) ^ (v i.succ)) (fun _ => true) := by
      apply Subtype.ext
      change (S.b 0) ^ (-a0) * x = (S.N 1).subtype _
      rw [ha0, hx, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul,
        map_orderedBitProd_true (S.N 1).subtype]
      rfl
    change Fin.cons a0 (S.tail.coord u) = v
    rw [ha0, hu, S.tail.coord_orderedBitProd (fun i => v i.succ)]
    funext i
    refine Fin.cases rfl (fun _ => rfl) i

lemma coord_bijective {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K) :
    Function.Bijective S.coord := by
  refine ⟨fun x y hxy => ?_, fun v => ⟨_, S.coord_orderedBitProd v⟩⟩
  rw [S.normal_form x, S.normal_form y, hxy]

lemma coord_one {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K) (i : Fin D) :
    S.coord 1 i = 0 := by
  have h1 : (1 : K) = orderedBitProd (fun j => (S.b j) ^ (0 : ℤ)) (fun _ => true) := by
    simp [orderedBitProd_true_one]
  conv_lhs => rw [h1]
  rw [S.coord_orderedBitProd]

lemma mem_N_iff :
    ∀ {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K) (k : Fin (D + 1)) (x : K),
      x ∈ S.N k ↔ ∀ i : Fin D, i.1 < k.1 → S.coord x i = 0
  | 0, _, _, S, k, x => by
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    simp [S.N_zero]
  | d + 1, _, _, S, k, x => by
    refine Fin.cases ?_ ?_ k
    · simp [S.N_zero]
    · intro k'
      let h0 : x ∈ S.N 0 := S.N_zero ▸ Subgroup.mem_top x
      let a0 : ℤ := (S.b_quot_equiv 0 x h0).choose
      let u : S.N 1 := ⟨(S.b 0) ^ (-a0) * x, (S.b_quot_equiv 0 x h0).choose_spec.1⟩
      constructor
      · intro hx i
        have hx1 : x ∈ S.N 1 := S.N_antitone (show (1 : Fin (d + 2)) ≤ k'.succ by
          change 1 ≤ k'.1 + 1; omega) hx
        have ha0 : a0 = 0 := by
          have hmem0 : (S.b 0) ^ (-(0 : ℤ)) * x ∈ S.N 1 := by simpa using hx1
          exact ((S.b_quot_equiv 0 x h0).choose_spec.2 0 hmem0).symm
        have hu : u ∈ S.tail.N k' := by
          show (S.b 0) ^ (-a0) * x ∈ S.N k'.succ
          simpa [ha0] using hx
        refine Fin.cases ?_ ?_ i
        · intro _; exact ha0
        · intro j hi
          have hj : j.1 < k'.1 := by
            change j.1 + 1 < k'.1 + 1 at hi; omega
          exact (S.tail.mem_N_iff k' u).mp hu j hj
      · intro hall
        have ha0 : a0 = 0 := hall 0 (by simp)
        have hu_all : ∀ j : Fin d, j.1 < k'.1 → S.tail.coord u j = 0 := fun j hj =>
          hall j.succ (by change j.1 + 1 < k'.1 + 1; omega)
        have hu : u ∈ S.tail.N k' := (S.tail.mem_N_iff k' u).mpr hu_all
        have hx : (S.b 0) ^ (-a0) * x ∈ S.N k'.succ := hu
        simpa [ha0] using hx

/-- Prefix of the normal form of `x` strictly before index `k`. -/
def pref {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K) (k : ℕ) (x : K) : K :=
  orderedBitProd (fun i : Fin D => if i.1 < k then (S.b i) ^ (S.coord x i) else 1) (fun _ => true)

lemma coord_pref {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K) (k : ℕ) (x : K) (i : Fin D) :
    S.coord (S.pref k x) i = if i.1 < k then S.coord x i else 0 := by
  have h : S.pref k x =
      orderedBitProd (fun j : Fin D => (S.b j) ^ (if j.1 < k then S.coord x j else 0)) (fun _ => true) := by
    unfold pref
    refine orderedBitProd_true_congr fun j => ?_
    split_ifs <;> simp
  rw [h, S.coord_orderedBitProd]

/-- Triangularity of multiplication in a central `ℤ`-series. -/
lemma coord_mul_eq_pref_add {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K)
    (x y : K) (i : Fin D) :
    S.coord (x * y) i =
      S.coord (S.pref i.1 x * S.pref i.1 y) i + S.coord x i + S.coord y i := by
  have : (S.N i.succ).Normal := S.N_normal i.succ
  let π := QuotientGroup.mk' (S.N i.succ)
  have hsplit : ∀ w : K,
      π w = π (S.pref i.1 w) * (π (S.b i)) ^ (S.coord w i) := by
    intro w
    have hnf := S.normal_form w
    rw [orderedBitProd_true_split3 i] at hnf
    have hsuf : orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord w j) else 1)
        (fun _ => true) ∈ S.N i.succ := by
      refine S.orderedBitProd_mem_N i.succ _ fun j => ?_
      split_ifs with hj
      · exact Subgroup.zpow_mem _ (S.b_mem_of_le (by change i.1 + 1 ≤ j.1; omega)) _
      · exact Subgroup.one_mem _
    have h1 : π (orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord w j) else 1)
        (fun _ => true)) = 1 := (mk'_eq_one_iff (S.N i.succ) _).mpr hsuf
    calc π w = π (S.pref i.1 w * (S.b i) ^ (S.coord w i) *
          orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord w j) else 1)
            (fun _ => true)) := congrArg π hnf
      _ = π (S.pref i.1 w) * (π (S.b i)) ^ (S.coord w i) * 1 := by
            rw [map_mul, map_mul, map_zpow, h1]
      _ = π (S.pref i.1 w) * (π (S.b i)) ^ (S.coord w i) := mul_one _
  have hcentral : ∀ q : K ⧸ S.N i.succ, Commute q (π (S.b i)) := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
    rw [← commutatorElement_eq_one_iff_commute]
    change ⁅π g, π (S.b i)⁆ = 1
    rw [← map_commutatorElement]
    exact (mk'_eq_one_iff (S.N i.succ) _).mpr
      (S.N_central i (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (S.b_mem i)))
  let z := S.pref i.1 x * S.pref i.1 y
  have hxy_pi : π (x * y) =
      π (S.pref i.1 z * (S.b i) ^ (S.coord z i + S.coord x i + S.coord y i)) := by
    rw [map_mul, hsplit x, hsplit y, map_mul, map_zpow]
    have hcomm : Commute (π (S.pref i.1 y)) ((π (S.b i)) ^ (S.coord x i)) :=
      (hcentral (π (S.pref i.1 y))).zpow_right (S.coord x i)
    calc π (S.pref i.1 x) * π (S.b i) ^ S.coord x i * (π (S.pref i.1 y) * π (S.b i) ^ S.coord y i)
        = π (S.pref i.1 x) * (π (S.b i) ^ S.coord x i * π (S.pref i.1 y)) * π (S.b i) ^ S.coord y i := by
            group
      _ = π (S.pref i.1 x) * (π (S.pref i.1 y) * π (S.b i) ^ S.coord x i) * π (S.b i) ^ S.coord y i := by
            rw [hcomm.symm.eq]
      _ = π z * (π (S.b i) ^ S.coord x i * π (S.b i) ^ S.coord y i) := by
            simp only [z, map_mul]; group
      _ = π (S.pref i.1 z) * π (S.b i) ^ S.coord z i *
            (π (S.b i) ^ S.coord x i * π (S.b i) ^ S.coord y i) := by
            rw [hsplit z]
      _ = π (S.pref i.1 z) * π (S.b i) ^ (S.coord z i + S.coord x i + S.coord y i) := by
            rw [zpow_add, zpow_add]; group
  let w := S.pref i.1 z * (S.b i) ^ (S.coord z i + S.coord x i + S.coord y i)
  have hmem : w⁻¹ * (x * y) ∈ S.N i.succ := by
    rw [← mk'_eq_one_iff (S.N i.succ), map_mul, map_inv, hxy_pi, inv_mul_cancel]
  let r := w⁻¹ * (x * y)
  have hr_zero : ∀ j : Fin D, j.1 < i.1 + 1 → S.coord r j = 0 := (S.mem_N_iff i.succ r).mp hmem
  have hr_eq : r = orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord r j) else 1)
      (fun _ => true) := by
    conv_lhs => rw [S.normal_form r]
    refine orderedBitProd_true_congr fun j => ?_
    split_ifs with hj
    · rfl
    · have : j.1 < i.1 + 1 := by omega
      rw [hr_zero j this, zpow_zero]
  let v : Fin D → ℤ := fun j =>
    if j.1 < i.1 then S.coord z j
    else if j = i then S.coord z i + S.coord x i + S.coord y i
    else S.coord r j
  have hprod : x * y = orderedBitProd (fun j : Fin D => (S.b j) ^ (v j)) (fun _ => true) := by
    rw [orderedBitProd_true_split3 i]
    have h1 : orderedBitProd (fun j : Fin D => if j.1 < i.1 then (S.b j) ^ (v j) else 1) (fun _ => true) =
        S.pref i.1 z := by
      unfold pref
      refine orderedBitProd_true_congr fun j => ?_
      by_cases hj : j.1 < i.1
      · have hj' : j < i := hj
        simp [v, hj, hj']
      · simp [hj]
    have h2 : (S.b i) ^ (v i) = (S.b i) ^ (S.coord z i + S.coord x i + S.coord y i) := by
      simp [v]
    have h3 : orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (v j) else 1) (fun _ => true) = r := by
      rw [hr_eq]
      refine orderedBitProd_true_congr fun j => ?_
      by_cases hj : i.1 < j.1
      · have h1' : ¬ j < i := not_lt.mpr (le_of_lt (show i < j from hj))
        have h2' : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
        simp [v, hj, h1', h2']
      · simp [hj]
    rw [h1, h2, h3]
    dsimp only [r, w]
    group
  rw [hprod, S.coord_orderedBitProd]
  simp [v, z]

/-- Triangularity of a filtration-preserving automorphism acting trivially on quotients. -/
lemma coord_aut_eq_pref_add {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K)
    (φ : K →* K) (hφN : ∀ k : Fin (D + 1), ∀ x ∈ S.N k, φ x ∈ S.N k)
    (hφtriv : ∀ i : Fin D, (S.b i)⁻¹ * φ (S.b i) ∈ S.N i.succ) (x : K) (i : Fin D) :
    S.coord (φ x) i = S.coord (φ (S.pref i.1 x)) i + S.coord x i := by
  have : (S.N i.succ).Normal := S.N_normal i.succ
  let π := QuotientGroup.mk' (S.N i.succ)
  have hφb : π (φ (S.b i)) = π (S.b i) := by
    have h1 : π ((S.b i)⁻¹ * φ (S.b i)) = 1 := (mk'_eq_one_iff (S.N i.succ) _).mpr (hφtriv i)
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  have hsplit : ∀ w : K,
      π w = π (S.pref i.1 w) * (π (S.b i)) ^ (S.coord w i) := by
    intro w
    have hnf := S.normal_form w
    rw [orderedBitProd_true_split3 i] at hnf
    have hsuf : orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord w j) else 1)
        (fun _ => true) ∈ S.N i.succ := by
      refine S.orderedBitProd_mem_N i.succ _ fun j => ?_
      split_ifs with hj
      · exact Subgroup.zpow_mem _ (S.b_mem_of_le (by change i.1 + 1 ≤ j.1; omega)) _
      · exact Subgroup.one_mem _
    have h1 : π (orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord w j) else 1)
        (fun _ => true)) = 1 := (mk'_eq_one_iff (S.N i.succ) _).mpr hsuf
    calc π w = π (S.pref i.1 w * (S.b i) ^ (S.coord w i) *
          orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord w j) else 1)
            (fun _ => true)) := congrArg π hnf
      _ = π (S.pref i.1 w) * (π (S.b i)) ^ (S.coord w i) * 1 := by
            rw [map_mul, map_mul, map_zpow, h1]
      _ = π (S.pref i.1 w) * (π (S.b i)) ^ (S.coord w i) := mul_one _
  let z := φ (S.pref i.1 x)
  have hφx_pi : π (φ x) = π (S.pref i.1 z * (S.b i) ^ (S.coord z i + S.coord x i)) := by
    have hnf := S.normal_form x
    rw [orderedBitProd_true_split3 i] at hnf
    have hsuf : orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord x j) else 1)
        (fun _ => true) ∈ S.N i.succ := by
      refine S.orderedBitProd_mem_N i.succ _ fun j => ?_
      split_ifs with hj
      · exact Subgroup.zpow_mem _ (S.b_mem_of_le (by change i.1 + 1 ≤ j.1; omega)) _
      · exact Subgroup.one_mem _
    have h1 : π (φ (orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord x j) else 1)
        (fun _ => true))) = 1 := (mk'_eq_one_iff (S.N i.succ) _).mpr (hφN i.succ _ hsuf)
    calc π (φ x) = π (φ (S.pref i.1 x * (S.b i) ^ (S.coord x i) *
          orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord x j) else 1)
            (fun _ => true))) := congrArg (fun g => π (φ g)) hnf
      _ = π z * (π (φ (S.b i))) ^ (S.coord x i) * 1 := by
            rw [map_mul, map_mul, map_mul, map_mul, map_zpow, map_zpow, h1]
      _ = π (S.pref i.1 z) * π (S.b i) ^ S.coord z i * π (S.b i) ^ S.coord x i := by
            rw [mul_one, hφb, hsplit z]
      _ = π (S.pref i.1 z * (S.b i) ^ (S.coord z i + S.coord x i)) := by
            rw [map_mul, map_zpow, zpow_add]; group
  let w := S.pref i.1 z * (S.b i) ^ (S.coord z i + S.coord x i)
  have hmem : w⁻¹ * φ x ∈ S.N i.succ := by
    rw [← mk'_eq_one_iff (S.N i.succ), map_mul, map_inv, hφx_pi, inv_mul_cancel]
  let r := w⁻¹ * φ x
  have hr_zero : ∀ j : Fin D, j.1 < i.1 + 1 → S.coord r j = 0 := (S.mem_N_iff i.succ r).mp hmem
  have hr_eq : r = orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (S.coord r j) else 1)
      (fun _ => true) := by
    conv_lhs => rw [S.normal_form r]
    refine orderedBitProd_true_congr fun j => ?_
    split_ifs with hj
    · rfl
    · rw [hr_zero j (by omega), zpow_zero]
  let v : Fin D → ℤ := fun j =>
    if j.1 < i.1 then S.coord z j
    else if j = i then S.coord z i + S.coord x i
    else S.coord r j
  have hprod : φ x = orderedBitProd (fun j : Fin D => (S.b j) ^ (v j)) (fun _ => true) := by
    rw [orderedBitProd_true_split3 i]
    have h1 : orderedBitProd (fun j : Fin D => if j.1 < i.1 then (S.b j) ^ (v j) else 1) (fun _ => true) =
        S.pref i.1 z := by
      unfold pref
      refine orderedBitProd_true_congr fun j => ?_
      by_cases hj : j.1 < i.1
      · have hj' : j < i := hj
        simp [v, hj, hj']
      · simp [hj]
    have h2 : (S.b i) ^ (v i) = (S.b i) ^ (S.coord z i + S.coord x i) := by
      simp [v]
    have h3 : orderedBitProd (fun j : Fin D => if i.1 < j.1 then (S.b j) ^ (v j) else 1) (fun _ => true) = r := by
      rw [hr_eq]
      refine orderedBitProd_true_congr fun j => ?_
      by_cases hj : i.1 < j.1
      · have h1' : ¬ j < i := not_lt.mpr (le_of_lt (show i < j from hj))
        have h2' : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
        simp [v, hj, h1', h2']
      · simp [hj]
    rw [h1, h2, h3]
    dsimp only [r, w]
    group
  rw [hprod, S.coord_orderedBitProd]
  simp [v, z]

/-- Helper: given polynomial multiplication on `S`, any `powPoly` exists by antidifference. -/
lemma exists_powPoly_of_mulPoly {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K)
    (mulPoly : Fin D → MvPolynomial (Fin D ⊕ Fin D) ℚ)
    (hmul : ∀ x y i,
      MvPolynomial.eval (Sum.elim (fun j => (S.coord x j : ℚ)) (fun j => (S.coord y j : ℚ)))
        (mulPoly i) = (S.coord (x * y) i : ℚ)) :
    ∃ powPoly : Fin D → MvPolynomial (Fin D ⊕ Unit) ℚ,
      ∀ x (m : ℤ) i,
        MvPolynomial.eval (Sum.elim (fun j => (S.coord x j : ℚ)) (fun _ => (m : ℚ)))
          (powPoly i) = (S.coord (x ^ m) i : ℚ) := by
  classical
  have hstrong : ∀ k : ℕ, k ≤ D →
      ∃ ps : (i : Fin D) → i.1 < k → MvPolynomial (Fin D ⊕ Unit) ℚ,
        ∀ (i : Fin D) (hi : i.1 < k) (x : K) (m : ℤ),
          MvPolynomial.eval (Sum.elim (fun j => (S.coord x j : ℚ)) (fun _ => (m : ℚ)))
            (ps i hi) = (S.coord (x ^ m) i : ℚ) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨ps, hps⟩
      let i₀ : Fin D := ⟨k, hk⟩
      let subst : Fin D ⊕ Fin D → MvPolynomial (Fin D ⊕ Unit) ℚ :=
        Sum.elim
          (fun j => if hj : j.1 < k then ps j hj else 0)
          (fun j => if j.1 < k then MvPolynomial.X (Sum.inl j) else 0)
      let Pstep : MvPolynomial (Fin D ⊕ Unit) ℚ :=
        MvPolynomial.aeval subst (mulPoly i₀) + MvPolynomial.X (Sum.inl i₀)
      let f : (Fin D → ℤ) → ℤ → ℤ := fun v m =>
        S.coord ((orderedBitProd (fun j => (S.b j) ^ (v j)) (fun _ => true)) ^ m) i₀
      have hf0 : ∀ v, f v 0 = 0 := fun v => by simp [f, S.coord_one]
      have hdiff : ∀ (v : Fin D → ℤ) (m : ℤ),
          (f v (m + 1) : ℚ) - (f v m : ℚ) =
            MvPolynomial.eval (Sum.elim (fun j => (v j : ℚ)) (fun _ => (m : ℚ))) Pstep := by
        intro v m
        let x := orderedBitProd (fun j => (S.b j) ^ (v j)) (fun _ => true)
        have hxv : S.coord x = v := S.coord_orderedBitProd v
        have h1 : x ^ (m + 1) = x ^ m * x := zpow_add_one x m
        have htri := S.coord_mul_eq_pref_add (x ^ m) x i₀
        have hsub : (f v (m + 1) : ℚ) - (f v m : ℚ) =
            (S.coord (S.pref k (x ^ m) * S.pref k x) i₀ : ℚ) + (S.coord x i₀ : ℚ) := by
          change (S.coord (x ^ (m + 1)) i₀ : ℚ) - (S.coord (x ^ m) i₀ : ℚ) = _
          rw [h1, htri]
          push_cast; ring
        rw [hsub]
        dsimp only [Pstep]
        rw [map_add, MvPolynomial.eval_X, eval_aeval_poly]
        have hsum : (fun u => MvPolynomial.eval (Sum.elim (fun j => (v j : ℚ)) (fun _ => (m : ℚ))) (subst u)) =
            Sum.elim (fun j => (S.coord (S.pref k (x ^ m)) j : ℚ))
                     (fun j => (S.coord (S.pref k x) j : ℚ)) := by
          funext u
          cases u with
          | inl j =>
            simp only [subst, Sum.elim_inl]
            rw [S.coord_pref]
            split_ifs with hj
            · rw [← hxv, hps j hj x m]
            · simp
          | inr j =>
            simp only [subst, Sum.elim_inr]
            rw [S.coord_pref]
            split_ifs with hj
            · simp [hxv]
            · simp
        rw [hsum, hmul (S.pref k (x ^ m)) (S.pref k x) i₀]
        simp [hxv]
      rcases eq_eval_of_antidiff f Pstep hf0 hdiff with ⟨Q, hQ⟩
      refine ⟨fun i hi => if hlt : i.1 < k then ps i hlt else Q, fun i hi x m => ?_⟩
      dsimp only
      split_ifs with hlt
      · exact hps i hlt x m
      · have hi_eq : i = i₀ := Fin.ext (by change i.1 = k; omega)
        subst hi_eq
        have h := hQ (S.coord x) m
        simpa [f, ← S.normal_form x] using h
  rcases hstrong D (le_refl D) with ⟨ps, hps⟩
  exact ⟨fun i => ps i i.2, fun x m i => hps i i.2 x m⟩

/-- Hall–Mal'cev polynomiality: every `CentralZSeries D K` has polynomial multiplication,
inversion, and integer exponentiation. -/
theorem exists_polys :
    ∀ {D : ℕ} {K : Type u} [Group K] (S : CentralZSeries D K),
      ∃ (mulPoly : Fin D → MvPolynomial (Fin D ⊕ Fin D) ℚ)
        (invPoly : Fin D → MvPolynomial (Fin D) ℚ)
        (powPoly : Fin D → MvPolynomial (Fin D ⊕ Unit) ℚ),
        (∀ x y i,
          MvPolynomial.eval (Sum.elim (fun j => (S.coord x j : ℚ)) (fun j => (S.coord y j : ℚ)))
            (mulPoly i) = (S.coord (x * y) i : ℚ)) ∧
        (∀ x i,
          MvPolynomial.eval (fun j => (S.coord x j : ℚ)) (invPoly i) = (S.coord x⁻¹ i : ℚ)) ∧
        (∀ x (m : ℤ) i,
          MvPolynomial.eval (Sum.elim (fun j => (S.coord x j : ℚ)) (fun _ => (m : ℚ)))
            (powPoly i) = (S.coord (x ^ m) i : ℚ))
  | 0, _, _, _ =>
    ⟨Fin.elim0, Fin.elim0, Fin.elim0,
      fun _ _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | d + 1, K, _, S => by
    classical
    rcases exists_polys S.tail with ⟨mulH, invH, powH, hmulH, hinvH, hpowH⟩
    have : (S.N 1).Normal := S.N_normal 1
    -- Step 1: Conjugation automorphism `conjAct t : S.N 1 →* S.N 1` by `(S.b 0) ^ t`
    let conjAct (t : ℤ) : S.N 1 →* S.N 1 :=
      { toFun := fun u => ⟨(S.b 0) ^ t * u.1 * ((S.b 0) ^ t)⁻¹,
          (S.N_normal 1).conj_mem _ u.2 _⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun u v => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    let φ : S.N 1 →* S.N 1 := conjAct 1
    have hφ_eq : ∀ u : S.N 1, (φ u).1 = S.b 0 * u.1 * (S.b 0)⁻¹ := fun u => by
      simp [φ, conjAct]
    have hφN : ∀ k : Fin (d + 1), ∀ u ∈ S.tail.N k, φ u ∈ S.tail.N k := by
      intro k u hu
      show (φ u).1 ∈ S.N k.succ
      rw [hφ_eq]
      exact (S.N_normal k.succ).conj_mem _ hu _
    have hφtriv : ∀ i : Fin d, (S.tail.b i)⁻¹ * φ (S.tail.b i) ∈ S.tail.N i.succ := by
      intro i
      change (S.b i.succ)⁻¹ * (φ (S.tail.b i)).1 ∈ S.N i.succ.succ
      rw [hφ_eq]
      have hcomm : ⁅S.b 0, S.b i.succ⁆ ∈ S.N i.succ.succ :=
        S.N_central i.succ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (S.b_mem i.succ))
      have hconj : (S.b i.succ)⁻¹ * ⁅S.b 0, S.b i.succ⁆ * S.b i.succ ∈ S.N i.succ.succ :=
        (S.N_normal i.succ.succ).conj_mem' _ hcomm _
      have hb_eq : (S.tail.b i).1 = S.b i.succ := rfl
      rw [hb_eq]
      have heq : (S.b i.succ)⁻¹ * (S.b 0 * S.b i.succ * (S.b 0)⁻¹) =
          (S.b i.succ)⁻¹ * ⁅S.b 0, S.b i.succ⁆ * S.b i.succ := by
        simp [commutatorElement_def]; group
      rwa [heq]
    -- Step 2: For any `k ≤ d`, `u ↦ S.tail.coord (φ (S.tail.pref k u))` is polynomial in `u_0..u_{k-1}`
    have hφ_pref_poly : ∀ (k : ℕ), k ≤ d →
        ∃ Q : Fin d → MvPolynomial (Fin d) ℚ,
          (∀ (i : Fin d) (u : S.N 1),
            MvPolynomial.eval (fun j => if j.1 < k then (S.tail.coord u j : ℚ) else 0) (Q i) =
              (S.tail.coord (φ (S.tail.pref k u)) i : ℚ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ => 0, fun i u => ?_⟩
        have hpref0 : S.tail.pref 0 u = 1 := by
          unfold pref
          have : (fun j : Fin d => if j.1 < 0 then (S.tail.b j) ^ (S.tail.coord u j) else 1) =
              fun _ => 1 := funext fun j => by simp
          rw [this, orderedBitProd_true_one]
        rw [hpref0, map_one, S.tail.coord_one]
        simp
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨Qprev, hQprev⟩
        let j₀ : Fin d := ⟨k, hk⟩
        -- `φ (S.tail.b j₀) ^ m` has polynomial coordinates in `m` via `powH`
        let powFj : Fin d → MvPolynomial (Fin d) ℚ := fun i =>
          MvPolynomial.aeval
            (Sum.elim (fun r => MvPolynomial.C (S.tail.coord (φ (S.tail.b j₀)) r : ℚ))
                      (fun _ => MvPolynomial.X j₀))
            (powH i)
        have hpowFj : ∀ (i : Fin d) (u : S.N 1),
            MvPolynomial.eval (fun j => if j.1 < k + 1 then (S.tail.coord u j : ℚ) else 0) (powFj i) =
              (S.tail.coord ((φ (S.tail.b j₀)) ^ (S.tail.coord u j₀)) i : ℚ) := by
          intro i u
          simp only [powFj, eval_aeval_poly]
          have harg : (fun u' : Fin d ⊕ Unit => MvPolynomial.eval
              (fun j => if j.1 < k + 1 then (S.tail.coord u j : ℚ) else 0)
              (Sum.elim (fun r => MvPolynomial.C (S.tail.coord (φ (S.tail.b j₀)) r : ℚ))
                        (fun _ : Unit => MvPolynomial.X j₀) u')) =
              Sum.elim (fun r => (S.tail.coord (φ (S.tail.b j₀)) r : ℚ))
                       (fun _ : Unit => (S.tail.coord u j₀ : ℚ)) := by
            funext u'
            cases u' with
            | inl r => simp
            | inr _ =>
              have hj₀ : j₀.1 < k + 1 := Nat.lt_succ_self k
              simp only [Sum.elim_inr, MvPolynomial.eval_X, hj₀, ↓reduceIte]
          rw [harg, hpowH]
        -- Restrict `Qprev` to variables `< k` so evaluating on `< k + 1` gives same result
        let Qprev_cut : Fin d → MvPolynomial (Fin d) ℚ := fun i =>
          MvPolynomial.aeval (fun j => if j.1 < k then MvPolynomial.X j else 0) (Qprev i)
        have hQprev_cut : ∀ (i : Fin d) (u : S.N 1),
            MvPolynomial.eval (fun j => if j.1 < k + 1 then (S.tail.coord u j : ℚ) else 0) (Qprev_cut i) =
              (S.tail.coord (φ (S.tail.pref k u)) i : ℚ) := by
          intro i u
          simp only [Qprev_cut, eval_aeval_poly]
          have harg : (fun j => MvPolynomial.eval
              (fun r => if r.1 < k + 1 then (S.tail.coord u r : ℚ) else 0)
              (if j.1 < k then MvPolynomial.X j else 0)) =
              (fun j => if j.1 < k then (S.tail.coord u j : ℚ) else 0) := by
            funext j
            by_cases h1 : j.1 < k
            · have h2 : j.1 < k + 1 := Nat.lt_succ_of_lt h1
              simp only [h1, h2, ↓reduceIte, MvPolynomial.eval_X]
            · simp [h1]
          rw [harg, hQprev]
        refine ⟨fun i => MvPolynomial.aeval (Sum.elim Qprev_cut powFj) (mulH i), fun i u => ?_⟩
        simp only [eval_aeval_poly]
        have harg : (fun u' => MvPolynomial.eval
            (fun r => if r.1 < k + 1 then (S.tail.coord u r : ℚ) else 0)
            (Sum.elim Qprev_cut powFj u')) =
            Sum.elim (fun r => (S.tail.coord (φ (S.tail.pref k u)) r : ℚ))
                     (fun r => (S.tail.coord ((φ (S.tail.b j₀)) ^ (S.tail.coord u j₀)) r : ℚ)) := by
          funext u'
          cases u' with
          | inl r => exact hQprev_cut r u
          | inr r => exact hpowFj r u
        rw [harg, hmulH]
        have hpref_succ : S.tail.pref (k + 1) u = S.tail.pref k u * (S.tail.b j₀) ^ (S.tail.coord u j₀) := by
          unfold pref
          rw [orderedBitProd_true_split k]
          congr 1
          · refine orderedBitProd_true_congr fun j => ?_
            by_cases h1 : j.1 < k
            · have h2 : j.1 < k + 1 := Nat.lt_succ_of_lt h1
              simp only [h1, h2, ↓reduceIte]
            · simp [h1]
          · have hcongr : (fun j : Fin d => if k ≤ j.1 then
                (if j.1 < k + 1 then (S.tail.b j) ^ (S.tail.coord u j) else 1) else 1) =
                (fun j : Fin d => if j = j₀ then (S.tail.b j₀) ^ (S.tail.coord u j₀) else 1) := by
              funext j
              by_cases h : j = j₀
              · subst h; simp [j₀]
              · have hne : j.1 ≠ k := fun h1 => h (Fin.ext h1)
                split_ifs with h1 h2 <;> try rfl
                exfalso; omega
            rw [hcongr, orderedBitProd_true_single]
        rw [hpref_succ, map_mul, map_zpow]
    -- Step 3: Polynomiality of `conjAct t u` in `(S.tail.coord u, t)` by strong induction on `i < d`
    have hconj_strong : ∀ k : ℕ, k ≤ d →
        ∃ cs : (i : Fin d) → i.1 < k → MvPolynomial (Fin d ⊕ Unit) ℚ,
          ∀ (i : Fin d) (hi : i.1 < k) (u : S.N 1) (t : ℤ),
            MvPolynomial.eval (Sum.elim (fun j => (S.tail.coord u j : ℚ)) (fun _ => (t : ℚ)))
              (cs i hi) = (S.tail.coord (conjAct t u) i : ℚ) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨cs, hcs⟩
        rcases hφ_pref_poly k (by omega) with ⟨Qpref, hQpref⟩
        let i₀ : Fin d := ⟨k, hk⟩
        let Pstep : MvPolynomial (Fin d ⊕ Unit) ℚ :=
          MvPolynomial.aeval (fun j => if hj : j.1 < k then cs j hj else 0) (Qpref i₀)
        let f : (Fin d → ℤ) → ℤ → ℤ := fun v t =>
          let u : S.N 1 := orderedBitProd (fun j => (S.tail.b j) ^ (v j)) (fun _ => true)
          S.tail.coord (conjAct t u) i₀ - v i₀
        have hf0 : ∀ v, f v 0 = 0 := fun v => by
          dsimp only [f]
          have h0 : conjAct 0 (orderedBitProd (fun j => (S.tail.b j) ^ (v j)) (fun _ => true)) =
              orderedBitProd (fun j => (S.tail.b j) ^ (v j)) (fun _ => true) :=
            Subtype.ext (by simp [conjAct])
          rw [h0, S.tail.coord_orderedBitProd, sub_self]
        have hdiff : ∀ (v : Fin d → ℤ) (t : ℤ),
            (f v (t + 1) : ℚ) - (f v t : ℚ) =
              MvPolynomial.eval (Sum.elim (fun j => (v j : ℚ)) (fun _ => (t : ℚ))) Pstep := by
          intro v t
          let u : S.N 1 := orderedBitProd (fun j => (S.tail.b j) ^ (v j)) (fun _ => true)
          have huv : S.tail.coord u = v := S.tail.coord_orderedBitProd v
          have hstep : conjAct (t + 1) u = φ (conjAct t u) := by
            apply Subtype.ext
            simp only [conjAct, φ, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [zpow_one, zpow_add_one]
            group
          have htri := S.tail.coord_aut_eq_pref_add φ hφN hφtriv (conjAct t u) i₀
          have hsub : (f v (t + 1) : ℚ) - (f v t : ℚ) =
              (S.tail.coord (φ (S.tail.pref k (conjAct t u))) i₀ : ℚ) := by
            have h1 : f v (t + 1) = S.tail.coord (conjAct (t + 1) u) i₀ - v i₀ := rfl
            have h2 : f v t = S.tail.coord (conjAct t u) i₀ - v i₀ := rfl
            rw [h1, h2, hstep, htri]
            push_cast; ring
          rw [hsub]
          dsimp only [Pstep]
          rw [eval_aeval_poly]
          have harg : (fun j => MvPolynomial.eval
              (Sum.elim (fun r => (v r : ℚ)) (fun _ => (t : ℚ)))
              (if hj : j.1 < k then cs j hj else 0)) =
              (fun j => if j.1 < k then (S.tail.coord (conjAct t u) j : ℚ) else 0) := by
            funext j
            split_ifs with hj
            · rw [← huv, hcs j hj u t]
            · simp
          rw [harg, hQpref i₀ (conjAct t u)]
        rcases eq_eval_of_antidiff f Pstep hf0 hdiff with ⟨Q, hQ⟩
        refine ⟨fun i hi => if hlt : i.1 < k then cs i hlt else Q + MvPolynomial.X (Sum.inl i₀),
          fun i hi u t => ?_⟩
        dsimp only
        split_ifs with hlt
        · exact hcs i hlt u t
        · have hi_eq : i = i₀ := Fin.ext (by change i.1 = k; omega)
          subst hi_eq
          have h := hQ (S.tail.coord u) t
          simp only [map_add, MvPolynomial.eval_X, Sum.elim_inl]
          have hf_eq : f (S.tail.coord u) t = S.tail.coord (conjAct t u) i₀ - S.tail.coord u i₀ := by
            dsimp only [f]
            rw [← S.tail.normal_form u]
          rw [h, hf_eq]
          push_cast; ring
    rcases hconj_strong d (le_refl d) with ⟨cs, hcs⟩
    let conjPoly : Fin d → MvPolynomial (Fin d ⊕ Unit) ℚ := fun i => cs i i.2
    have hconjPoly : ∀ (u : S.N 1) (t : ℤ) (i : Fin d),
        MvPolynomial.eval (Sum.elim (fun j => (S.tail.coord u j : ℚ)) (fun _ => (t : ℚ)))
          (conjPoly i) = (S.tail.coord (conjAct t u) i : ℚ) :=
      fun u t i => hcs i i.2 u t
    -- Decomposition helper for `x : K` into `(a0, u)`
    have hdecomp : ∀ x : K,
        ∃ u : S.N 1, x = (S.b 0) ^ (S.coord x 0) * u.1 ∧ ∀ j : Fin d, S.tail.coord u j = S.coord x j.succ := by
      intro x
      let h0 : x ∈ S.N 0 := S.N_zero ▸ Subgroup.mem_top x
      let a0 : ℤ := (S.b_quot_equiv 0 x h0).choose
      let u : S.N 1 := ⟨(S.b 0) ^ (-a0) * x, (S.b_quot_equiv 0 x h0).choose_spec.1⟩
      refine ⟨u, ?_, fun j => rfl⟩
      change x = (S.b 0) ^ a0 * ((S.b 0) ^ (-a0) * x)
      group
    have hcoord_prod : ∀ (a : ℤ) (u : S.N 1),
        S.coord ((S.b 0) ^ a * u.1) 0 = a ∧
        ∀ j : Fin d, S.coord ((S.b 0) ^ a * u.1) j.succ = S.tail.coord u j := by
      intro a u
      have heq : (S.b 0) ^ a * u.1 =
          orderedBitProd (fun i : Fin (d + 1) => (S.b i) ^ (Fin.cons (α := fun _ => ℤ) a (S.tail.coord u) i))
            (fun _ => true) := by
        have hcons : (fun i : Fin (d + 1) => (S.b i) ^ (Fin.cons (α := fun _ => ℤ) a (S.tail.coord u) i)) =
            Fin.cons ((S.b 0) ^ a) (fun j : Fin d => ((S.tail.b j).1) ^ (S.tail.coord u j)) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hcons, orderedBitProd_true_cons]
        congr 1
        have := congrArg (S.N 1).subtype (S.tail.normal_form u)
        rwa [map_orderedBitProd_true (S.N 1).subtype] at this
      rw [heq, S.coord_orderedBitProd]
      exact ⟨rfl, fun _ => rfl⟩
    -- Step 4: `mulPoly` on `K`
    let conjInMul : Fin d → MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℚ := fun i =>
      MvPolynomial.aeval
        (Sum.elim (fun j : Fin d => MvPolynomial.X (Sum.inl j.succ))
                  (fun _ => -MvPolynomial.X (Sum.inr 0)))
        (conjPoly i)
    let mulPoly : Fin (d + 1) → MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℚ :=
      Fin.cons
        (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0))
        (fun i => MvPolynomial.aeval
          (Sum.elim conjInMul (fun j : Fin d => MvPolynomial.X (Sum.inr j.succ))) (mulH i))
    have hmulPoly : ∀ x y (i : Fin (d + 1)),
        MvPolynomial.eval (Sum.elim (fun j => (S.coord x j : ℚ)) (fun j => (S.coord y j : ℚ)))
          (mulPoly i) = (S.coord (x * y) i : ℚ) := by
      intro x y i
      rcases hdecomp x with ⟨u, hxu, hu⟩
      rcases hdecomp y with ⟨v, hyv, hv⟩
      have hxy : x * y = (S.b 0) ^ (S.coord x 0 + S.coord y 0) * (conjAct (-S.coord y 0) u * v).1 := by
        conv_lhs => rw [hxu, hyv]
        change (S.b 0) ^ (S.coord x 0) * u.1 * ((S.b 0) ^ (S.coord y 0) * v.1) =
          (S.b 0) ^ (S.coord x 0 + S.coord y 0) *
            ((S.b 0) ^ (-S.coord y 0) * u.1 * ((S.b 0) ^ (-S.coord y 0))⁻¹ * v.1)
        rw [zpow_add, zpow_neg]
        group
      rcases hcoord_prod (S.coord x 0 + S.coord y 0) (conjAct (-S.coord y 0) u * v) with ⟨h0', hs'⟩
      rw [hxy]
      refine Fin.cases ?_ ?_ i
      · rw [h0']
        simp [mulPoly]
      · intro j
        rw [hs' j]
        simp only [mulPoly, Fin.cons_succ, eval_aeval_poly]
        have harg : (fun r => MvPolynomial.eval
            (Sum.elim (fun t => (S.coord x t : ℚ)) (fun t => (S.coord y t : ℚ)))
            (Sum.elim conjInMul (fun t : Fin d => MvPolynomial.X (Sum.inr t.succ)) r)) =
            Sum.elim (fun t => (S.tail.coord (conjAct (-S.coord y 0) u) t : ℚ))
                     (fun t => (S.tail.coord v t : ℚ)) := by
          funext r
          cases r with
          | inl t =>
            simp only [Sum.elim_inl, conjInMul, eval_aeval_poly]
            have harg2 : (fun s : Fin d ⊕ Unit => MvPolynomial.eval
                (Sum.elim (fun l => (S.coord x l : ℚ)) (fun l => (S.coord y l : ℚ)))
                (Sum.elim (fun l : Fin d => MvPolynomial.X (Sum.inl l.succ))
                          (fun _ : Unit => -MvPolynomial.X (Sum.inr 0)) s)) =
                Sum.elim (fun l => (S.tail.coord u l : ℚ))
                         (fun _ : Unit => ((-S.coord y 0 : ℤ) : ℚ)) := by
              funext s
              cases s with
              | inl l => simp [hu l]
              | inr _ => simp
            rw [harg2, hconjPoly u (-S.coord y 0) t]
          | inr t => simp [hv t]
        rw [harg, hmulH]
    -- Step 5: `invPoly` on `K`
    let invInK : Fin d → MvPolynomial (Fin (d + 1)) ℚ := fun i =>
      MvPolynomial.aeval (fun j : Fin d => MvPolynomial.X j.succ) (invH i)
    let invPoly : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℚ :=
      Fin.cons
        (-MvPolynomial.X 0)
        (fun i => MvPolynomial.aeval
          (Sum.elim invInK (fun _ => MvPolynomial.X 0)) (conjPoly i))
    have hinvPoly : ∀ x (i : Fin (d + 1)),
        MvPolynomial.eval (fun j => (S.coord x j : ℚ)) (invPoly i) = (S.coord x⁻¹ i : ℚ) := by
      intro x i
      rcases hdecomp x with ⟨u, hxu, hu⟩
      have hxinv : x⁻¹ = (S.b 0) ^ (-S.coord x 0) * (conjAct (S.coord x 0) u⁻¹).1 := by
        conv_lhs => rw [hxu]
        change ((S.b 0) ^ (S.coord x 0) * u.1)⁻¹ =
          (S.b 0) ^ (-S.coord x 0) * ((S.b 0) ^ (S.coord x 0) * u.1⁻¹ * ((S.b 0) ^ (S.coord x 0))⁻¹)
        rw [zpow_neg]
        group
      rcases hcoord_prod (-S.coord x 0) (conjAct (S.coord x 0) u⁻¹) with ⟨h0', hs'⟩
      rw [hxinv]
      refine Fin.cases ?_ ?_ i
      · rw [h0']
        simp [invPoly]
      · intro j
        rw [hs' j]
        simp only [invPoly, Fin.cons_succ, eval_aeval_poly]
        have harg : (fun r : Fin d ⊕ Unit => MvPolynomial.eval (fun t => (S.coord x t : ℚ))
            (Sum.elim invInK (fun _ : Unit => MvPolynomial.X 0) r)) =
            Sum.elim (fun t => (S.tail.coord u⁻¹ t : ℚ)) (fun _ : Unit => (S.coord x 0 : ℚ)) := by
          funext r
          cases r with
          | inl t =>
            simp only [Sum.elim_inl, invInK, eval_aeval_poly]
            have harg2 : (fun l : Fin d => MvPolynomial.eval (fun s => (S.coord x s : ℚ))
                (MvPolynomial.X l.succ)) = fun l => (S.tail.coord u l : ℚ) := by
              funext l; simp [hu l]
            rw [harg2, hinvH]
          | inr _ => simp
        rw [harg, hconjPoly u⁻¹ (S.coord x 0) j]
    -- Step 6: `powPoly` on `K`
    rcases S.exists_powPoly_of_mulPoly mulPoly hmulPoly with ⟨powPoly, hpowPoly⟩
    exact ⟨mulPoly, invPoly, powPoly, hmulPoly, hinvPoly, hpowPoly⟩

end CentralZSeries

/-! ## Section 6: Refining `isolatedLCS`, collector word-length bound, and `lem_malcev_a` -/

/-- Cumulative layer offset `∑_{s < r} d s` for flattening `Σ r : Fin c, Fin (d r)` into `Fin D`. -/
def layerOff {c : ℕ} (d : Fin c → ℕ) (r : ℕ) : ℕ :=
  ∑ s : Fin c, if s.1 < r then d s else 0

lemma layerOff_zero {c : ℕ} (d : Fin c → ℕ) : layerOff d 0 = 0 := by
  simp [layerOff]

lemma layerOff_self {c : ℕ} (d : Fin c → ℕ) : layerOff d c = ∑ s : Fin c, d s := by
  unfold layerOff
  refine Finset.sum_congr rfl fun s _ => by simp [s.2]

lemma layerOff_succ {c : ℕ} (d : Fin c → ℕ) (r : Fin c) :
    layerOff d (r.1 + 1) = layerOff d r.1 + d r := by
  unfold layerOff
  have hsplit : (∑ s : Fin c, if s.1 < r.1 + 1 then d s else 0) =
      (∑ s : Fin c, ((if s.1 < r.1 then d s else 0) + (if s = r then d s else 0))) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : s = r
    · subst h1; simp
    · have hne : s.1 ≠ r.1 := fun h => h1 (Fin.ext h)
      by_cases h2 : s.1 < r.1
      · have h3 : s.1 < r.1 + 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ s.1 < r.1 + 1 := by omega
        simp [h1, h2, h3]
  rw [hsplit, Finset.sum_add_distrib]
  simp

lemma layerOff_mono {c : ℕ} (d : Fin c → ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    layerOff d r₁ ≤ layerOff d r₂ := by
  unfold layerOff
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso; omega
  · exact Nat.zero_le _
  · exact le_refl _

lemma layerOff_eq_of_zero_between {c : ℕ} (d : Fin c → ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (h0 : ∀ s : Fin c, r₁ ≤ s.1 → s.1 < r₂ → d s = 0) :
    layerOff d r₁ = layerOff d r₂ := by
  unfold layerOff
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : s.1 < r₁
  · have h2 : s.1 < r₂ := by omega
    simp [h1, h2]
  · by_cases h2 : s.1 < r₂
    · simp [h1, h2, h0 s (by omega) h2]
    · simp [h1, h2]

lemma layerR_ex {c : ℕ} (d : Fin c → ℕ) (k : Fin (∑ s : Fin c, d s)) :
    ∃ r : ℕ, k.1 < layerOff d (r + 1) := by
  have hk : k.1 < layerOff d c := by rw [layerOff_self]; exact k.2
  have hc : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    have := k.2
    simp at this
  exact ⟨c - 1, by rwa [show c - 1 + 1 = c by omega]⟩

/-- Layer index `r_of d k : Fin c` for a flattened index `k : Fin (∑ s, d s)`. -/
def layerR {c : ℕ} (d : Fin c → ℕ) (k : Fin (∑ s : Fin c, d s)) : Fin c :=
  ⟨Nat.find (layerR_ex d k), by
    by_contra hge
    have hle : c ≤ Nat.find (layerR_ex d k) := by omega
    have hc : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      subst hc0
      have := k.2
      simp at this
    have hlt : k.1 < layerOff d ((c - 1) + 1) := by
      rw [show c - 1 + 1 = c by omega, layerOff_self]; exact k.2
    have hmin := Nat.find_min' (layerR_ex d k) hlt
    omega⟩

lemma layerOff_layerR_le {c : ℕ} (d : Fin c → ℕ) (k : Fin (∑ s : Fin c, d s)) :
    layerOff d (layerR d k).1 ≤ k.1 := by
  change layerOff d (Nat.find (layerR_ex d k)) ≤ k.1
  cases hm : Nat.find (layerR_ex d k) with
  | zero => simp [layerOff_zero]
  | succ m' =>
    have hnot := Nat.find_min (layerR_ex d k) (show m' < Nat.find (layerR_ex d k) by omega)
    omega

lemma lt_layerOff_layerR_succ {c : ℕ} (d : Fin c → ℕ) (k : Fin (∑ s : Fin c, d s)) :
    k.1 < layerOff d ((layerR d k).1 + 1) :=
  Nat.find_spec (layerR_ex d k)

/-- Offset within layer `layerR d k`. -/
def layerT {c : ℕ} (d : Fin c → ℕ) (k : Fin (∑ s : Fin c, d s)) : Fin (d (layerR d k)) :=
  ⟨k.1 - layerOff d (layerR d k).1, by
    have h1 := layerOff_layerR_le d k
    have h2 := lt_layerOff_layerR_succ d k
    rw [layerOff_succ] at h2
    omega⟩

lemma layerR_mono {c : ℕ} (d : Fin c → ℕ) : Monotone (layerR d) := by
  intro k₁ k₂ hk
  change (layerR d k₁).1 ≤ (layerR d k₂).1
  by_contra hgt
  have hle : (layerR d k₂).1 + 1 ≤ (layerR d k₁).1 := by omega
  have h1 := lt_layerOff_layerR_succ d k₂
  have h2 := layerOff_mono d hle
  have h3 := layerOff_layerR_le d k₁
  have hk' : k₁.1 ≤ k₂.1 := hk
  omega

/-- Pack `(r, t)` into `Fin (∑ s, d s)`. -/
def packRT {c : ℕ} (d : Fin c → ℕ) (r : Fin c) (t : Fin (d r)) : Fin (∑ s : Fin c, d s) :=
  ⟨layerOff d r.1 + t.1, by
    have h1 : layerOff d r.1 + t.1 < layerOff d (r.1 + 1) := by
      rw [layerOff_succ]; omega
    have h2 : layerOff d (r.1 + 1) ≤ layerOff d c := layerOff_mono d (by omega)
    rw [layerOff_self] at h2
    omega⟩

lemma layerR_packRT {c : ℕ} (d : Fin c → ℕ) (r : Fin c) (t : Fin (d r)) :
    layerR d (packRT d r t) = r := by
  apply Fin.ext
  have h1 := layerOff_layerR_le d (packRT d r t)
  have h2 := lt_layerOff_layerR_succ d (packRT d r t)
  have hval : (packRT d r t).1 = layerOff d r.1 + t.1 := rfl
  rw [hval] at h1 h2
  have hle1 : (layerR d (packRT d r t)).1 ≤ r.1 := by
    by_contra hgt
    have : r.1 + 1 ≤ (layerR d (packRT d r t)).1 := by omega
    have hm := layerOff_mono d this
    rw [layerOff_succ] at hm
    omega
  have hle2 : r.1 ≤ (layerR d (packRT d r t)).1 := by
    by_contra hlt
    have : (layerR d (packRT d r t)).1 + 1 ≤ r.1 := by omega
    have hm := layerOff_mono d this
    omega
  omega

lemma layerT_packRT {c : ℕ} (d : Fin c → ℕ) (r : Fin c) (t : Fin (d r)) :
    (layerT d (packRT d r t)).1 = t.1 := by
  change (packRT d r t).1 - layerOff d (layerR d (packRT d r t)).1 = t.1
  rw [layerR_packRT]
  change layerOff d r.1 + t.1 - layerOff d r.1 = t.1
  omega

lemma packRT_layerRT {c : ℕ} (d : Fin c → ℕ) (k : Fin (∑ s : Fin c, d s)) :
    packRT d (layerR d k) (layerT d k) = k := by
  apply Fin.ext
  simp only [packRT, layerT]
  have := layerOff_layerR_le d k
  omega

/-- Construct a `CentralZSeries D Gbar` refining `isolatedLCS hGbar` together with
monotone weights and compatibility with `hatG`. -/
lemma exists_centralZSeries_of_isolatedLCS {c : ℕ} {Gbar : Type u} [Group Gbar]
    (hGbar : IsNilpotentOfStep c Gbar) (hfg : (⊤ : Subgroup Gbar).FG)
    (htf : ∀ x : Gbar, x ≠ 1 → ¬ IsOfFinOrder x) :
    ∃ (D : ℕ) (CZ : CentralZSeries D Gbar) (weight : Fin D → ℕ),
      (∀ i, 1 ≤ weight i ∧ weight i ≤ c) ∧
      Monotone weight ∧
      (∀ i, CZ.b i ∈ isolatedLCS hGbar (weight i)) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ c → ∀ x : Gbar,
        x ∈ isolatedLCS hGbar r ↔ ∀ i : Fin D, weight i < r → CZ.coord x i = 0) ∧
      (∀ (r : ℕ) (a : Fin D → ℤ), 1 ≤ r → r ≤ c →
        orderedBitProd (fun i => if weight i = r then (CZ.b i) ^ (a i) else 1) (fun _ => true) ∈
          isolatedLCS hGbar (r + 1) →
        ∀ i, weight i = r → a i = 0) := by
  classical
  let hatG : ℕ → Subgroup Gbar := isolatedLCS hGbar
  have hhat_normal : ∀ r, (hatG r).Normal := fun r => isolatedLCS_normal hGbar r
  -- For each layer `r : Fin c`, quotient `hatG (r+1) / hatG (r+2)` is f.g. torsion-free abelian
  have hlayer_equiv : ∀ r : Fin c,
      ∃ d : ℕ, Nonempty
        (((hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))) ≃*
          Multiplicative (Fin d → ℤ)) := by
    intro r
    have : (hatG (r.1 + 2)).Normal := hhat_normal (r.1 + 2)
    let Q := (hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))
    have hQcomm : ∀ a b : Q, Commute a b := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
      change (⟨_, _⟩ : Q) * ⟨_, _⟩ = ⟨_, _⟩ * ⟨_, _⟩
      apply Subtype.ext
      change Commute (QuotientGroup.mk' (hatG (r.1 + 2)) x) (QuotientGroup.mk' (hatG (r.1 + 2)) y)
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      apply (mk'_eq_one_iff (hatG (r.1 + 2)) _).mpr
      have hcomm := isolatedLCS_comm hGbar htf (by omega : 1 ≤ r.1 + 1) (by omega : 1 ≤ r.1 + 1)
        (Subgroup.commutator_mem_commutator hx hy)
      have hle : hatG (r.1 + 1 + (r.1 + 1)) ≤ hatG (r.1 + 2) := by
        have hstep : ∀ k : ℕ, hatG (r.1 + 2 + k) ≤ hatG (r.1 + 2) := by
          intro k
          induction k with
          | zero => exact le_refl _
          | succ k ih =>
            exact (isolatedLCS_anti hGbar htf (by omega : 1 ≤ r.1 + 2 + k)).trans ih
        have heq : r.1 + 1 + (r.1 + 1) = r.1 + 2 + r.1 := by omega
        exact heq ▸ hstep r.1
      exact hle hcomm
    have hQfg : (⊤ : Subgroup Q).FG := by
      have hHfg : (hatG (r.1 + 1)).FG := (nilpotent_fg_and_torsion_finite c hGbar.1).1 hGbar hfg _
      rcases (subgroup_fg_iff_finset _).mp hHfg with ⟨T, hT⟩
      have hQfg' : Q.FG := by
        rw [subgroup_fg_iff_finset]
        refine ⟨T.image (QuotientGroup.mk' (hatG (r.1 + 2))), ?_⟩
        rw [Finset.coe_image, ← MonoidHom.map_closure, hT]
      rcases (subgroup_fg_iff_finset _).mp hQfg' with ⟨TQ, hTQ⟩
      rw [subgroup_fg_iff_finset]
      exact ⟨_, closure_attach_subtype_top Q TQ hTQ.symm (fun t ht => hTQ ▸ Subgroup.subset_closure ht)⟩
    have hQtf : ∀ x : Q, x ≠ 1 → ¬ IsOfFinOrder x := by
      intro x hne hfin
      exact quotient_isolatedLCS_torsionFree hGbar htf (r.1 + 2) x.1
        (fun h1 => hne (Subtype.ext h1)) (isOfFinOrder_map Q.subtype hfin)
    exact fg_torsionFree_abelian_equiv_fin hQcomm hQfg hQtf
  choose d he_nonempty using hlayer_equiv
  let e : (r : Fin c) →
      ((hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))) ≃* Multiplicative (Fin (d r) → ℤ) :=
    fun r => (he_nonempty r).some
  -- Coordinate evaluation for `x ∈ hatG (r+1)`
  let evalLayer (r : Fin c) (x : Gbar) (hx : x ∈ hatG (r.1 + 1)) : Fin (d r) → ℤ :=
    have : (hatG (r.1 + 2)).Normal := hhat_normal (r.1 + 2)
    Multiplicative.toAdd (e r ⟨QuotientGroup.mk' (hatG (r.1 + 2)) x, ⟨x, hx, rfl⟩⟩)
  have heval_mul : ∀ (r : Fin c) {x y : Gbar} (hx : x ∈ hatG (r.1 + 1)) (hy : y ∈ hatG (r.1 + 1))
      (t : Fin (d r)),
      evalLayer r (x * y) ((hatG (r.1 + 1)).mul_mem hx hy) t = evalLayer r x hx t + evalLayer r y hy t := by
    intro r x y hx hy t
    have : (hatG (r.1 + 2)).Normal := hhat_normal (r.1 + 2)
    dsimp only [evalLayer]
    have hmk : (⟨QuotientGroup.mk' (hatG (r.1 + 2)) (x * y), ⟨x * y, (hatG (r.1 + 1)).mul_mem hx hy, rfl⟩⟩ :
        (hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))) =
        ⟨QuotientGroup.mk' (hatG (r.1 + 2)) x, ⟨x, hx, rfl⟩⟩ *
        ⟨QuotientGroup.mk' (hatG (r.1 + 2)) y, ⟨y, hy, rfl⟩⟩ := Subtype.ext (map_mul _ x y)
    rw [hmk, map_mul, toAdd_mul]
    rfl
  have heval_one : ∀ (r : Fin c) (t : Fin (d r)), evalLayer r 1 (hatG (r.1 + 1)).one_mem t = 0 := by
    intro r t
    have : (hatG (r.1 + 2)).Normal := hhat_normal (r.1 + 2)
    dsimp only [evalLayer]
    have hmk : (⟨QuotientGroup.mk' (hatG (r.1 + 2)) 1, ⟨1, (hatG (r.1 + 1)).one_mem, rfl⟩⟩ :
        (hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))) = 1 := Subtype.ext (map_one _)
    rw [hmk, map_one, toAdd_one]
    rfl
  have heval_inv : ∀ (r : Fin c) {x : Gbar} (hx : x ∈ hatG (r.1 + 1)) (t : Fin (d r)),
      evalLayer r x⁻¹ ((hatG (r.1 + 1)).inv_mem hx) t = -evalLayer r x hx t := by
    intro r x hx t
    have h := heval_mul r hx ((hatG (r.1 + 1)).inv_mem hx) t
    have h1 : x * x⁻¹ = 1 := mul_inv_cancel x
    have heq : evalLayer r (x * x⁻¹) ((hatG (r.1 + 1)).mul_mem hx ((hatG (r.1 + 1)).inv_mem hx)) t = 0 := by
      have : ∀ (y : Gbar) (hy : y ∈ hatG (r.1 + 1)), y = 1 → evalLayer r y hy t = 0 := by
        rintro _ hy rfl; exact heval_one r t
      exact this _ ((hatG (r.1 + 1)).mul_mem hx ((hatG (r.1 + 1)).inv_mem hx)) h1
    linarith
  have heval_zpow : ∀ (r : Fin c) {x : Gbar} (hx : x ∈ hatG (r.1 + 1)) (a : ℤ) (t : Fin (d r)),
      evalLayer r (x ^ a) ((hatG (r.1 + 1)).zpow_mem hx a) t = a * evalLayer r x hx t := by
    intro r x hx a t
    have : (hatG (r.1 + 2)).Normal := hhat_normal (r.1 + 2)
    dsimp only [evalLayer]
    have hmk : (⟨QuotientGroup.mk' (hatG (r.1 + 2)) (x ^ a), ⟨x ^ a, (hatG (r.1 + 1)).zpow_mem hx a, rfl⟩⟩ :
        (hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))) =
        (⟨QuotientGroup.mk' (hatG (r.1 + 2)) x, ⟨x, hx, rfl⟩⟩) ^ a := Subtype.ext (map_zpow _ x a)
    rw [hmk, map_zpow, toAdd_zpow]
    change (a • Multiplicative.toAdd (e r ⟨QuotientGroup.mk' (hatG (r.1 + 2)) x, ⟨x, hx, rfl⟩⟩)) t = _
    simp
  have heval_eq_zero_iff : ∀ (r : Fin c) {x : Gbar} (hx : x ∈ hatG (r.1 + 1)),
      (∀ t : Fin (d r), evalLayer r x hx t = 0) ↔ x ∈ hatG (r.1 + 2) := by
    intro r x hx
    have : (hatG (r.1 + 2)).Normal := hhat_normal (r.1 + 2)
    constructor
    · intro h0
      have hv : e r ⟨QuotientGroup.mk' (hatG (r.1 + 2)) x, ⟨x, hx, rfl⟩⟩ = 1 := by
        apply Multiplicative.toAdd.injective
        funext t
        exact h0 t
      have h1 : (⟨QuotientGroup.mk' (hatG (r.1 + 2)) x, ⟨x, hx, rfl⟩⟩ :
          (hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))) = 1 :=
        (e r).injective (by rwa [map_one])
      exact (mk'_eq_one_iff (hatG (r.1 + 2)) x).mp (congrArg Subtype.val h1)
    · intro hx2 t
      have h1 : (⟨QuotientGroup.mk' (hatG (r.1 + 2)) x, ⟨x, hx, rfl⟩⟩ :
          (hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))) = 1 :=
        Subtype.ext ((mk'_eq_one_iff (hatG (r.1 + 2)) x).mpr hx2)
      dsimp only [evalLayer]
      rw [h1, map_one, toAdd_one]
      rfl
  -- Sublayers `sublayer r j` (`0 ≤ j ≤ d r`)
  let sublayer (r : Fin c) (j : ℕ) : Subgroup Gbar :=
    { carrier := {x : Gbar | ∃ hx : x ∈ hatG (r.1 + 1), ∀ t : Fin (d r), t.1 < j → evalLayer r x hx t = 0}
      one_mem' := ⟨(hatG (r.1 + 1)).one_mem, fun t _ => heval_one r t⟩
      mul_mem' := by
        rintro x y ⟨hx, hxe⟩ ⟨hy, hye⟩
        exact ⟨(hatG (r.1 + 1)).mul_mem hx hy, fun t ht => by
          rw [heval_mul r hx hy t, hxe t ht, hye t ht, add_zero]⟩
      inv_mem' := by
        rintro x ⟨hx, hxe⟩
        exact ⟨(hatG (r.1 + 1)).inv_mem hx, fun t ht => by
          rw [heval_inv r hx t, hxe t ht, neg_zero]⟩ }
  have hsub_zero : ∀ r : Fin c, sublayer r 0 = hatG (r.1 + 1) := fun r => by
    ext x; simp [sublayer]
  have hsub_top : ∀ r : Fin c, sublayer r (d r) = hatG (r.1 + 2) := fun r => by
    ext x
    simp only [sublayer, Subgroup.mem_mk]
    constructor
    · rintro ⟨hx, h0⟩
      exact (heval_eq_zero_iff r hx).mp fun t => h0 t t.2
    · intro hx2
      have hx1 : x ∈ hatG (r.1 + 1) := isolatedLCS_anti hGbar htf (by omega : 1 ≤ r.1 + 1) hx2
      exact ⟨hx1, fun t _ => (heval_eq_zero_iff r hx1).mpr hx2 t⟩
  have hsub_ge : ∀ (r : Fin c) (j : ℕ), hatG (r.1 + 2) ≤ sublayer r j := fun r j x hx2 => by
    have hx1 : x ∈ hatG (r.1 + 1) := isolatedLCS_anti hGbar htf (by omega : 1 ≤ r.1 + 1) hx2
    exact ⟨hx1, fun t _ => (heval_eq_zero_iff r hx1).mpr hx2 t⟩
  have hsub_le : ∀ (r : Fin c) (j : ℕ), sublayer r j ≤ hatG (r.1 + 1) := fun _ _ _ hx => hx.1
  have hsub_normal : ∀ (r : Fin c) (j : ℕ), (sublayer r j).Normal := fun r j => by
    constructor
    intro x hx g
    have hcomm : ⁅g, x⁆ ∈ hatG (r.1 + 2) := by
      have h1 : ⁅g, x⁆ ∈ hatG (1 + (r.1 + 1)) :=
        isolatedLCS_comm hGbar htf (le_refl 1) (by omega : 1 ≤ r.1 + 1)
          (Subgroup.commutator_mem_commutator (isolatedLCS_one hGbar ▸ Subgroup.mem_top g) hx.1)
      rwa [show 1 + (r.1 + 1) = r.1 + 2 by omega] at h1
    have hmul : g * x * g⁻¹ = ⁅g, x⁆ * x := by simp only [commutatorElement_def]; group
    rw [hmul]
    exact (sublayer r j).mul_mem (hsub_ge r j hcomm) hx
  have hsub_central : ∀ (r : Fin c) (j : ℕ), ⁅(⊤ : Subgroup Gbar), sublayer r j⁆ ≤ sublayer r (j + 1) := by
    intro r j
    have : (sublayer r (j + 1)).Normal := hsub_normal r (j + 1)
    rw [Subgroup.commutator_le]
    intro g _ x hx
    have hcomm : ⁅g, x⁆ ∈ hatG (r.1 + 2) := by
      have h1 : ⁅g, x⁆ ∈ hatG (1 + (r.1 + 1)) :=
        isolatedLCS_comm hGbar htf (le_refl 1) (by omega : 1 ≤ r.1 + 1)
          (Subgroup.commutator_mem_commutator (isolatedLCS_one hGbar ▸ Subgroup.mem_top g) hx.1)
      rwa [show 1 + (r.1 + 1) = r.1 + 2 by omega] at h1
    exact hsub_ge r (j + 1) hcomm
  -- If `d s = 0` for all `r₁ ≤ s < r₂`, then `hatG (r₁ + 1) = hatG (r₂ + 1)`
  have hhat_eq_of_zero : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ c →
      (∀ s : Fin c, r₁ ≤ s.1 → s.1 < r₂ → d s = 0) → hatG (r₁ + 1) = hatG (r₂ + 1) := by
    intro r₁ r₂ hle hrc h0
    have haux : ∀ k : ℕ, r₁ + k ≤ c →
        (∀ s : Fin c, r₁ ≤ s.1 → s.1 < r₁ + k → d s = 0) → hatG (r₁ + 1) = hatG (r₁ + k + 1) := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro hk h0k
        have hprev := ih (by omega) (fun s hs1 hs2 => h0k s hs1 (by omega))
        let s₀ : Fin c := ⟨r₁ + k, by omega⟩
        have hds₀ : d s₀ = 0 := h0k s₀ (show r₁ ≤ r₁ + k by omega) (show r₁ + k < r₁ + (k + 1) by omega)
        have hstep : hatG (r₁ + k + 1) = hatG (r₁ + k + 2) := by
          have := hsub_zero s₀
          have h2 := hsub_top s₀
          rw [hds₀] at h2
          exact this.symm.trans h2
        rw [show r₁ + (k + 1) + 1 = r₁ + k + 2 by omega, hprev, hstep]
    have := haux (r₂ - r₁) (by omega) (fun s hs1 hs2 => h0 s hs1 (by omega))
    rwa [show r₁ + (r₂ - r₁) = r₂ by omega] at this
  have hhatG_one_eq : hatG 1 = ⊤ := isolatedLCS_one hGbar
  have hhatG_top_eq : hatG (c + 1) = ⊥ := isolatedLCS_gt hGbar htf (Nat.lt_succ_self c)
  -- Lift basis elements `u r t ∈ hatG (r+1)`
  have hu_ex : ∀ (r : Fin c) (t : Fin (d r)),
      ∃ g : Gbar, ∃ hg : g ∈ hatG (r.1 + 1), evalLayer r g hg = Pi.single t 1 := by
    intro r t
    have : (hatG (r.1 + 2)).Normal := hhat_normal (r.1 + 2)
    let q := (e r).symm (Multiplicative.ofAdd (Pi.single t 1))
    rcases q.2 with ⟨g, hg, hqg⟩
    refine ⟨g, hg, ?_⟩
    dsimp only [evalLayer]
    have hmk : (⟨QuotientGroup.mk' (hatG (r.1 + 2)) g, ⟨g, hg, rfl⟩⟩ :
        (hatG (r.1 + 1)).map (QuotientGroup.mk' (hatG (r.1 + 2)))) = q := Subtype.ext hqg
    rw [hmk, MulEquiv.apply_symm_apply]
    rfl
  choose u hu_mem hu_eval using hu_ex
  -- Flatten to `D = ∑ r : Fin c, d r`
  let D : ℕ := ∑ s : Fin c, d s
  let N : Fin (D + 1) → Subgroup Gbar := fun k =>
    if hk : k.1 < D then sublayer (layerR d ⟨k.1, hk⟩) (layerT d ⟨k.1, hk⟩).1 else ⊥
  have hN_zero : N 0 = ⊤ := by
    dsimp only [N]
    simp only [Fin.val_zero]
    by_cases h0 : 0 < D
    · simp only [h0, ↓reduceDIte]
      let k0 : Fin D := ⟨0, h0⟩
      have ht0 : (layerT d k0).1 = 0 := by
        simp only [layerT, k0]
        have := layerOff_layerR_le d k0
        omega
      change sublayer (layerR d k0) (layerT d k0).1 = ⊤
      rw [ht0, hsub_zero]
      have hzero_before : ∀ s : Fin c, 0 ≤ s.1 → s.1 < (layerR d k0).1 → d s = 0 := by
        intro s _ hs
        have h1 : layerOff d (s.1 + 1) ≤ layerOff d (layerR d k0).1 := layerOff_mono d (by omega)
        have h2 := layerOff_layerR_le d k0
        change layerOff d (layerR d k0).1 ≤ 0 at h2
        rw [layerOff_succ] at h1
        omega
      have heq := hhat_eq_of_zero (Nat.zero_le (layerR d k0).1) (le_of_lt (layerR d k0).2) hzero_before
      rw [← heq, hhatG_one_eq]
    · simp only [h0, ↓reduceDIte]
      have hD0 : D = 0 := by omega
      have hzero_all : ∀ s : Fin c, 0 ≤ s.1 → s.1 < c → d s = 0 := by
        intro s _ _
        have hle : d s ≤ ∑ r : Fin c, d r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        change d s ≤ D at hle
        omega
      have heq := hhat_eq_of_zero (Nat.zero_le c) (le_refl c) hzero_all
      rw [hhatG_one_eq, hhatG_top_eq] at heq
      exact heq.symm
  have hN_last : N (Fin.last D) = ⊥ := by
    simp [N]
  have hN_succ_eq : ∀ i : Fin D, N i.succ = sublayer (layerR d i) ((layerT d i).1 + 1) := by
    intro i
    dsimp only [N]
    simp only [Fin.val_succ]
    by_cases hlt : (layerT d i).1 + 1 < d (layerR d i)
    · have hi1 : i.1 + 1 < D := by
        have h1 : layerOff d (layerR d i).1 + ((layerT d i).1 + 1) < layerOff d ((layerR d i).1 + 1) := by
          rw [layerOff_succ]; omega
        have h2 := layerOff_mono d (show (layerR d i).1 + 1 ≤ c by omega)
        rw [layerOff_self] at h2
        have h3 := layerOff_layerR_le d i
        have h4 : (layerT d i).1 = i.1 - layerOff d (layerR d i).1 := rfl
        omega
      simp only [hi1, ↓reduceDIte]
      let i1 : Fin D := ⟨i.1 + 1, hi1⟩
      have hi1_pack : i1 = packRT d (layerR d i) ⟨(layerT d i).1 + 1, hlt⟩ := by
        apply Fin.ext
        simp only [i1, packRT, layerT]
        have := layerOff_layerR_le d i
        omega
      change sublayer (layerR d i1) (layerT d i1).1 = _
      rw [hi1_pack]
      congr 1
      · exact layerR_packRT d (layerR d i) ⟨(layerT d i).1 + 1, hlt⟩
      · exact layerT_packRT d (layerR d i) ⟨(layerT d i).1 + 1, hlt⟩
    · have ht_eq : (layerT d i).1 + 1 = d (layerR d i) := by have := (layerT d i).2; omega
      rw [ht_eq, hsub_top]
      have hi1_val : i.1 + 1 = layerOff d ((layerR d i).1 + 1) := by
        have h1 := layerOff_layerR_le d i
        have h2 : (layerT d i).1 = i.1 - layerOff d (layerR d i).1 := rfl
        rw [layerOff_succ]
        omega
      split_ifs with hi1
      · let i1 : Fin D := ⟨i.1 + 1, hi1⟩
        have hr_gt : (layerR d i).1 + 1 ≤ (layerR d i1).1 := by
          have h2 := lt_layerOff_layerR_succ d i1
          by_contra hlt'
          have hle : (layerR d i1).1 + 1 ≤ (layerR d i).1 + 1 := by omega
          have hm := layerOff_mono d hle
          change i.1 + 1 < layerOff d ((layerR d i1).1 + 1) at h2
          omega
        have ht0 : (layerT d i1).1 = 0 := by
          have h1 := layerOff_layerR_le d i1
          have h2 := layerOff_mono d hr_gt
          have : layerOff d (layerR d i1).1 = i.1 + 1 := by
            change layerOff d (layerR d i1).1 ≤ i.1 + 1 at h1
            omega
          change (i.1 + 1) - layerOff d (layerR d i1).1 = 0
          omega
        change sublayer (layerR d i1) (layerT d i1).1 = _
        rw [ht0, hsub_zero]
        have hzero : ∀ s : Fin c, (layerR d i).1 + 1 ≤ s.1 → s.1 < (layerR d i1).1 → d s = 0 := by
          intro s hs1 hs2
          have hm1 : layerOff d ((layerR d i).1 + 1) ≤ layerOff d s.1 := layerOff_mono d hs1
          have hm2 : layerOff d (s.1 + 1) ≤ layerOff d (layerR d i1).1 := layerOff_mono d (by omega)
          have h1 := layerOff_layerR_le d i1
          change layerOff d (layerR d i1).1 ≤ i.1 + 1 at h1
          rw [layerOff_succ] at hm2
          omega
        exact (hhat_eq_of_zero hr_gt (le_of_lt (layerR d i1).2) hzero).symm
      · have hi1_eq : i.1 + 1 = D := by have := i.2; omega
        have hzero : ∀ s : Fin c, (layerR d i).1 + 1 ≤ s.1 → s.1 < c → d s = 0 := by
          intro s hs1 _
          have hm1 : layerOff d ((layerR d i).1 + 1) ≤ layerOff d s.1 := layerOff_mono d hs1
          have hm2 : layerOff d (s.1 + 1) ≤ layerOff d c := layerOff_mono d (by omega)
          rw [layerOff_succ] at hm2
          rw [layerOff_self] at hm2
          change layerOff d s.1 + d s ≤ D at hm2
          omega
        have heq := hhat_eq_of_zero (show (layerR d i).1 + 1 ≤ c by omega) (le_refl c) hzero
        rw [hhatG_top_eq] at heq
        exact heq.symm
  have hN_normal : ∀ k : Fin (D + 1), (N k).Normal := fun k => by
    dsimp only [N]
    split_ifs with hk
    · exact hsub_normal _ _
    · infer_instance
  let CZ : CentralZSeries D Gbar :=
    { N := N
      N_zero := hN_zero
      N_last := hN_last
      N_anti := fun i => by
        rw [hN_succ_eq i]
        dsimp only [N]
        simp only [Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta]
        rintro x ⟨hx, h0⟩
        exact ⟨hx, fun t ht => h0 t (by omega)⟩
      N_normal := hN_normal
      N_central := fun i => by
        rw [hN_succ_eq i]
        dsimp only [N]
        simp only [Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta]
        exact hsub_central _ _
      b := fun i => u (layerR d i) (layerT d i)
      b_mem := fun i => by
        dsimp only [N]
        simp only [Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta]
        refine ⟨hu_mem _ _, fun t ht => ?_⟩
        rw [hu_eval]
        have hne : t ≠ layerT d i := fun h => by subst h; exact lt_irrefl _ ht
        simp [Pi.single_eq_of_ne hne]
      b_quot_equiv := fun i x hx => by
        rw [hN_succ_eq i]
        dsimp only [N] at hx
        simp only [Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta] at hx
        rcases hx with ⟨hx1, hx0⟩
        let r := layerR d i
        let t := layerT d i
        let a : ℤ := evalLayer r x hx1 t
        have hzp_a : (u r t) ^ (-a) ∈ hatG (r.1 + 1) := (hatG (r.1 + 1)).zpow_mem (hu_mem r t) (-a)
        have hmem_zpow : (u r t) ^ (-a) * x ∈ hatG (r.1 + 1) := (hatG (r.1 + 1)).mul_mem hzp_a hx1
        refine ⟨a, ⟨hmem_zpow, fun s hs => ?_⟩, fun b hb => ?_⟩
        · rw [heval_mul r hzp_a hx1 s, heval_zpow r (hu_mem r t) (-a) s, hu_eval r t]
          by_cases hst : s = t
          · subst hst; simp [a]
          · have hlt : s.1 < t.1 := by
              have : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
              omega
            rw [Pi.single_eq_of_ne hst, hx0 s hlt]; ring
        · rcases hb with ⟨hb1, hb0⟩
          have hzp_b : (u r t) ^ (-b) ∈ hatG (r.1 + 1) := (hatG (r.1 + 1)).zpow_mem (hu_mem r t) (-b)
          have hst := hb0 t (Nat.lt_succ_self t.1)
          rw [heval_mul r hzp_b hx1 t, heval_zpow r (hu_mem r t) (-b) t, hu_eval r t,
            Pi.single_eq_same] at hst
          linarith }
  let weight : Fin D → ℕ := fun i => (layerR d i).1 + 1
  have hweight_bounds : ∀ i, 1 ≤ weight i ∧ weight i ≤ c := fun i =>
    ⟨Nat.succ_pos _, Nat.succ_le_of_lt (layerR d i).2⟩
  have hweight_mono : Monotone weight := fun i j hij =>
    Nat.add_le_add_right (layerR_mono d hij) 1
  have hbasis_mem : ∀ i, CZ.b i ∈ hatG (weight i) := fun i => hu_mem (layerR d i) (layerT d i)
  -- `hatG r = N k_r` where `k_r = layerOff d (r - 1)`
  have hhatG_eq_N : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrc : r ≤ c),
      hatG r = N ⟨layerOff d (r - 1), by
        have := layerOff_mono d (show r - 1 ≤ c by omega)
        rw [layerOff_self] at this
        change layerOff d (r - 1) < D + 1
        omega⟩ := by
    intro r hr1 hrc
    dsimp only [N]
    split_ifs with hlt
    · let k : Fin D := ⟨layerOff d (r - 1), hlt⟩
      have hr_le : r - 1 ≤ (layerR d k).1 := by
        have h2 := lt_layerOff_layerR_succ d k
        by_contra hlt'
        have hm := layerOff_mono d (show (layerR d k).1 + 1 ≤ r - 1 by omega)
        change layerOff d (r - 1) < layerOff d ((layerR d k).1 + 1) at h2
        omega
      have ht0 : (layerT d k).1 = 0 := by
        have h1 := layerOff_layerR_le d k
        have hm := layerOff_mono d hr_le
        change layerOff d (layerR d k).1 ≤ layerOff d (r - 1) at h1
        change layerOff d (r - 1) - layerOff d (layerR d k).1 = 0
        omega
      change _ = sublayer (layerR d k) (layerT d k).1
      rw [ht0, hsub_zero]
      have hzero : ∀ s : Fin c, r - 1 ≤ s.1 → s.1 < (layerR d k).1 → d s = 0 := by
        intro s hs1 hs2
        have hm1 := layerOff_mono d hs1
        have hm2 := layerOff_mono d (show s.1 + 1 ≤ (layerR d k).1 by omega)
        have h1 := layerOff_layerR_le d k
        change layerOff d (layerR d k).1 ≤ layerOff d (r - 1) at h1
        rw [layerOff_succ] at hm2
        omega
      have heq := hhat_eq_of_zero hr_le (le_of_lt (layerR d k).2) hzero
      rwa [show r - 1 + 1 = r by omega] at heq
    · have hzero : ∀ s : Fin c, r - 1 ≤ s.1 → s.1 < c → d s = 0 := by
        intro s hs1 _
        have hm1 := layerOff_mono d hs1
        have hm2 := layerOff_mono d (show s.1 + 1 ≤ c by omega)
        rw [layerOff_succ, layerOff_self] at hm2
        change layerOff d s.1 + d s ≤ D at hm2
        omega
      have heq := hhat_eq_of_zero (show r - 1 ≤ c by omega) (le_refl c) hzero
      rw [show r - 1 + 1 = r by omega, hhatG_top_eq] at heq
      exact heq
  have hmem_hatG_iff : ∀ r : ℕ, 1 ≤ r → r ≤ c → ∀ x : Gbar,
      x ∈ hatG r ↔ ∀ i : Fin D, weight i < r → CZ.coord x i = 0 := by
    intro r hr1 hrc x
    rw [hhatG_eq_N r hr1 hrc]
    change x ∈ CZ.N _ ↔ _
    rw [CZ.mem_N_iff]
    constructor
    · intro h i hi
      apply h i
      have hle : (layerR d i).1 + 1 ≤ r - 1 := by simp [weight] at hi; omega
      have h1 := lt_layerOff_layerR_succ d i
      have h2 := layerOff_mono d hle
      exact lt_of_lt_of_le h1 h2
    · intro h i hi
      apply h i
      change i.1 < layerOff d (r - 1) at hi
      have h1 := layerOff_layerR_le d i
      by_contra hge
      have hle : r - 1 ≤ (layerR d i).1 := by simp [weight] at hge; omega
      have h2 := layerOff_mono d hle
      omega
  have hbasis_indep : ∀ (r : ℕ) (a : Fin D → ℤ), 1 ≤ r → r ≤ c →
      orderedBitProd (fun i => if weight i = r then (CZ.b i) ^ (a i) else 1) (fun _ => true) ∈
        hatG (r + 1) →
      ∀ i, weight i = r → a i = 0 := by
    intro r a hr1 hrc hmem i hi
    let rFin : Fin c := ⟨r - 1, by omega⟩
    let prodVal := orderedBitProd (fun j => if weight j = r then (CZ.b j) ^ (a j) else 1) (fun _ => true)
    have hmem_r : prodVal ∈ hatG (rFin.1 + 1) := by
      have h1 : rFin.1 + 1 = r := by simp [rFin]; omega
      rw [h1]
      dsimp only [prodVal]
      rw [orderedBitProd_true_eq_list_prod]
      refine Subgroup.list_prod_mem (hatG r) fun g hg => ?_
      rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩
      split_ifs with hj
      · rw [← hj]; exact Subgroup.zpow_mem _ (hbasis_mem j) _
      · exact Subgroup.one_mem _
    have hmem_r1 : prodVal ∈ hatG (rFin.1 + 2) := by
      rwa [show rFin.1 + 2 = r + 1 by simp [rFin]; omega]
    -- Compute `evalLayer rFin prodVal hmem_r`
    have heval_prod : ∀ (k : ℕ) (hk : k ≤ D),
        let f : Fin k → Gbar := fun j =>
          if weight ⟨j.1, by omega⟩ = r then (CZ.b ⟨j.1, by omega⟩) ^ (a ⟨j.1, by omega⟩) else 1
        ∃ hf : orderedBitProd f (fun _ => true) ∈ hatG (rFin.1 + 1),
          ∀ t : Fin (d rFin), evalLayer rFin (orderedBitProd f (fun _ => true)) hf t =
            if (packRT d rFin t).1 < k then a (packRT d rFin t) else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨(hatG (rFin.1 + 1)).one_mem, fun t => ?_⟩
        simp [orderedBitProd, heval_one]
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨hf_prev, hev_prev⟩
        let j0 : Fin D := ⟨k, hk⟩
        have hj0_mem : (if weight j0 = r then (CZ.b j0) ^ (a j0) else 1) ∈ hatG (rFin.1 + 1) := by
          split_ifs with hj
          · rw [show rFin.1 + 1 = r by simp [rFin]; omega, ← hj]
            exact Subgroup.zpow_mem _ (hbasis_mem j0) _
          · exact Subgroup.one_mem _
        refine ⟨(hatG (rFin.1 + 1)).mul_mem hf_prev hj0_mem, fun t => ?_⟩
        change evalLayer rFin (_ * _) ((hatG (rFin.1 + 1)).mul_mem hf_prev hj0_mem) t = _
        rw [heval_mul rFin hf_prev hj0_mem t, hev_prev t]
        by_cases hpack : packRT d rFin t = j0
        · have hlt_succ : (packRT d rFin t).1 < k + 1 := by rw [hpack]; exact Nat.lt_succ_self k
          have hnot_lt : ¬ (packRT d rFin t).1 < k := by rw [hpack]; exact lt_irrefl k
          have hw : weight j0 = r := by
            rw [← hpack]; simp [weight, layerR_packRT, rFin]; omega
          simp only [hlt_succ, hnot_lt, ↓reduceIte, zero_add, hw]
          have hj0_eq : CZ.b j0 = u rFin t := by
            rw [← hpack]
            change u (layerR d (packRT d rFin t)) (layerT d (packRT d rFin t)) = u rFin t
            have hcast : ∀ (r' : Fin c) (hr' : r' = rFin) (t' : Fin (d r')),
                t'.1 = t.1 → u r' t' = u rFin t := by
              rintro _ rfl t' ht'
              congr 1; exact Fin.ext ht'
            exact hcast (layerR d (packRT d rFin t)) (layerR_packRT d rFin t)
              (layerT d (packRT d rFin t)) (layerT_packRT d rFin t)
          have hcast : ∀ (g : Gbar) (hg : g ∈ hatG (rFin.1 + 1)), g = (u rFin t) ^ (a j0) →
              evalLayer rFin g hg t = a j0 := by
            rintro _ hg rfl
            rw [heval_zpow rFin (hu_mem rFin t) (a j0) t, hu_eval rFin t, Pi.single_eq_same, mul_one]
          have hj0_mem' : (CZ.b j0) ^ (a j0) ∈ hatG (rFin.1 + 1) := by
            rw [hj0_eq]; exact (hatG (rFin.1 + 1)).zpow_mem (hu_mem rFin t) (a j0)
          rw [hcast _ hj0_mem' (by simp [hj0_eq]), hpack]
        · have hne_val : (packRT d rFin t).1 ≠ k := fun h => hpack (Fin.ext h)
          have hiff : (packRT d rFin t).1 < k + 1 ↔ (packRT d rFin t).1 < k := by omega
          have heval0 : evalLayer rFin (if weight j0 = r then (CZ.b j0) ^ (a j0) else 1) hj0_mem t = 0 := by
            split_ifs with hw
            · have hr0 : layerR d j0 = rFin := Fin.ext (by simp [weight, rFin] at hw ⊢; omega)
              have htne : (layerT d j0).1 ≠ t.1 := by
                intro hteq
                apply hpack
                rw [← packRT_layerRT d j0]
                have hcast : ∀ (r' : Fin c) (hr' : r' = rFin) (t' : Fin (d r')),
                    t'.1 = t.1 → packRT d rFin t = packRT d r' t' := by
                  rintro _ rfl t' ht'
                  congr 1; exact Fin.ext ht'.symm
                exact hcast (layerR d j0) hr0 (layerT d j0) hteq
              have hcast : ∀ (r' : Fin c) (hr' : r' = rFin) (t' : Fin (d r')),
                  t'.1 ≠ t.1 →
                  ∀ (hg : (u r' t') ^ (a j0) ∈ hatG (rFin.1 + 1)),
                    evalLayer rFin ((u r' t') ^ (a j0)) hg t = 0 := by
                rintro _ rfl t' hne' hg
                rw [heval_zpow rFin (hu_mem rFin t') (a j0) t, hu_eval rFin t',
                  Pi.single_eq_of_ne (fun h => hne' (congrArg Fin.val h.symm)), mul_zero]
              have hmem_j0 : (u (layerR d j0) (layerT d j0)) ^ (a j0) ∈ hatG (rFin.1 + 1) := by
                rw [← hr0]
                exact (hatG ((layerR d j0).1 + 1)).zpow_mem (hu_mem _ _) (a j0)
              exact hcast (layerR d j0) hr0 (layerT d j0) htne hmem_j0
            · exact heval_one rFin t
          rw [heval0, add_zero]
          by_cases hk' : (packRT d rFin t).1 < k
          · simp [hk', hiff.mpr hk']
          · simp [hk', mt hiff.mp hk']
    rcases heval_prod D (le_refl D) with ⟨hfD, hevD⟩
    have hr_i : layerR d i = rFin := Fin.ext (by simp [weight, rFin] at hi ⊢; omega)
    let t_i : Fin (d rFin) := ⟨(layerT d i).1, by rw [← hr_i]; exact (layerT d i).2⟩
    have hpack_i : packRT d rFin t_i = i := by
      rw [← packRT_layerRT d i]
      have hcast : ∀ (r' : Fin c) (hr' : r' = rFin) (t' : Fin (d r')),
          t'.1 = t_i.1 → packRT d rFin t_i = packRT d r' t' := by
        rintro _ rfl t' ht'
        congr 1; exact Fin.ext ht'.symm
      exact hcast (layerR d i) hr_i (layerT d i) rfl
    have h0 := (heval_eq_zero_iff rFin hmem_r).mpr hmem_r1 t_i
    have hev := hevD t_i
    rw [hpack_i] at hev
    simp only [i.2, ↓reduceIte] at hev
    have hprod_eq : orderedBitProd
        (fun j : Fin D => if weight ⟨j.1, j.2⟩ = r then (CZ.b ⟨j.1, j.2⟩) ^ (a ⟨j.1, j.2⟩) else 1)
        (fun _ => true) = prodVal :=
      orderedBitProd_true_congr fun j => rfl
    have hev_eq : evalLayer rFin prodVal hmem_r t_i = a i := by
      simpa only [hprod_eq] using hev
    rw [← hev_eq]
    exact h0
  exact ⟨D, CZ, weight, hweight_bounds, hweight_mono, hbasis_mem, hmem_hatG_iff, hbasis_indep⟩

/-! ### Collector word-length bound in `Gbar` -/

section Collector

variable {c D : ℕ} {Gbar : Type u} [Group Gbar]

/-- Signed basis letter value `b_i` (`true`) or `b_i⁻¹` (`false`). -/
def letterVal (CZ : CentralZSeries D Gbar) (p : Fin D × Bool) : Gbar :=
  if p.2 then CZ.b p.1 else (CZ.b p.1)⁻¹

/-- Product of a list of signed basis letters. -/
def letterListProd (CZ : CentralZSeries D Gbar) (l : List (Fin D × Bool)) : Gbar :=
  (l.map (letterVal CZ)).prod

lemma letterListProd_nil (CZ : CentralZSeries D Gbar) : letterListProd CZ [] = 1 := rfl

lemma letterListProd_cons (CZ : CentralZSeries D Gbar) (p : Fin D × Bool) (l : List (Fin D × Bool)) :
    letterListProd CZ (p :: l) = letterVal CZ p * letterListProd CZ l := rfl

lemma letterListProd_append (CZ : CentralZSeries D Gbar) (l₁ l₂ : List (Fin D × Bool)) :
    letterListProd CZ (l₁ ++ l₂) = letterListProd CZ l₁ * letterListProd CZ l₂ := by
  simp [letterListProd]

/-- Signed-letter expansion of `(CZ.b i) ^ a`. -/
def zpowLetters (i : Fin D) (a : ℤ) : List (Fin D × Bool) :=
  List.replicate a.natAbs (i, decide (0 ≤ a))

lemma letterListProd_zpowLetters (CZ : CentralZSeries D Gbar) (i : Fin D) (a : ℤ) :
    letterListProd CZ (zpowLetters i a) = (CZ.b i) ^ a := by
  simp only [letterListProd, zpowLetters, List.map_replicate, List.prod_replicate, letterVal]
  by_cases ha : 0 ≤ a
  · simp only [ha, decide_true, ↓reduceIte]
    have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha
    conv_rhs => rw [← ha_eq, zpow_natCast]
  · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
    have ha_eq : -(a.natAbs : ℤ) = a := by omega
    conv_rhs => rw [← ha_eq, zpow_neg, zpow_natCast, ← inv_pow]

/-- Normal-form letter expansion of `x : Gbar`. -/
def normalLetters (CZ : CentralZSeries D Gbar) (x : Gbar) : List (Fin D × Bool) :=
  (List.finRange D).flatMap (fun i => zpowLetters i (CZ.coord x i))

lemma letterListProd_normalLetters (CZ : CentralZSeries D Gbar) (x : Gbar) :
    letterListProd CZ (normalLetters CZ x) = x := by
  have haux : ∀ (l : List (Fin D)),
      letterListProd CZ (l.flatMap (fun i => zpowLetters i (CZ.coord x i))) =
        (l.map (fun i => (CZ.b i) ^ (CZ.coord x i))).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      rw [List.flatMap_cons, letterListProd_append, letterListProd_zpowLetters, ih,
        List.map_cons, List.prod_cons]
  rw [normalLetters, haux, ← List.ofFn_eq_map, ← orderedBitProd_true_eq_list_prod, ← CZ.normal_form x]

/-- Count of letters of weight `w` in `l`. -/
def cntW (weight : Fin D → ℕ) (w : ℕ) (l : List (Fin D × Bool)) : ℕ :=
  (l.filter (fun p => decide (weight p.1 = w))).length

/-- Count of letters of weight `≤ W` in `l`. -/
def cntLE (weight : Fin D → ℕ) (W : ℕ) (l : List (Fin D × Bool)) : ℕ :=
  (l.filter (fun p => decide (weight p.1 ≤ W))).length

/-- Count of letters of index `k` in `l`. -/
def cntIdx (k : Fin D) (l : List (Fin D × Bool)) : ℕ :=
  (l.filter (fun p => decide (p.1 = k))).length

lemma cntW_append (weight : Fin D → ℕ) (w : ℕ) (l₁ l₂ : List (Fin D × Bool)) :
    cntW weight w (l₁ ++ l₂) = cntW weight w l₁ + cntW weight w l₂ := by
  simp [cntW, List.filter_append]

lemma cntLE_append (weight : Fin D → ℕ) (W : ℕ) (l₁ l₂ : List (Fin D × Bool)) :
    cntLE weight W (l₁ ++ l₂) = cntLE weight W l₁ + cntLE weight W l₂ := by
  simp [cntLE, List.filter_append]

lemma cntIdx_le_cntW (weight : Fin D → ℕ) (k : Fin D) (l : List (Fin D × Bool)) :
    cntIdx k l ≤ cntW weight (weight k) l := by
  induction l with
  | nil => simp [cntIdx, cntW]
  | cons p rest ih =>
    simp only [cntIdx, cntW] at ih ⊢
    simp only [List.filter_cons]
    by_cases h : p.1 = k
    · simp [h]; omega
    · by_cases hw : weight p.1 = weight k
      · simp [h, hw]; omega
      · simp [h, hw]; omega

lemma cntLE_zero_eq_zero (weight : Fin D → ℕ) (hw1 : ∀ i, 1 ≤ weight i) (l : List (Fin D × Bool)) :
    cntLE weight 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    have hne : ¬ weight p.1 ≤ 0 := by have := hw1 p.1; omega
    simp only [cntLE, List.filter_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih

lemma cntLE_eq_sum_cntW (weight : Fin D → ℕ) (hw1 : ∀ i, 1 ≤ weight i)
    (W : ℕ) (l : List (Fin D × Bool)) :
    cntLE weight W l = ∑ w ∈ Finset.Icc 1 W, cntW weight w l := by
  induction l with
  | nil => simp [cntLE, cntW]
  | cons p rest ih =>
    have hsplit_le : cntLE weight W (p :: rest) =
        (if weight p.1 ≤ W then 1 else 0) + cntLE weight W rest := by
      have h1 : p :: rest = [p] ++ rest := rfl
      rw [h1, cntLE_append]
      congr 1
      by_cases h : weight p.1 ≤ W <;> simp [cntLE, h]
    have hsplit_w : ∀ w : ℕ, cntW weight w (p :: rest) =
        (if weight p.1 = w then 1 else 0) + cntW weight w rest := fun w => by
      have h1 : p :: rest = [p] ++ rest := rfl
      rw [h1, cntW_append]
      congr 1
      by_cases h : weight p.1 = w <;> simp [cntW, h]
    rw [hsplit_le, ih]
    simp_rw [hsplit_w]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq (Finset.Icc 1 W) (weight p.1) (fun _ => 1)]
    by_cases hle : weight p.1 ≤ W
    · have hmem : weight p.1 ∈ Finset.Icc 1 W := Finset.mem_Icc.mpr ⟨hw1 p.1, hle⟩
      simp [hle, hmem]
    · have hmem : weight p.1 ∉ Finset.Icc 1 W := fun h => hle (Finset.mem_Icc.mp h).2
      simp [hle, hmem]

lemma mem_normalLetters_weight_ge {hGbar : IsNilpotentOfStep c Gbar}
    (CZ : CentralZSeries D Gbar) (weight : Fin D → ℕ)
    (hmem_hatG_iff : ∀ r : ℕ, 1 ≤ r → r ≤ c → ∀ x : Gbar,
      x ∈ isolatedLCS hGbar r ↔ ∀ i : Fin D, weight i < r → CZ.coord x i = 0)
    (htf : ∀ x : Gbar, x ≠ 1 → ¬ IsOfFinOrder x)
    {W : ℕ} (hW : 1 ≤ W) {x : Gbar} (hx : x ∈ isolatedLCS hGbar W) :
    ∀ p ∈ normalLetters CZ x, W ≤ weight p.1 := by
  intro p hp
  rcases List.mem_flatMap.mp hp with ⟨i, _, hpz⟩
  rcases List.eq_of_mem_replicate hpz with rfl
  dsimp only
  have hne : CZ.coord x i ≠ 0 := by
    intro h0
    rw [zpowLetters, h0, Int.natAbs_zero, List.replicate_zero] at hpz
    cases hpz
  by_cases hWc : W ≤ c
  · by_contra hlt
    exact hne ((hmem_hatG_iff W hW hWc x).mp hx i (by omega))
  · have hx1 : x = 1 := Subgroup.mem_bot.mp (isolatedLCS_gt hGbar htf (r := W) (by omega) ▸ hx)
    rw [hx1, CZ.coord_one] at hne
    exact absurd rfl hne

/-- Commutator normal-form letter expansion for swapping `letterVal (j, sgn')` past `letterVal (k, sgn)`. -/
def commLetters (CZ : CentralZSeries D Gbar) (j : Fin D) (sgn' : Bool) (k : Fin D) (sgn : Bool) :
    List (Fin D × Bool) :=
  normalLetters CZ ⁅(letterVal CZ (j, sgn'))⁻¹, (letterVal CZ (k, sgn))⁻¹⁆

lemma letterVal_swap (CZ : CentralZSeries D Gbar) (j : Fin D) (sgn' : Bool) (k : Fin D) (sgn : Bool) :
    letterVal CZ (j, sgn') * letterVal CZ (k, sgn) =
      letterVal CZ (k, sgn) * letterVal CZ (j, sgn') * letterListProd CZ (commLetters CZ j sgn' k sgn) := by
  rw [commLetters, letterListProd_normalLetters]
  simp [commutatorElement_def]
  group

/-- Move a single letter `(k, sgn)` from right to left past `pref`. -/
def moveLetterLeft (CZ : CentralZSeries D Gbar) (k : Fin D) (sgn : Bool) :
    List (Fin D × Bool) → List (Fin D × Bool)
  | [] => []
  | (j, sgn') :: rest => (j, sgn') :: commLetters CZ j sgn' k sgn ++ moveLetterLeft CZ k sgn rest

lemma letterListProd_moveLetterLeft (CZ : CentralZSeries D Gbar) (k : Fin D) (sgn : Bool)
    (pref : List (Fin D × Bool)) :
    letterListProd CZ pref * letterVal CZ (k, sgn) =
      letterVal CZ (k, sgn) * letterListProd CZ (moveLetterLeft CZ k sgn pref) := by
  induction pref with
  | nil => simp [moveLetterLeft, letterListProd]
  | cons p rest ih =>
    rcases p with ⟨j, sgn'⟩
    simp only [moveLetterLeft, List.cons_append, letterListProd_cons, letterListProd_append]
    calc letterVal CZ (j, sgn') * letterListProd CZ rest * letterVal CZ (k, sgn)
        = letterVal CZ (j, sgn') * (letterListProd CZ rest * letterVal CZ (k, sgn)) := mul_assoc _ _ _
      _ = letterVal CZ (j, sgn') * (letterVal CZ (k, sgn) * letterListProd CZ (moveLetterLeft CZ k sgn rest)) := by
            rw [ih]
      _ = (letterVal CZ (j, sgn') * letterVal CZ (k, sgn)) * letterListProd CZ (moveLetterLeft CZ k sgn rest) :=
            (mul_assoc _ _ _).symm
      _ = (letterVal CZ (k, sgn) * letterVal CZ (j, sgn') * letterListProd CZ (commLetters CZ j sgn' k sgn)) *
            letterListProd CZ (moveLetterLeft CZ k sgn rest) := by rw [letterVal_swap]
      _ = letterVal CZ (k, sgn) * (letterVal CZ (j, sgn') *
            (letterListProd CZ (commLetters CZ j sgn' k sgn) * letterListProd CZ (moveLetterLeft CZ k sgn rest))) := by
            group

lemma mem_moveLetterLeft_gt (CZ : CentralZSeries D Gbar) (weight : Fin D → ℕ)
    (hw1 : ∀ i, 1 ≤ weight i) (hw_mono : Monotone weight)
    (hcomm_wt : ∀ j sgn' k sgn, ∀ p ∈ commLetters CZ j sgn' k sgn, weight j + weight k ≤ weight p.1)
    (k : Fin D) (sgn : Bool) (pref : List (Fin D × Bool))
    (hpref : ∀ p ∈ pref, k.1 < p.1.1) :
    ∀ p ∈ moveLetterLeft CZ k sgn pref, k.1 < p.1.1 := by
  induction pref with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
    rcases q with ⟨j, sgn'⟩
    intro p hp
    simp only [moveLetterLeft, List.cons_append, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · exact hpref (j, sgn') (List.mem_cons_self ..)
    · have hwt := hcomm_wt j sgn' k sgn p hp
      have hj1 : 1 ≤ weight j := hw1 j
      by_contra hle
      have hkp : p.1 ≤ k := show p.1.1 ≤ k.1 by omega
      have hwm := hw_mono hkp
      omega
    · exact ih (fun r hr => hpref r (List.mem_cons_of_mem _ hr)) p hp

lemma cntW_moveLetterLeft_le (CZ : CentralZSeries D Gbar) (weight : Fin D → ℕ)
    (hw1 : ∀ i, 1 ≤ weight i)
    (hcomm_wt : ∀ j sgn' k sgn, ∀ p ∈ commLetters CZ j sgn' k sgn, weight j + weight k ≤ weight p.1)
    (M₀ : ℕ) (hM₀ : ∀ j sgn' k sgn, (commLetters CZ j sgn' k sgn).length ≤ M₀)
    (k : Fin D) (sgn : Bool) (w : ℕ) (pref : List (Fin D × Bool)) :
    cntW weight w (moveLetterLeft CZ k sgn pref) ≤
      cntW weight w pref + M₀ * cntLE weight (w - weight k) pref := by
  induction pref with
  | nil => simp [moveLetterLeft, cntW, cntLE]
  | cons q rest ih =>
    rcases q with ⟨j, sgn'⟩
    simp only [moveLetterLeft, List.cons_append]
    have hsplit : cntW weight w ((j, sgn') :: (commLetters CZ j sgn' k sgn ++ moveLetterLeft CZ k sgn rest)) =
        (if weight j = w then 1 else 0) + cntW weight w (commLetters CZ j sgn' k sgn) +
          cntW weight w (moveLetterLeft CZ k sgn rest) := by
      have h1 : ((j, sgn') :: (commLetters CZ j sgn' k sgn ++ moveLetterLeft CZ k sgn rest)) =
          [(j, sgn')] ++ (commLetters CZ j sgn' k sgn ++ moveLetterLeft CZ k sgn rest) := rfl
      rw [h1, cntW_append, cntW_append, add_assoc]
      congr 1
      by_cases hw : weight j = w <;> simp [cntW, hw]
    have hpref_w : cntW weight w ((j, sgn') :: rest) =
        (if weight j = w then 1 else 0) + cntW weight w rest := by
      have h1 : (j, sgn') :: rest = [(j, sgn')] ++ rest := rfl
      rw [h1, cntW_append]
      congr 1
      by_cases hw : weight j = w <;> simp [cntW, hw]
    have hpref_le : cntLE weight (w - weight k) ((j, sgn') :: rest) =
        (if weight j ≤ w - weight k then 1 else 0) + cntLE weight (w - weight k) rest := by
      have h1 : (j, sgn') :: rest = [(j, sgn')] ++ rest := rfl
      rw [h1, cntLE_append]
      congr 1
      by_cases hw : weight j ≤ w - weight k <;> simp [cntLE, hw]
    have hcomm_bound : cntW weight w (commLetters CZ j sgn' k sgn) ≤
        M₀ * (if weight j ≤ w - weight k then 1 else 0) := by
      by_cases hle : weight j ≤ w - weight k
      · simp only [hle, ↓reduceIte, mul_one]
        exact (List.length_filter_le _ _).trans (hM₀ j sgn' k sgn)
      · simp only [hle, ↓reduceIte, mul_zero]
        have hzero : (commLetters CZ j sgn' k sgn).filter (fun p => decide (weight p.1 = w)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have hwt := hcomm_wt j sgn' k sgn p hp
          have hj1 := hw1 j
          have hk1 := hw1 k
          have hne : weight p.1 ≠ w := by omega
          simp [hne]
        simp [cntW, hzero]
    rw [hsplit, hpref_w, hpref_le, mul_add]
    omega

/-- Collect all occurrences of index `k` to the left, accumulating exponent `a` and remaining letters `pref`. -/
def collectAux (CZ : CentralZSeries D Gbar) (k : Fin D) :
    ℤ → List (Fin D × Bool) → List (Fin D × Bool) → ℤ × List (Fin D × Bool)
  | a, pref, [] => (a, pref)
  | a, pref, (j, sgn) :: rest =>
    if j = k then
      collectAux CZ k (a + if sgn then 1 else -1) (moveLetterLeft CZ k sgn pref) rest
    else
      collectAux CZ k a (pref ++ [(j, sgn)]) rest

lemma letterListProd_collectAux (CZ : CentralZSeries D Gbar) (k : Fin D)
    (a : ℤ) (pref rest : List (Fin D × Bool)) :
    (CZ.b k) ^ (collectAux CZ k a pref rest).1 * letterListProd CZ (collectAux CZ k a pref rest).2 =
      (CZ.b k) ^ a * letterListProd CZ pref * letterListProd CZ rest := by
  induction rest generalizing a pref with
  | nil => simp [collectAux, letterListProd]
  | cons q rest ih =>
    rcases q with ⟨j, sgn⟩
    simp only [collectAux]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      rw [ih]
      have hval : letterVal CZ (j, sgn) = (CZ.b j) ^ (if sgn then (1 : ℤ) else -1) := by
        cases sgn <;> simp [letterVal]
      calc (CZ.b j) ^ (a + if sgn then 1 else -1) *
            letterListProd CZ (moveLetterLeft CZ j sgn pref) * letterListProd CZ rest
          = (CZ.b j) ^ a * ((CZ.b j) ^ (if sgn then (1 : ℤ) else -1) *
              letterListProd CZ (moveLetterLeft CZ j sgn pref)) * letterListProd CZ rest := by
              rw [zpow_add]; group
        _ = (CZ.b j) ^ a * (letterVal CZ (j, sgn) *
              letterListProd CZ (moveLetterLeft CZ j sgn pref)) * letterListProd CZ rest := by
              rw [hval]
        _ = (CZ.b j) ^ a * (letterListProd CZ pref * letterVal CZ (j, sgn)) * letterListProd CZ rest := by
              rw [← letterListProd_moveLetterLeft]
        _ = (CZ.b j) ^ a * letterListProd CZ pref * (letterVal CZ (j, sgn) * letterListProd CZ rest) := by
              group
    · simp only [hjk, ↓reduceIte]
      rw [ih, letterListProd_append]
      simp [letterListProd, mul_assoc]

lemma mem_collectAux_gt (CZ : CentralZSeries D Gbar) (weight : Fin D → ℕ)
    (hw1 : ∀ i, 1 ≤ weight i) (hw_mono : Monotone weight)
    (hcomm_wt : ∀ j sgn' k sgn, ∀ p ∈ commLetters CZ j sgn' k sgn, weight j + weight k ≤ weight p.1)
    (k : Fin D) (a : ℤ) (pref rest : List (Fin D × Bool))
    (hpref : ∀ p ∈ pref, k.1 < p.1.1) (hrest : ∀ p ∈ rest, k.1 ≤ p.1.1) :
    ∀ p ∈ (collectAux CZ k a pref rest).2, k.1 < p.1.1 := by
  induction rest generalizing a pref with
  | nil => exact hpref
  | cons q rest ih =>
    rcases q with ⟨j, sgn⟩
    simp only [collectAux]
    have hrest' : ∀ p ∈ rest, k.1 ≤ p.1.1 := fun p hp => hrest p (List.mem_cons_of_mem _ hp)
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]
      exact ih _ _ (mem_moveLetterLeft_gt CZ weight hw1 hw_mono hcomm_wt k sgn pref hpref) hrest'
    · simp only [hjk, ↓reduceIte]
      refine ih _ _ (fun p hp => ?_) hrest'
      rcases List.mem_append.mp hp with hp | hp
      · exact hpref p hp
      · rcases List.mem_singleton.mp hp with rfl
        have hle : k.1 ≤ j.1 := hrest (j, sgn) (List.mem_cons_self ..)
        have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        change k.1 < j.1
        omega

lemma natAbs_collectAux_le (CZ : CentralZSeries D Gbar) (k : Fin D)
    (a : ℤ) (pref rest : List (Fin D × Bool)) :
    ((collectAux CZ k a pref rest).1).natAbs ≤ a.natAbs + cntIdx k rest := by
  induction rest generalizing a pref with
  | nil => simp [collectAux, cntIdx]
  | cons q rest ih =>
    rcases q with ⟨j, sgn⟩
    simp only [collectAux]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hidx : cntIdx j ((j, sgn) :: rest) = cntIdx j rest + 1 := by simp [cntIdx]
      rw [hidx]
      have hstep := ih (a + if sgn then 1 else -1) (moveLetterLeft CZ j sgn pref)
      have habs : (a + if sgn then 1 else -1).natAbs ≤ a.natAbs + 1 := by
        cases sgn <;> simp <;> omega
      omega
    · simp only [hjk, ↓reduceIte]
      have hidx : cntIdx k ((j, sgn) :: rest) = cntIdx k rest := by
        simp [cntIdx, decide_eq_false hjk]
      rw [hidx]
      exact ih a (pref ++ [(j, sgn)])

/-- Recursive coefficient table `nextCoeff M₀ wk A u` for one collection pass of weight `wk ≥ 1`. -/
def nextCoeff (M₀ wk : ℕ) (hwk : 1 ≤ wk) (A : ℕ → ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun u rec =>
    A u + A wk * M₀ * ∑ v ∈ (Finset.Icc 1 (u - wk)).attach, rec v.1 (by
      show v.1 < u
      have hv1 := (Finset.mem_Icc.mp v.2).1
      have hv2 := (Finset.mem_Icc.mp v.2).2
      have := hwk
      omega)

lemma nextCoeff_eq (M₀ wk : ℕ) (hwk : 1 ≤ wk) (A : ℕ → ℕ) (u : ℕ) :
    nextCoeff M₀ wk hwk A u =
      A u + A wk * M₀ * ∑ v ∈ Finset.Icc 1 (u - wk), nextCoeff M₀ wk hwk A v := by
  conv_lhs => rw [nextCoeff, WellFounded.fix_eq]
  congr 2
  exact Finset.sum_attach (Finset.Icc 1 (u - wk)) (fun v => nextCoeff M₀ wk hwk A v)

/-- Potential-function invariant for one full collection pass `collectAux CZ k`. -/
lemma cntW_collectAux_potential (CZ : CentralZSeries D Gbar) (weight : Fin D → ℕ)
    (hw1 : ∀ i, 1 ≤ weight i)
    (hcomm_wt : ∀ j sgn' k sgn, ∀ p ∈ commLetters CZ j sgn' k sgn, weight j + weight k ≤ weight p.1)
    (M₀ : ℕ) (hM₀ : ∀ j sgn' k sgn, (commLetters CZ j sgn' k sgn).length ≤ M₀)
    (k : Fin D) (A : ℕ → ℕ) (L : ℕ) (a : ℤ) (pref rest : List (Fin D × Bool))
    (hinv : ∀ u : ℕ, 1 ≤ u →
      cntW weight u pref + cntW weight u rest +
        cntIdx k rest * M₀ *
          (∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v * (1 + L) ^ v) ≤
      nextCoeff M₀ (weight k) (hw1 k) A u * (1 + L) ^ u) :
    ∀ u : ℕ, 1 ≤ u →
      cntW weight u (collectAux CZ k a pref rest).2 ≤
        nextCoeff M₀ (weight k) (hw1 k) A u * (1 + L) ^ u := by
  induction rest generalizing a pref with
  | nil =>
    intro u hu
    have h := hinv u hu
    simp only [collectAux, cntW, cntIdx, List.filter_nil, List.length_nil, add_zero, zero_mul] at h ⊢
    exact h
  | cons q rest ih =>
    rcases q with ⟨j, sgn⟩
    simp only [collectAux]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      refine ih _ _ fun u hu => ?_
      have hu_inv := hinv u hu
      have hidx : cntIdx j ((j, sgn) :: rest) = cntIdx j rest + 1 := by simp [cntIdx]
      have hmove := cntW_moveLetterLeft_le CZ weight hw1 hcomm_wt M₀ hM₀ j sgn u pref
      have hle_sum : cntLE weight (u - weight j) pref ≤
          ∑ v ∈ Finset.Icc 1 (u - weight j), nextCoeff M₀ (weight j) (hw1 j) A v * (1 + L) ^ v := by
        rw [cntLE_eq_sum_cntW weight hw1]
        refine Finset.sum_le_sum fun v hv => ?_
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
        have hvv := hinv v hv1
        omega
      have hrest_le : cntW weight u rest ≤ cntW weight u ((j, sgn) :: rest) := by
        have h1 : (j, sgn) :: rest = [(j, sgn)] ++ rest := rfl
        rw [h1, cntW_append]
        omega
      rw [hidx] at hu_inv
      have hmul_le : M₀ * cntLE weight (u - weight j) pref ≤
          M₀ * ∑ v ∈ Finset.Icc 1 (u - weight j), nextCoeff M₀ (weight j) (hw1 j) A v * (1 + L) ^ v :=
        Nat.mul_le_mul_left M₀ hle_sum
      have hmul_add : (cntIdx j rest + 1) * M₀ *
            ∑ v ∈ Finset.Icc 1 (u - weight j), nextCoeff M₀ (weight j) (hw1 j) A v * (1 + L) ^ v =
          cntIdx j rest * M₀ *
            ∑ v ∈ Finset.Icc 1 (u - weight j), nextCoeff M₀ (weight j) (hw1 j) A v * (1 + L) ^ v +
          M₀ * ∑ v ∈ Finset.Icc 1 (u - weight j), nextCoeff M₀ (weight j) (hw1 j) A v * (1 + L) ^ v := by
        ring
      rw [hmul_add] at hu_inv
      omega
    · simp only [hjk, ↓reduceIte]
      refine ih _ _ fun u hu => ?_
      have hu_inv := hinv u hu
      have hidx : cntIdx k ((j, sgn) :: rest) = cntIdx k rest := by
        simp [cntIdx, decide_eq_false hjk]
      have hsame : cntW weight u (pref ++ [(j, sgn)]) + cntW weight u rest =
          cntW weight u pref + cntW weight u ((j, sgn) :: rest) := by
        have h1 : (j, sgn) :: rest = [(j, sgn)] ++ rest := rfl
        rw [cntW_append, h1, cntW_append]
        omega
      rw [hsame, ← hidx]
      exact hu_inv

/-- Single-step collection bound starting from `pref = []`. -/
lemma collectAux_bounds (CZ : CentralZSeries D Gbar) (weight : Fin D → ℕ)
    (hw1 : ∀ i, 1 ≤ weight i)
    (hcomm_wt : ∀ j sgn' k sgn, ∀ p ∈ commLetters CZ j sgn' k sgn, weight j + weight k ≤ weight p.1)
    (M₀ : ℕ) (hM₀ : ∀ j sgn' k sgn, (commLetters CZ j sgn' k sgn).length ≤ M₀)
    (k : Fin D) (A : ℕ → ℕ) (L : ℕ) (l : List (Fin D × Bool))
    (hl : ∀ u : ℕ, 1 ≤ u → cntW weight u l ≤ A u * (1 + L) ^ u) :
    ((collectAux CZ k 0 [] l).1).natAbs ≤ A (weight k) * (1 + L) ^ (weight k) ∧
    ∀ u : ℕ, 1 ≤ u →
      cntW weight u (collectAux CZ k 0 [] l).2 ≤
        nextCoeff M₀ (weight k) (hw1 k) A u * (1 + L) ^ u := by
  have hidx_le : cntIdx k l ≤ A (weight k) * (1 + L) ^ (weight k) :=
    (cntIdx_le_cntW weight k l).trans (hl (weight k) (hw1 k))
  refine ⟨?_, ?_⟩
  · have h1 := natAbs_collectAux_le CZ k 0 [] l
    simp only [Int.natAbs_zero, zero_add] at h1
    exact h1.trans hidx_le
  · refine cntW_collectAux_potential CZ weight hw1 hcomm_wt M₀ hM₀ k A L 0 [] l fun u hu => ?_
    simp only [cntW, List.filter_nil, List.length_nil, zero_add]
    have hpow : ∀ v ∈ Finset.Icc 1 (u - weight k), (1 + L) ^ v ≤ (1 + L) ^ (u - weight k) := by
      intro v hv
      exact Nat.pow_le_pow_right (by omega : 1 ≤ 1 + L) (Finset.mem_Icc.mp hv).2
    have hsum_le :
        ∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v * (1 + L) ^ v ≤
          (∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v) * (1 + L) ^ (u - weight k) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v hv => Nat.mul_le_mul_left _ (hpow v hv)
    by_cases hlt : u < weight k
    · have hsub0 : u - weight k = 0 := by omega
      have hIcc : Finset.Icc 1 (u - weight k) = ∅ := by rw [hsub0]; simp
      rw [hIcc, Finset.sum_empty, mul_zero, add_zero, nextCoeff_eq, hIcc, Finset.sum_empty, mul_zero, add_zero]
      exact hl u hu
    · have hle_wk : weight k ≤ u := by omega
      have hpow_mul : (1 + L) ^ weight k * (1 + L) ^ (u - weight k) = (1 + L) ^ u := by
        rw [← pow_add, Nat.add_sub_of_le hle_wk]
      have hterm : cntIdx k l * M₀ *
          (∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v * (1 + L) ^ v) ≤
          A (weight k) * M₀ *
            (∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v) * (1 + L) ^ u := by
        calc cntIdx k l * M₀ *
              (∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v * (1 + L) ^ v)
            ≤ (A (weight k) * (1 + L) ^ (weight k)) * M₀ *
              ((∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v) *
                (1 + L) ^ (u - weight k)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right M₀ hidx_le) hsum_le
          _ = A (weight k) * M₀ *
                (∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v) *
                ((1 + L) ^ weight k * (1 + L) ^ (u - weight k)) := by ring
          _ = A (weight k) * M₀ *
                (∑ v ∈ Finset.Icc 1 (u - weight k), nextCoeff M₀ (weight k) (hw1 k) A v) *
                (1 + L) ^ u := by rw [hpow_mul]
      rw [nextCoeff_eq, add_mul]
      exact Nat.add_le_add (hl u hu) hterm

/-- Full collector word-length bound in `Gbar` for any finite generating set `Sbar`. -/
lemma exists_quot_word_bound {hGbar : IsNilpotentOfStep c Gbar}
    (htf : ∀ x : Gbar, x ≠ 1 → ¬ IsOfFinOrder x)
    (CZ : CentralZSeries D Gbar) (weight : Fin D → ℕ)
    (hw_bounds : ∀ i, 1 ≤ weight i ∧ weight i ≤ c)
    (hw_mono : Monotone weight)
    (hbasis_mem : ∀ i, CZ.b i ∈ isolatedLCS hGbar (weight i))
    (hmem_hatG_iff : ∀ r : ℕ, 1 ≤ r → r ≤ c → ∀ x : Gbar,
      x ∈ isolatedLCS hGbar r ↔ ∀ i : Fin D, weight i < r → CZ.coord x i = 0)
    (Sbar : Finset Gbar) (hSbar_gen : Subgroup.closure (Sbar : Set Gbar) = ⊤)
    (hSbar_symm : ∀ s ∈ Sbar, s⁻¹ ∈ Sbar) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ (x : Gbar) (i : Fin D),
      |(CZ.coord x i : ℝ)| ≤ C_G * (1 + (wordLength Sbar x : ℝ)) ^ (weight i) := by
  classical
  have hw1 : ∀ i, 1 ≤ weight i := fun i => (hw_bounds i).1
  have hcomm_wt : ∀ j sgn' k sgn, ∀ p ∈ commLetters CZ j sgn' k sgn, weight j + weight k ≤ weight p.1 := by
    intro j sgn' k sgn p hp
    have hj_mem : (letterVal CZ (j, sgn'))⁻¹ ∈ isolatedLCS hGbar (weight j) := by
      cases sgn'
      · simp [letterVal, hbasis_mem j]
      · simp [letterVal, Subgroup.inv_mem _ (hbasis_mem j)]
    have hk_mem : (letterVal CZ (k, sgn))⁻¹ ∈ isolatedLCS hGbar (weight k) := by
      cases sgn
      · simp [letterVal, hbasis_mem k]
      · simp [letterVal, Subgroup.inv_mem _ (hbasis_mem k)]
    have hcm : ⁅(letterVal CZ (j, sgn'))⁻¹, (letterVal CZ (k, sgn))⁻¹⁆ ∈
        isolatedLCS hGbar (weight j + weight k) :=
      isolatedLCS_comm hGbar htf (hw1 j) (hw1 k) (Subgroup.commutator_mem_commutator hj_mem hk_mem)
    exact mem_normalLetters_weight_ge CZ weight hmem_hatG_iff htf (by have := hw1 j; omega) hcm p hp
  let M₀ : ℕ := (Finset.univ : Finset ((Fin D × Bool) × (Fin D × Bool))).sup
    (fun pq => (commLetters CZ pq.1.1 pq.1.2 pq.2.1 pq.2.2).length)
  have hM₀ : ∀ j sgn' k sgn, (commLetters CZ j sgn' k sgn).length ≤ M₀ := fun j sgn' k sgn =>
    Finset.le_sup (f := fun pq : (Fin D × Bool) × (Fin D × Bool) =>
      (commLetters CZ pq.1.1 pq.1.2 pq.2.1 pq.2.2).length) (Finset.mem_univ ((j, sgn'), (k, sgn)))
  let K₀ : ℕ := Sbar.sup (fun s => (normalLetters CZ s).length)
  -- Inductive collection from index `0` up to `m ≤ D`
  have hcollect_stage : ∀ m : ℕ, m ≤ D →
      ∃ (C_exp : (i : Fin D) → i.1 < m → ℕ) (A_rem : ℕ → ℕ),
        ∀ (L : ℕ) (l₀ : List (Fin D × Bool)),
          (∀ u : ℕ, 1 ≤ u → cntW weight u l₀ ≤ K₀ * (1 + L) ^ u) →
          ∃ (a : (i : Fin D) → i.1 < m → ℤ) (rem : List (Fin D × Bool)),
            (∀ p ∈ rem, m ≤ p.1.1) ∧
            orderedBitProd (fun i : Fin D => if hi : i.1 < m then (CZ.b i) ^ (a i hi) else 1) (fun _ => true) *
              letterListProd CZ rem = letterListProd CZ l₀ ∧
            (∀ (i : Fin D) (hi : i.1 < m), (a i hi).natAbs ≤ C_exp i hi * (1 + L) ^ (weight i)) ∧
            (∀ u : ℕ, 1 ≤ u → cntW weight u rem ≤ A_rem u * (1 + L) ^ u) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ => K₀, fun L l₀ hl₀ => ?_⟩
      refine ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), l₀, fun p _ => Nat.zero_le _, ?_,
        fun _ hi => absurd hi (Nat.not_lt_zero _), hl₀⟩
      have h1 : (fun i : Fin D => if hi : i.1 < 0 then (CZ.b i) ^ (absurd hi (Nat.not_lt_zero _) : ℤ) else 1) =
          fun _ => 1 := funext fun i => by simp
      rw [h1, orderedBitProd_true_one, one_mul]
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨C_prev, A_prev, hprev⟩
      let k₀ : Fin D := ⟨m, hm⟩
      refine ⟨fun i hi => if hlt : i.1 < m then C_prev i hlt else A_prev (weight k₀),
        nextCoeff M₀ (weight k₀) (hw1 k₀) A_prev, fun L l₀ hl₀ => ?_⟩
      rcases hprev L l₀ hl₀ with ⟨a_prev, rem_prev, hrem_ge, hprod_prev, ha_prev, hcnt_prev⟩
      let res := collectAux CZ k₀ 0 [] rem_prev
      rcases collectAux_bounds CZ weight hw1 hcomm_wt M₀ hM₀ k₀ A_prev L rem_prev hcnt_prev with
        ⟨hres_abs, hres_cnt⟩
      refine ⟨fun i hi => if hlt : i.1 < m then a_prev i hlt else res.1, res.2, ?_, ?_, ?_, hres_cnt⟩
      · intro p hp
        have := mem_collectAux_gt CZ weight hw1 hw_mono hcomm_wt k₀ 0 [] rem_prev
          (fun _ h => by cases h) hrem_ge p hp
        change m < p.1.1 at this
        omega
      · have hprod_step := letterListProd_collectAux CZ k₀ 0 [] rem_prev
        simp only [zpow_zero, letterListProd_nil, one_mul] at hprod_step
        have hbit_split :
            orderedBitProd (fun i : Fin D => if hi : i.1 < m + 1 then
              (CZ.b i) ^ (if hlt : i.1 < m then a_prev i hlt else res.1) else 1) (fun _ => true) =
            orderedBitProd (fun i : Fin D => if hi : i.1 < m then (CZ.b i) ^ (a_prev i hi) else 1) (fun _ => true) *
              (CZ.b k₀) ^ res.1 := by
          rw [orderedBitProd_true_split m]
          congr 1
          · refine orderedBitProd_true_congr fun i => ?_
            by_cases h1 : i.1 < m
            · have h2 : i.1 < m + 1 := by omega
              simp [h1, h2]
            · simp [h1]
          · have hcongr : (fun i : Fin D => if m ≤ i.1 then
                (if hi : i.1 < m + 1 then (CZ.b i) ^ (if hlt : i.1 < m then a_prev i hlt else res.1) else 1) else 1) =
                (fun i : Fin D => if i = k₀ then (CZ.b k₀) ^ res.1 else 1) := by
              funext i
              by_cases h : i = k₀
              · subst h; simp [k₀]
              · have hne : i.1 ≠ m := fun h1 => h (Fin.ext h1)
                by_cases h1 : m ≤ i.1
                · have h2 : ¬ i.1 < m + 1 := by omega
                  simp [h, h1, h2]
                · simp [h, h1]
            rw [hcongr, orderedBitProd_true_single]
        rw [hbit_split, mul_assoc, hprod_step, hprod_prev]
      · intro i hi
        dsimp only
        split_ifs with hlt
        · exact ha_prev i hlt
        · have hi_eq : i = k₀ := Fin.ext (by change i.1 = m; omega)
          subst hi_eq
          exact hres_abs
  rcases hcollect_stage D (le_refl D) with ⟨C_exp, _, hD⟩
  let C_nat : ℕ := 1 + (Finset.univ : Finset (Fin D)).sup (fun i => C_exp i i.2)
  refine ⟨(C_nat : ℝ), by positivity, fun x i => ?_⟩
  -- Express `x` as a minimal-length word `w` in `Sbar`
  have hnonempty : {n : ℕ | ∃ w : List Gbar, w.length = n ∧ (∀ s ∈ w, s ∈ Sbar) ∧ w.prod = x}.Nonempty := by
    have hx_mem : x ∈ Subgroup.closure (Sbar : Set Gbar) := hSbar_gen ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction
      (p := fun g _ => {n : ℕ | ∃ w : List Gbar, w.length = n ∧ (∀ s ∈ w, s ∈ Sbar) ∧ w.prod = g}.Nonempty)
      ?_ ?_ ?_ ?_ hx_mem
    · intro s hs; exact ⟨1, [s], rfl, (fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact hs), by simp⟩
    · exact ⟨0, [], rfl, (fun _ h => nomatch h), rfl⟩
    · rintro g₁ g₂ _ _ ⟨n₁, w₁, hlen₁, hw₁, hp₁⟩ ⟨n₂, w₂, hlen₂, hw₂, hp₂⟩
      refine ⟨n₁ + n₂, w₁ ++ w₂, by simp [hlen₁, hlen₂], fun s hs => ?_, by simp [hp₁, hp₂]⟩
      rcases List.mem_append.mp hs with h | h
      · exact hw₁ s h
      · exact hw₂ s h
    · rintro g _ ⟨n, w, hlen, hw, hp⟩
      refine ⟨n, (w.map Inv.inv).reverse, by simp [hlen], fun s hs => ?_, ?_⟩
      · rw [List.mem_reverse, List.mem_map] at hs
        rcases hs with ⟨t, ht, rfl⟩
        exact hSbar_symm t (hw t ht)
      · rw [← hp]
        clear hp hlen hw
        induction w with
        | nil => simp
        | cons a rest ih => simp [ih]
  rcases Nat.sInf_mem hnonempty with ⟨w, hw_len, hw_mem, hw_prod⟩
  let L := wordLength Sbar x
  have hL : w.length = L := hw_len
  let l₀ : List (Fin D × Bool) := w.flatMap (fun s => normalLetters CZ s)
  have hl₀_prod : letterListProd CZ l₀ = x := by
    rw [← hw_prod]
    dsimp only [l₀]
    clear hw_prod hw_len hw_mem hL l₀
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rw [List.flatMap_cons, letterListProd_append, letterListProd_normalLetters, ih, List.prod_cons]
  have hl₀_len : l₀.length ≤ K₀ * L := by
    rw [← hL]
    have haux : ∀ (ws : List Gbar), (∀ s ∈ ws, s ∈ Sbar) →
        (ws.flatMap (fun s => normalLetters CZ s)).length ≤ K₀ * ws.length := by
      intro ws hws
      induction ws with
      | nil => simp
      | cons s rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, mul_add, mul_one]
        have hs : (normalLetters CZ s).length ≤ K₀ :=
          Finset.le_sup (f := fun t => (normalLetters CZ t).length) (hws s (List.mem_cons_self ..))
        have hr := ih (fun t ht => hws t (List.mem_cons_of_mem _ ht))
        omega
    exact haux w hw_mem
  have hl₀_cnt : ∀ u : ℕ, 1 ≤ u → cntW weight u l₀ ≤ K₀ * (1 + L) ^ u := by
    intro u hu
    have h1 : cntW weight u l₀ ≤ l₀.length := List.length_filter_le _ _
    have h2 : L ≤ (1 + L) ^ u := by
      have : 1 + L ≤ (1 + L) ^ u := Nat.le_self_pow (by omega : u ≠ 0) (1 + L)
      omega
    exact h1.trans (hl₀_len.trans (Nat.mul_le_mul_left K₀ h2))
  rcases hD L l₀ hl₀_cnt with ⟨a, rem, hrem_ge, hprod_D, ha_bound, _⟩
  have hrem_nil : rem = [] := by
    cases rem with
    | nil => rfl
    | cons p rest =>
      have := hrem_ge p (List.mem_cons_self ..)
      have := p.1.2
      omega
  rw [hrem_nil, letterListProd_nil, mul_one, hl₀_prod] at hprod_D
  have hcoord_eq : CZ.coord x = fun j => a j j.2 := by
    have hnf : x = orderedBitProd (fun j : Fin D => (CZ.b j) ^ (a j j.2)) (fun _ => true) := by
      rw [← hprod_D]
      refine orderedBitProd_true_congr fun j => by simp [j.2]
    rw [hnf, CZ.coord_orderedBitProd]
  have habs_nat : (CZ.coord x i).natAbs ≤ C_nat * (1 + L) ^ (weight i) := by
    rw [hcoord_eq]
    have h1 := ha_bound i i.2
    have h2 : C_exp i i.2 ≤ C_nat := by
      have hsup : C_exp i i.2 ≤ (Finset.univ : Finset (Fin D)).sup (fun j => C_exp j j.2) :=
        Finset.le_sup (f := fun j : Fin D => C_exp j j.2) (Finset.mem_univ i)
      omega
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hreal : ((CZ.coord x i).natAbs : ℝ) ≤ (C_nat : ℝ) * (1 + (L : ℝ)) ^ (weight i) := by
    exact_mod_cast habs_nat
  have habs_eq : |(CZ.coord x i : ℝ)| = ((CZ.coord x i).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  rw [habs_eq]
  exact hreal

end Collector

/-- Word length only decreases under a group homomorphism mapping `S` into `S.image φ`. -/
lemma wordLength_image_le {G H : Type*} [Group G] [Group H] [DecidableEq H]
    (φ : G →* H) (S : Finset G) (hS : IsSymmetricGenSet S) (g : G) :
    wordLength (S.image φ) (φ g) ≤ wordLength S g := by
  have hnonempty : {n : ℕ | ∃ w : List G, w.length = n ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g}.Nonempty := by
    have hg : g ∈ Subgroup.closure (S : Set G) := hS.2 ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction
      (p := fun x _ => {n : ℕ | ∃ w : List G, w.length = n ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = x}.Nonempty)
      ?_ ?_ ?_ ?_ hg
    · intro s hs; exact ⟨1, [s], rfl, (fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact hs), by simp⟩
    · exact ⟨0, [], rfl, (fun _ h => nomatch h), rfl⟩
    · rintro x y _ _ ⟨n₁, w₁, hl₁, hw₁, hp₁⟩ ⟨n₂, w₂, hl₂, hw₂, hp₂⟩
      refine ⟨n₁ + n₂, w₁ ++ w₂, by simp [hl₁, hl₂], fun s hs => ?_, by simp [hp₁, hp₂]⟩
      rcases List.mem_append.mp hs with h | h
      · exact hw₁ s h
      · exact hw₂ s h
    · rintro x _ ⟨n, w, hl, hw, hp⟩
      refine ⟨n, (w.map Inv.inv).reverse, by simp [hl], fun s hs => ?_, ?_⟩
      · rw [List.mem_reverse, List.mem_map] at hs
        rcases hs with ⟨t, ht, rfl⟩
        exact hS.1 t (hw t ht)
      · rw [← hp]
        clear hp hl hw
        induction w with
        | nil => simp
        | cons a rest ih => simp [ih]
  rcases Nat.sInf_mem hnonempty with ⟨w, hw_len, hw_mem, hw_prod⟩
  refine Nat.sInf_le ?_
  refine ⟨w.map φ, ?_, fun t ht => ?_, by rw [← map_list_prod, hw_prod]⟩
  · simp [hw_len]; rfl
  · rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    exact Finset.mem_image_of_mem φ (hw_mem s hs)

/-- Lemma 13(a): Every finitely generated `c`-step nilpotent group has every subgroup finitely
generated, finite normal torsion subgroup, and a full `MalcevCoords` system. -/
theorem lem_malcev_a {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (S : Finset G) (hS : IsSymmetricGenSet S) :
    (∀ H : Subgroup G, Subgroup.FG H) ∧ Nonempty (MalcevCoords c G S) := by
  classical
  have hGfg : (⊤ : Subgroup G).FG := (subgroup_fg_iff_finset ⊤).mpr ⟨S, hS.2⟩
  have hall_fg : ∀ H : Subgroup G, Subgroup.FG H := (nilpotent_fg_and_torsion_finite c hG.1).1 hG hGfg
  let torSub := nilpotentTorSub hG
  have htor_norm : torSub.Normal := nilpotentTorSub_normal hG
  have htor_fin : Finite torSub := nilpotentTorSub_finite hG hGfg
  let Gbar := G ⧸ torSub
  let π := QuotientGroup.mk' torSub
  have hGbar_step : IsNilpotentOfStep c Gbar :=
    isNilpotentOfStep_of_surjective hG π (QuotientGroup.mk'_surjective torSub)
  have hGbar_tf : ∀ x : Gbar, x ≠ 1 → ¬ IsOfFinOrder x :=
    quotient_nilpotentTorSub_torsionFree hG
  let Sbar : Finset Gbar := S.image (QuotientGroup.mk (s := torSub))
  have hSbar_gen : Subgroup.closure (Sbar : Set Gbar) = ⊤ := by
    have : Sbar = S.image π := rfl
    rw [this, Finset.coe_image, ← MonoidHom.map_closure, hS.2,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective torSub)]
  have hSbar_symm : ∀ s ∈ Sbar, s⁻¹ ∈ Sbar := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨g, hg, rfl⟩
    exact Finset.mem_image.mpr ⟨g⁻¹, hS.1 g hg, rfl⟩
  have hGbar_fg : (⊤ : Subgroup Gbar).FG := (subgroup_fg_iff_finset ⊤).mpr ⟨Sbar, hSbar_gen⟩
  rcases exists_centralZSeries_of_isolatedLCS hGbar_step hGbar_fg hGbar_tf with
    ⟨D, CZ, weight, hw_bounds, hw_mono, hbasis_mem, hmem_hatG_iff, hbasis_indep⟩
  rcases CZ.exists_polys with ⟨mulPoly, invPoly, powPoly, hmul, hinv, hpow⟩
  rcases exists_quot_word_bound hGbar_tf CZ weight hw_bounds hw_mono hbasis_mem hmem_hatG_iff
    Sbar hSbar_gen hSbar_symm with ⟨C_G, hCG_pos, hquot_bound⟩
  refine ⟨hall_fg, ⟨{
    torSub := torSub
    tor_carrier := rfl
    tor_normal := htor_norm
    tor_finite := htor_fin
    hatG := isolatedLCS hGbar_step
    hatG_one := isolatedLCS_one hGbar_step
    hatG_gt := fun r hr => isolatedLCS_gt hGbar_step hGbar_tf hr
    hatG_anti := fun r hr => isolatedLCS_anti hGbar_step hGbar_tf hr
    hatG_normal := fun r => isolatedLCS_normal hGbar_step r
    hatG_isolated := fun r hr1 hrc x => isolatedLCS_mem_iff hGbar_step hr1 hrc x
    hatG_comm := fun r s hr hs => isolatedLCS_comm hGbar_step hGbar_tf hr hs
    D := D
    weight := weight
    weight_bounds := hw_bounds
    weight_mono := hw_mono
    basis := CZ.b
    basis_mem := hbasis_mem
    basis_indep := hbasis_indep
    coord := CZ.coord
    coord_bijective := CZ.coord_bijective
    normal_form := CZ.normal_form
    mulPoly := mulPoly
    mul_eq := hmul
    invPoly := invPoly
    inv_eq := hinv
    powPoly := powPoly
    pow_eq := hpow
    C_G := C_G
    C_G_pos := hCG_pos
    quot_word_bound := fun x i => by
      convert hquot_bound x i
    word_bound := fun g i => by
      have h1 := hquot_bound (QuotientGroup.mk g) i
      have hle : wordLength Sbar (QuotientGroup.mk g) ≤ wordLength S g :=
        wordLength_image_le π S hS g
      have hleR : (1 : ℝ) + (wordLength Sbar (QuotientGroup.mk g) : ℝ) ≤
          1 + (wordLength S g : ℝ) := by
        have : (wordLength Sbar (QuotientGroup.mk g) : ℝ) ≤ (wordLength S g : ℝ) := by exact_mod_cast hle
        linarith
      have hpow_le : (1 + (wordLength Sbar (QuotientGroup.mk g) : ℝ)) ^ (weight i) ≤
          (1 + (wordLength S g : ℝ)) ^ (weight i) :=
        pow_le_pow_left₀ (by positivity) hleR (weight i)
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCG_pos))
  }⟩⟩

/-! ## Section 7: Lemma 13(b) (`lem_malcev_b_hom`, `lem_malcev_b_engel`) and Lemma 13(c) (`lem_malcev_c`) -/

section MalcevBC

lemma hatG_antitone {c : ℕ} {G : Type*} [Group G] {S : Finset G} (MC : MalcevCoords c G S)
    {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    MC.hatG r₂ ≤ MC.hatG r₁ := by
  have haux : ∀ k : ℕ, MC.hatG (r₁ + k) ≤ MC.hatG r₁ := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact (MC.hatG_anti (r₁ + k) (by omega)).trans ih
  have := haux (r₂ - r₁)
  rwa [Nat.add_sub_of_le hle] at this

lemma orderedBitProd_split_weight {G : Type*} [Group G] {D : ℕ} (weight : Fin D → ℕ)
    (hw_mono : Monotone weight) (r : ℕ) (f : Fin D → G) :
    orderedBitProd f (fun _ => true) =
      orderedBitProd (fun i : Fin D => if weight i < r then f i else 1) (fun _ => true) *
      orderedBitProd (fun i : Fin D => if weight i = r then f i else 1) (fun _ => true) *
      orderedBitProd (fun i : Fin D => if r < weight i then f i else 1) (fun _ => true) := by
  classical
  -- Split at first index with `r ≤ weight i`, then first index with `r + 1 ≤ weight i`
  let k₁ : ℕ := (Finset.univ.filter (fun i : Fin D => weight i < r)).card
  let k₂ : ℕ := (Finset.univ.filter (fun i : Fin D => weight i ≤ r)).card
  have hlt_iff : ∀ i : Fin D, weight i < r ↔ i.1 < k₁ := by
    intro i
    let A := Finset.univ.filter (fun j : Fin D => weight j < r)
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun j : Fin D => j.1 ≤ i.1) ⊆ A := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hw_mono hj.2) hi⟩
      have hcard_le : (Finset.univ.filter (fun j : Fin D => j.1 ≤ i.1)).card ≤ A.card :=
        Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun j : Fin D => j.1 ≤ i.1)).card = i.1 + 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin D => j.1 ≤ i.1)).card = (Finset.range (i.1 + 1)).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            rw [Finset.mem_range] at hn
            refine ⟨⟨n, by omega⟩, ?_, rfl⟩
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, show n ≤ i.1 by omega⟩
        rw [hbij, Finset.card_range]
      change i.1 < A.card
      omega
    · intro hik
      by_contra hge
      have hsub : A ⊆ Finset.univ.filter (fun j : Fin D => j.1 < i.1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hij
        have hle : i ≤ j := show i.1 ≤ j.1 by omega
        have := hw_mono hle
        omega
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun j : Fin D => j.1 < i.1)).card = i.1 := by
        have hbij : (Finset.univ.filter (fun j : Fin D => j.1 < i.1)).card = (Finset.range i.1).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr hj.2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            rw [Finset.mem_range] at hn
            refine ⟨⟨n, by omega⟩, ?_, rfl⟩
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hn⟩
        rw [hbij, Finset.card_range]
      change i.1 < A.card at hik
      omega
  have hle_iff : ∀ i : Fin D, weight i ≤ r ↔ i.1 < k₂ := by
    intro i
    let A := Finset.univ.filter (fun j : Fin D => weight j ≤ r)
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun j : Fin D => j.1 ≤ i.1) ⊆ A := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, (hw_mono hj.2).trans hi⟩
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun j : Fin D => j.1 ≤ i.1)).card = i.1 + 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin D => j.1 ≤ i.1)).card = (Finset.range (i.1 + 1)).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            rw [Finset.mem_range] at hn
            refine ⟨⟨n, by omega⟩, ?_, rfl⟩
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, show n ≤ i.1 by omega⟩
        rw [hbij, Finset.card_range]
      change i.1 < A.card
      omega
    · intro hik
      by_contra hgt
      have hsub : A ⊆ Finset.univ.filter (fun j : Fin D => j.1 < i.1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hij
        have hle : i ≤ j := show i.1 ≤ j.1 by omega
        have := hw_mono hle
        omega
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun j : Fin D => j.1 < i.1)).card = i.1 := by
        have hbij : (Finset.univ.filter (fun j : Fin D => j.1 < i.1)).card = (Finset.range i.1).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr hj.2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            rw [Finset.mem_range] at hn
            refine ⟨⟨n, by omega⟩, ?_, rfl⟩
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hn⟩
        rw [hbij, Finset.card_range]
      change i.1 < A.card at hik
      omega
  rw [orderedBitProd_true_split k₁ f,
    orderedBitProd_true_split k₂ (fun i : Fin D => if k₁ ≤ i.1 then f i else 1), ← mul_assoc]
  congr 1
  · congr 1
    · refine orderedBitProd_true_congr fun i => ?_
      by_cases h : weight i < r
      · simp [h, (hlt_iff i).mp h]
      · simp [h, mt (hlt_iff i).mpr h]
    · refine orderedBitProd_true_congr fun i => ?_
      by_cases heq : weight i = r
      · have h1 : ¬ i.1 < k₁ := mt (hlt_iff i).mpr (by omega)
        have h2 : i.1 < k₂ := (hle_iff i).mp (by omega)
        simp [heq, h2, show k₁ ≤ i.1 by omega]
      · by_cases hlt : weight i < r
        · have h1 : i.1 < k₁ := (hlt_iff i).mp hlt
          simp [heq, show ¬ k₁ ≤ i.1 by omega]
        · have h2 : ¬ i.1 < k₂ := mt (hle_iff i).mpr (by omega)
          simp [heq, h2]
  · refine orderedBitProd_true_congr fun i => ?_
    by_cases hgt : r < weight i
    · have h1 : ¬ i.1 < k₁ := mt (hlt_iff i).mpr (by omega)
      have h2 : ¬ i.1 < k₂ := mt (hle_iff i).mpr (by omega)
      simp [hgt, show k₁ ≤ i.1 by omega, show k₂ ≤ i.1 by omega]
    · have h2 : i.1 < k₂ := (hle_iff i).mp (by omega)
      simp [hgt, show ¬ k₂ ≤ i.1 by omega]

lemma mem_hatG_iff_coord_zero {c : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) {r : ℕ} (hr1 : 1 ≤ r) (hrc : r ≤ c + 1) (x : G ⧸ MC.torSub) :
    x ∈ MC.hatG r ↔ ∀ i : Fin MC.D, MC.weight i < r → MC.coord x i = 0 := by
  have : MC.torSub.Normal := MC.tor_normal
  constructor
  · intro hx
    have hstep : ∀ s : ℕ, s ≤ r → ∀ i : Fin MC.D, MC.weight i < s → MC.coord x i = 0 := by
      intro s
      induction s with
      | zero => intro _ i hi; omega
      | succ s ih =>
        intro hs i hi
        by_cases hlt : MC.weight i < s
        · exact ih (by omega) i hlt
        · have heq : MC.weight i = s := by omega
          have hs1 : 1 ≤ s := by have := (MC.weight_bounds i).1; omega
          have hsc : s ≤ c := by omega
          have hnf := MC.normal_form x
          rw [orderedBitProd_split_weight MC.weight MC.weight_mono s] at hnf
          have hpref : orderedBitProd
              (fun j : Fin MC.D => if MC.weight j < s then (MC.basis j) ^ (MC.coord x j) else 1)
              (fun _ => true) = 1 := by
            have hcongr : (fun j : Fin MC.D => if MC.weight j < s then (MC.basis j) ^ (MC.coord x j) else 1) =
                fun _ => 1 := funext fun j => by
              split_ifs with hj
              · rw [ih (by omega) j hj, zpow_zero]
              · rfl
            rw [hcongr, orderedBitProd_true_one]
          have hsuf : orderedBitProd
              (fun j : Fin MC.D => if s < MC.weight j then (MC.basis j) ^ (MC.coord x j) else 1)
              (fun _ => true) ∈ MC.hatG (s + 1) := by
            rw [orderedBitProd_true_eq_list_prod]
            refine Subgroup.list_prod_mem (MC.hatG (s + 1)) fun g hg => ?_
            rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩
            split_ifs with hj
            · exact Subgroup.zpow_mem _ (hatG_antitone MC (by omega) (by omega) (MC.basis_mem j)) _
            · exact Subgroup.one_mem _
          have hxs1 : x ∈ MC.hatG (s + 1) := hatG_antitone MC (by omega) hs hx
          rw [hpref, one_mul] at hnf
          have hmid : orderedBitProd
              (fun j : Fin MC.D => if MC.weight j = s then (MC.basis j) ^ (MC.coord x j) else 1)
              (fun _ => true) ∈ MC.hatG (s + 1) := by
            have hmul : orderedBitProd
                (fun j : Fin MC.D => if MC.weight j = s then (MC.basis j) ^ (MC.coord x j) else 1)
                (fun _ => true) =
                x * (orderedBitProd
                  (fun j : Fin MC.D => if s < MC.weight j then (MC.basis j) ^ (MC.coord x j) else 1)
                  (fun _ => true))⁻¹ := eq_mul_inv_of_mul_eq hnf.symm
            rw [hmul]
            exact (MC.hatG (s + 1)).mul_mem hxs1 ((MC.hatG (s + 1)).inv_mem hsuf)
          exact MC.basis_indep s (MC.coord x) hs1 hsc hmid i heq
    exact hstep r (le_refl r)
  · intro hall
    rw [MC.normal_form x, orderedBitProd_true_eq_list_prod]
    refine Subgroup.list_prod_mem (MC.hatG r) fun g hg => ?_
    rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩
    by_cases hlt : MC.weight i < r
    · rw [hall i hlt, zpow_zero]; exact Subgroup.one_mem _
    · exact Subgroup.zpow_mem _ (hatG_antitone MC hr1 (by omega) (MC.basis_mem i)) _

lemma coord_mul_eq_add_on_hatG {c : ℕ} {G : Type*} [Group G] {S : Finset G}
    (MC : MalcevCoords c G S) [MC.torSub.Normal] {r : ℕ} (hr1 : 1 ≤ r) (hrc : r ≤ c)
    {x y : G ⧸ MC.torSub} (hx : x ∈ MC.hatG r) (hy : y ∈ MC.hatG r)
    (i : Fin MC.D) (hi : MC.weight i = r) :
    MC.coord (x * y) i = MC.coord x i + MC.coord y i := by
  have : (MC.hatG (r + 1)).Normal := MC.hatG_normal (r + 1)
  let π := QuotientGroup.mk' (MC.hatG (r + 1))
  have hcomm_r : ∀ a ∈ MC.hatG r, ∀ b ∈ MC.hatG r, Commute (π a) (π b) := by
    intro a ha b hb
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (mk'_eq_one_iff (MC.hatG (r + 1)) _).mpr
      (hatG_antitone MC (by omega) (by omega : r + 1 ≤ r + r)
        (MC.hatG_comm r r hr1 hr1 (Subgroup.commutator_mem_commutator ha hb)))
  have hsplit_pi : ∀ w ∈ MC.hatG r,
      π w = π (orderedBitProd (fun j : Fin MC.D => if MC.weight j = r then (MC.basis j) ^ (MC.coord w j) else 1)
        (fun _ => true)) := by
    intro w hw
    have hnf := MC.normal_form w
    rw [orderedBitProd_split_weight MC.weight MC.weight_mono r] at hnf
    have hpref : orderedBitProd
        (fun j : Fin MC.D => if MC.weight j < r then (MC.basis j) ^ (MC.coord w j) else 1)
        (fun _ => true) = 1 := by
      have hcongr : (fun j : Fin MC.D => if MC.weight j < r then (MC.basis j) ^ (MC.coord w j) else 1) =
          fun _ => 1 := funext fun j => by
        split_ifs with hj
        · rw [(mem_hatG_iff_coord_zero MC hr1 (by omega) w).mp hw j hj, zpow_zero]
        · rfl
      rw [hcongr, orderedBitProd_true_one]
    have hsuf : orderedBitProd
        (fun j : Fin MC.D => if r < MC.weight j then (MC.basis j) ^ (MC.coord w j) else 1)
        (fun _ => true) ∈ MC.hatG (r + 1) := by
      rw [orderedBitProd_true_eq_list_prod]
      refine Subgroup.list_prod_mem (MC.hatG (r + 1)) fun g hg => ?_
      rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩
      split_ifs with hj
      · exact Subgroup.zpow_mem _ (hatG_antitone MC (by omega) (by omega) (MC.basis_mem j)) _
      · exact Subgroup.one_mem _
    rw [hpref, one_mul] at hnf
    calc π w = π (_ * _) := congrArg π hnf
      _ = π _ * π _ := map_mul π _ _
      _ = π _ * 1 := by rw [(mk'_eq_one_iff (MC.hatG (r + 1)) _).mpr hsuf]
      _ = π _ := mul_one _
  have hprod_mul : ∀ (a b : Fin MC.D → ℤ),
      π (orderedBitProd (fun j : Fin MC.D => if MC.weight j = r then (MC.basis j) ^ (a j) else 1) (fun _ => true)) *
      π (orderedBitProd (fun j : Fin MC.D => if MC.weight j = r then (MC.basis j) ^ (b j) else 1) (fun _ => true)) =
      π (orderedBitProd (fun j : Fin MC.D => if MC.weight j = r then (MC.basis j) ^ (a j + b j) else 1)
        (fun _ => true)) := by
    intro a b
    have haux : ∀ (n : ℕ) (f₁ f₂ : Fin n → G ⧸ MC.torSub),
        (∀ j, f₁ j ∈ MC.hatG r) → (∀ j, f₂ j ∈ MC.hatG r) →
        π (orderedBitProd f₁ (fun _ => true)) * π (orderedBitProd f₂ (fun _ => true)) =
          π (orderedBitProd (fun j => f₁ j * f₂ j) (fun _ => true)) := by
      intro n
      induction n with
      | zero => intro _ _ _ _; simp [orderedBitProd]
      | succ n ih =>
        intro f₁ f₂ hf₁ hf₂
        simp only [orderedBitProd, ↓reduceIte, map_mul]
        have hmem_p : orderedBitProd (fun j : Fin n => f₂ j.castSucc) (fun _ => true) ∈ MC.hatG r := by
          rw [orderedBitProd_true_eq_list_prod]
          exact Subgroup.list_prod_mem _ fun g hg => by rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩; exact hf₂ j.castSucc
        have hc := hcomm_r _ (hf₁ ⟨n, Nat.lt_succ_self n⟩) _ hmem_p
        calc π (orderedBitProd (fun j : Fin n => f₁ j.castSucc) (fun _ => true)) * π (f₁ ⟨n, Nat.lt_succ_self n⟩) *
              (π (orderedBitProd (fun j : Fin n => f₂ j.castSucc) (fun _ => true)) * π (f₂ ⟨n, Nat.lt_succ_self n⟩))
            = π (orderedBitProd (fun j : Fin n => f₁ j.castSucc) (fun _ => true)) *
                (π (f₁ ⟨n, Nat.lt_succ_self n⟩) * π (orderedBitProd (fun j : Fin n => f₂ j.castSucc) (fun _ => true))) *
                π (f₂ ⟨n, Nat.lt_succ_self n⟩) := by group
          _ = π (orderedBitProd (fun j : Fin n => f₁ j.castSucc) (fun _ => true)) *
                (π (orderedBitProd (fun j : Fin n => f₂ j.castSucc) (fun _ => true)) * π (f₁ ⟨n, Nat.lt_succ_self n⟩)) *
                π (f₂ ⟨n, Nat.lt_succ_self n⟩) := by rw [hc.eq]
          _ = (π (orderedBitProd (fun j : Fin n => f₁ j.castSucc) (fun _ => true)) *
                π (orderedBitProd (fun j : Fin n => f₂ j.castSucc) (fun _ => true))) *
                (π (f₁ ⟨n, Nat.lt_succ_self n⟩) * π (f₂ ⟨n, Nat.lt_succ_self n⟩)) := by group
          _ = π (orderedBitProd (fun j : Fin n => f₁ j.castSucc * f₂ j.castSucc) (fun _ => true)) *
                (π (f₁ ⟨n, Nat.lt_succ_self n⟩) * π (f₂ ⟨n, Nat.lt_succ_self n⟩)) := by
                rw [ih _ _ (fun j => hf₁ j.castSucc) (fun j => hf₂ j.castSucc)]
    have hmem_fn : ∀ (v : Fin MC.D → ℤ) (j : Fin MC.D),
        (if MC.weight j = r then (MC.basis j) ^ (v j) else 1) ∈ MC.hatG r := by
      intro v j
      by_cases hj : MC.weight j = r
      · simp only [hj, ↓reduceIte]
        rw [← hj]
        exact Subgroup.zpow_mem _ (MC.basis_mem j) _
      · simp only [hj, ↓reduceIte]
        exact Subgroup.one_mem _
    rw [haux MC.D _ _ (hmem_fn a) (hmem_fn b)]
    congr 1
    refine orderedBitProd_true_congr fun j => ?_
    split_ifs with hj
    · rw [zpow_add]
    · simp
  have heq_pi : π (orderedBitProd (fun j : Fin MC.D =>
      if MC.weight j = r then (MC.basis j) ^ (MC.coord x j + MC.coord y j - MC.coord (x * y) j) else 1)
      (fun _ => true)) = 1 := by
    have h1 := hprod_mul (fun j => MC.coord x j + MC.coord y j - MC.coord (x * y) j) (MC.coord (x * y))
    have hadd : orderedBitProd (fun j : Fin MC.D =>
        if MC.weight j = r then (MC.basis j) ^ ((MC.coord x j + MC.coord y j - MC.coord (x * y) j) + MC.coord (x * y) j) else 1)
        (fun _ => true) =
      orderedBitProd (fun j : Fin MC.D =>
        if MC.weight j = r then (MC.basis j) ^ (MC.coord x j + MC.coord y j) else 1) (fun _ => true) :=
      orderedBitProd_true_congr fun j => by
        by_cases hj : MC.weight j = r
        · simp only [hj, ↓reduceIte, sub_add_cancel]
        · simp only [hj, ↓reduceIte]
    rw [hadd, ← hprod_mul (MC.coord x) (MC.coord y), ← hsplit_pi x hx, ← hsplit_pi y hy] at h1
    rw [← map_mul π x y, hsplit_pi (x * y) ((MC.hatG r).mul_mem hx hy)] at h1
    exact mul_eq_right.mp h1
  have hmem := (mk'_eq_one_iff (MC.hatG (r + 1)) _).mp heq_pi
  have h0 := MC.basis_indep r (fun j => MC.coord x j + MC.coord y j - MC.coord (x * y) j) hr1 hrc hmem i hi
  linarith

/-- Lemma 13(b) (first sentence): Every subgroup homomorphism `φ : H → ℤ` on a finitely generated
`c`-step nilpotent group `G` is a rational polynomial in any Mal'cev coordinate system `MC`. -/
theorem lem_malcev_b_hom {c : ℕ} {G : Type*} [Group G] (_hG : IsNilpotentOfStep c G)
    (S : Finset G) (_hS : IsSymmetricGenSet S) (MC : MalcevCoords c G S)
    (H : Subgroup G) (φ : IntHom H) :
    ∃ Q : MvPolynomial (Fin MC.D) ℚ, ∀ g : H,
      MvPolynomial.eval (fun i => (MC.coord (QuotientGroup.mk g.1) i : ℚ)) Q = (evalInt φ g : ℚ) := by
  classical
  have : MC.torSub.Normal := MC.tor_normal
  let Gbar := G ⧸ MC.torSub
  let π := QuotientGroup.mk' MC.torSub
  let Hbar : Subgroup Gbar := H.map π
  -- `φ` vanishes on `H ⊓ MC.torSub`
  have hφ_tor : ∀ g : H, g.1 ∈ MC.torSub → evalInt φ g = 0 := by
    intro g hg
    have hfin : IsOfFinOrder g.1 := by
      have : g.1 ∈ (MC.torSub : Set G) := hg
      rwa [MC.tor_carrier] at this
    rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨m, hmpos, hgm⟩
    have hpowH : g ^ m = 1 := Subtype.ext (by simp [hgm])
    have hφpow : φ (g ^ m) = 1 := by rw [hpowH, map_one]
    rw [map_pow] at hφpow
    have h0 : (m : ℤ) * evalInt φ g = 0 := by
      have hto := congrArg Multiplicative.toAdd hφpow
      rw [toAdd_pow, toAdd_one] at hto
      simpa [evalInt, zsmul_eq_mul] using hto
    have hmne : (m : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp h0).resolve_left hmne
  -- Factor `φ` through `φbar : IntHom Hbar`
  have hφbar_eq : ∀ g₁ g₂ : H, π g₁.1 = π g₂.1 → φ g₁ = φ g₂ := by
    intro g₁ g₂ heq
    have hmem : (g₁⁻¹ * g₂).1 ∈ MC.torSub := by
      rw [← mk'_eq_one_iff MC.torSub]
      change π (g₁.1⁻¹ * g₂.1) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    have h0 := hφ_tor (g₁⁻¹ * g₂) hmem
    have h1 : φ (g₁⁻¹ * g₂) = 1 := Multiplicative.toAdd.injective (by simpa [evalInt] using h0)
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  let liftH (x : Hbar) : H := ⟨x.2.choose, x.2.choose_spec.1⟩
  have hliftH : ∀ x : Hbar, π (liftH x).1 = x.1 := fun x => x.2.choose_spec.2
  let φbar : IntHom Hbar :=
    { toFun := fun x => φ (liftH x)
      map_one' := by
        have h1 : π (liftH 1).1 = π (1 : H).1 := by rw [hliftH]; simp
        rw [hφbar_eq (liftH 1) 1 h1, map_one]
      map_mul' := fun x y => by
        have hmul : π (liftH (x * y)).1 = π (liftH x * liftH y).1 := by
          rw [hliftH]; change x.1 * y.1 = π ((liftH x).1 * (liftH y).1)
          rw [map_mul, hliftH, hliftH]
        rw [hφbar_eq (liftH (x * y)) (liftH x * liftH y) hmul, map_mul] }
  have hφbar_apply : ∀ g : H, evalInt φbar ⟨π g.1, ⟨g.1, g.2, rfl⟩⟩ = evalInt φ g := by
    intro g
    dsimp only [evalInt, φbar, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    exact hφbar_eq _ g (hliftH ⟨π g.1, ⟨g.1, g.2, rfl⟩⟩)
  -- Backwards induction from `r = c + 1` down to `r = 1` on `H_r = Hbar ⊓ MC.hatG r`
  have hind : ∀ k : ℕ, k ≤ c →
      ∃ Q : MvPolynomial (Fin MC.D) ℚ,
        ∀ x : Hbar, x.1 ∈ MC.hatG (c + 1 - k) →
          MvPolynomial.eval (fun i => (MC.coord x.1 i : ℚ)) Q = (evalInt φbar x : ℚ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, fun x hx => ?_⟩
      have hx1 : x.1 = 1 := Subgroup.mem_bot.mp (MC.hatG_gt (c + 1) (Nat.lt_succ_self c) ▸ hx)
      have hxH1 : x = 1 := Subtype.ext hx1
      rw [hxH1]; simp [evalInt]
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨Qnext, hQnext⟩
      let r : ℕ := c - k
      have hr1 : 1 ≤ r := by omega
      have hrc : r ≤ c := by omega
      have hr_succ : c + 1 - k = r + 1 := by omega
      have hr_cur : c + 1 - (k + 1) = r := by omega
      rw [hr_succ] at hQnext
      rw [hr_cur]
      -- Layer homomorphism `ψ : (Hbar ⊓ MC.hatG r) →+ (Fin MC.D → ℤ)`
      let Hr : Subgroup Gbar := Hbar ⊓ MC.hatG r
      let ψ : Additive Hr →+ (Fin MC.D → ℤ) :=
        { toFun := fun x i => if MC.weight i = r then MC.coord (Additive.toMul x).1 i else 0
          map_zero' := by
            funext i
            have h1 : (Additive.toMul (0 : Additive Hr)).1 = 1 := rfl
            rw [h1]
            split_ifs with hi
            · have hmem1 : (1 : Gbar) ∈ MC.hatG (r + 1) := Subgroup.one_mem _
              have h0 := (mem_hatG_iff_coord_zero MC (by omega) (by omega) 1).mp hmem1 i (by omega)
              exact h0
            · rfl
          map_add' := fun x y => by
            funext i
            by_cases hi : MC.weight i = r
            · simp only [Pi.add_apply, hi, ↓reduceIte]
              exact coord_mul_eq_add_on_hatG MC hr1 hrc (Additive.toMul x).2.2 (Additive.toMul y).2.2 i hi
            · simp [hi] }
      -- `L = ψ.range` is a finitely generated free `ℤ`-submodule of `Fin MC.D → ℤ`
      let L : Submodule ℤ (Fin MC.D → ℤ) := ψ.range.toIntSubmodule
      have : Module.Finite ℤ L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
      have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
      let B := Module.Free.chooseBasis ℤ L
      have : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
      let m := Fintype.card (Module.Free.ChooseBasisIndex ℤ L)
      let eIdx : Fin m ≃ Module.Free.ChooseBasisIndex ℤ L := (Fintype.equivFin _).symm
      let Bfin : Module.Basis (Fin m) ℤ L := B.reindex eIdx.symm
      -- Pick lifts `f : Fin m → Hr` with `ψ (ofMul (f j)) = (Bfin j).1`
      have hf_ex : ∀ j : Fin m, ∃ x : Hr, ψ (Additive.ofMul x) = (Bfin j).1 := by
        intro j
        rcases (Bfin j).2 with ⟨y, hy⟩
        exact ⟨Additive.toMul y, hy⟩
      choose f hf using hf_ex
      -- `ℚ`-linear map `T : (Fin m → ℚ) →ₗ[ℚ] (Fin MC.D → ℚ)` with `T (Pi.single j 1) = Bfin j`
      let T : (Fin m → ℚ) →ₗ[ℚ] (Fin MC.D → ℚ) :=
        { toFun := fun v i => ∑ j : Fin m, v j * ((Bfin j).1 i : ℚ)
          map_add' := fun v w => by funext i; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a v => by funext i; simp [Finset.mul_sum, mul_assoc] }
      have hT_inj : LinearMap.ker T = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker] at hv
        -- Clear denominators of `v : Fin m → ℚ`
        let den : ℕ := ∏ j : Fin m, (v j).den
        have hden_pos : 0 < den := Finset.prod_pos fun j _ => (v j).pos
        let z : Fin m → ℤ := fun j => (v j).num * ((den / (v j).den : ℕ) : ℤ)
        have hz_eq : ∀ j : Fin m, (z j : ℚ) = (den : ℚ) * v j := by
          intro j
          have hdvd : (v j).den ∣ den := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          have hmul : ((den / (v j).den : ℕ) : ℚ) * ((v j).den : ℚ) = (den : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have hden_ne : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v j).den_nz
          simp only [z, Int.cast_mul, Int.cast_natCast]
          calc ((v j).num : ℚ) * ((den / (v j).den : ℕ) : ℚ)
              = ((v j).num : ℚ) / ((v j).den : ℚ) * (((den / (v j).den : ℕ) : ℚ) * ((v j).den : ℚ)) := by
                  field_simp [hden_ne]
            _ = v j * (den : ℚ) := by rw [Rat.num_div_den, hmul]
            _ = (den : ℚ) * v j := mul_comm _ _
        have hsum_zero : (∑ j : Fin m, z j • Bfin j) = 0 := by
          apply Subtype.ext
          funext i
          have hcast : ((∑ j : Fin m, z j * (Bfin j).1 i : ℤ) : ℚ) = 0 := by
            push_cast
            have h1 : ∑ j : Fin m, (z j : ℚ) * ((Bfin j).1 i : ℚ) = (den : ℚ) * (T v i) := by
              simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [hz_eq j]; ring
            rw [h1, hv]; simp
          have hval : (∑ j : Fin m, z j • Bfin j).1 i = ∑ j : Fin m, z j * (Bfin j).1 i := by
            rw [Submodule.coe_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun j _ => by simp
          rw [hval]
          exact_mod_cast hcast
        have hz0 : ∀ j : Fin m, z j = 0 :=
          (Fintype.linearIndependent_iff.mp Bfin.linearIndependent) z hsum_zero
        funext j
        have h1 := hz_eq j
        rw [hz0 j, Int.cast_zero] at h1
        have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp h1.symm).resolve_left hden_ne
      rcases LinearMap.exists_leftInverse_of_injective T hT_inj with ⟨U, hUT⟩
      -- Linear polynomials `Lpoly j : MvPolynomial (Fin MC.D) ℚ` computing `Bfin.repr (ψ x) j`
      let Lpoly (j : Fin m) : MvPolynomial (Fin MC.D) ℚ :=
        ∑ i : Fin MC.D, if MC.weight i = r then
          MvPolynomial.C (U (Pi.single i 1) j) * MvPolynomial.X i else 0
      have hLpoly_eval : ∀ (x : Hr) (j : Fin m),
          MvPolynomial.eval (fun i => (MC.coord x.1 i : ℚ)) (Lpoly j) =
            (Bfin.repr ⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ j : ℚ) := by
        intro x j
        let a : Fin m → ℤ := fun k => Bfin.repr ⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ k
        have hTa : T (fun k => (a k : ℚ)) = fun i => (ψ (Additive.ofMul x) i : ℚ) := by
          funext i
          have hrep : (⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ : L) = ∑ k : Fin m, a k • Bfin k :=
            (Bfin.sum_repr _).symm
          have hcoord : ψ (Additive.ofMul x) i = ∑ k : Fin m, a k * (Bfin k).1 i := by
            have := congrArg (fun y : L => y.1 i) hrep
            rw [Submodule.coe_sum, Finset.sum_apply] at this
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at this
            exact this
          rw [hcoord]
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul]
        have hUa : U (fun i => (ψ (Additive.ofMul x) i : ℚ)) j = (a j : ℚ) := by
          rw [← hTa]
          have := LinearMap.congr_fun hUT (fun k => (a k : ℚ))
          exact congrFun this j
        rw [← hUa]
        have hvec : (fun i => (ψ (Additive.ofMul x) i : ℚ)) =
            ∑ i : Fin MC.D, (ψ (Additive.ofMul x) i : ℚ) • (Pi.single i (1 : ℚ) : Fin MC.D → ℚ) := by
          funext i
          rw [Finset.sum_apply]
          simp [Pi.single_apply]
        conv_rhs => rw [hvec, map_sum]
        rw [Finset.sum_apply]
        simp only [Lpoly, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : MC.weight i = r
        · simp only [ψ, hi, ↓reduceIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            map_smul, Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.eval_C,
            MvPolynomial.eval_X, mul_comm]
          rfl
        · simp only [ψ, hi, ↓reduceIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_zero,
            zero_smul, map_zero, Pi.zero_apply]
      -- Coordinates of `prod_f(x)⁻¹ * x` are polynomial in `MC.coord x.1`
      have hprod_poly : ∃ Pprod : Fin MC.D → MvPolynomial (Fin MC.D) ℚ,
          ∀ (x : Hr) (i : Fin MC.D),
            MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ)) (Pprod i) =
              (MC.coord (orderedBitProd (fun k : Fin m =>
                (f k).1 ^ (Bfin.repr ⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ k)) (fun _ => true)) i : ℚ) := by
        have haux : ∀ (n : ℕ) (hn : n ≤ m),
            ∃ P : Fin MC.D → MvPolynomial (Fin MC.D) ℚ,
              ∀ (x : Hr) (i : Fin MC.D),
                MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ)) (P i) =
                  (MC.coord (orderedBitProd (fun k : Fin n =>
                    (f ⟨k.1, by omega⟩).1 ^
                      (Bfin.repr ⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ ⟨k.1, by omega⟩))
                    (fun _ => true)) i : ℚ) := by
          intro n
          induction n with
          | zero =>
            intro _
            exact ⟨fun i => MvPolynomial.C (MC.coord 1 i : ℚ), fun _ _ => by simp [orderedBitProd]⟩
          | succ n ihn =>
            intro hn
            rcases ihn (by omega) with ⟨Pprev, hPprev⟩
            let k₀ : Fin m := ⟨n, hn⟩
            let Plast : Fin MC.D → MvPolynomial (Fin MC.D) ℚ := fun i =>
              MvPolynomial.aeval
                (Sum.elim (fun s => MvPolynomial.C (MC.coord (f k₀).1 s : ℚ)) (fun _ : Unit => Lpoly k₀))
                (MC.powPoly i)
            have hPlast : ∀ (x : Hr) (i : Fin MC.D),
                MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ)) (Plast i) =
                  (MC.coord ((f k₀).1 ^ (Bfin.repr ⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ k₀)) i : ℚ) := by
              intro x i
              simp only [Plast, eval_aeval_poly]
              have harg : (fun u : Fin MC.D ⊕ Unit => MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ))
                  (Sum.elim (fun s => MvPolynomial.C (MC.coord (f k₀).1 s : ℚ))
                    (fun _ : Unit => Lpoly k₀) u)) =
                  Sum.elim (fun s => (MC.coord (f k₀).1 s : ℚ))
                    (fun _ : Unit => (Bfin.repr ⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ k₀ : ℚ)) := by
                funext u
                cases u with
                | inl s => simp
                | inr _ => exact hLpoly_eval x k₀
              rw [harg, MC.pow_eq]
            refine ⟨fun i => MvPolynomial.aeval (Sum.elim Pprev Plast) (MC.mulPoly i), fun x i => ?_⟩
            simp only [orderedBitProd, ↓reduceIte, eval_aeval_poly]
            have harg : (fun u : Fin MC.D ⊕ Fin MC.D => MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ))
                (Sum.elim Pprev Plast u)) =
                Sum.elim (fun s => (MC.coord (orderedBitProd (fun k : Fin n =>
                    (f ⟨k.1, by omega⟩).1 ^
                      (Bfin.repr ⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ ⟨k.1, by omega⟩))
                    (fun _ => true)) s : ℚ))
                  (fun s => (MC.coord ((f k₀).1 ^
                    (Bfin.repr ⟨ψ (Additive.ofMul x), ⟨Additive.ofMul x, rfl⟩⟩ k₀)) s : ℚ)) := by
              funext u
              cases u with
              | inl s => exact hPprev x s
              | inr s => exact hPlast x s
            rw [harg, MC.mul_eq]
            rfl
        rcases haux m (le_refl m) with ⟨P, hP⟩
        exact ⟨P, fun x i => by simpa using hP x i⟩
      rcases hprod_poly with ⟨Pprod, hPprod⟩
      let Pinv : Fin MC.D → MvPolynomial (Fin MC.D) ℚ := fun i =>
        MvPolynomial.aeval Pprod (MC.invPoly i)
      let Prem : Fin MC.D → MvPolynomial (Fin MC.D) ℚ := fun i =>
        MvPolynomial.aeval (Sum.elim Pinv MvPolynomial.X) (MC.mulPoly i)
      let Qcur : MvPolynomial (Fin MC.D) ℚ :=
        (∑ k : Fin m, Lpoly k * MvPolynomial.C (evalInt φbar ⟨(f k).1, (f k).2.1⟩ : ℚ)) +
          MvPolynomial.aeval Prem Qnext
      refine ⟨Qcur, fun x hx => ?_⟩
      let xHr : Hr := ⟨x.1, x.2, hx⟩
      let a : Fin m → ℤ := fun k => Bfin.repr ⟨ψ (Additive.ofMul xHr), ⟨Additive.ofMul xHr, rfl⟩⟩ k
      let prodHr : Hr := orderedBitProd (fun k : Fin m => (f k) ^ (a k)) (fun _ => true)
      have hprod_val : prodHr.1 = orderedBitProd (fun k : Fin m => (f k).1 ^ (a k)) (fun _ => true) := by
        change Hr.subtype prodHr = _
        rw [map_orderedBitProd_true Hr.subtype]
        refine orderedBitProd_true_congr fun k => by simp
      let remHr : Hr := prodHr⁻¹ * xHr
      have hrem_mem : remHr.1 ∈ MC.hatG (r + 1) := by
        rw [mem_hatG_iff_coord_zero MC (by omega) (by omega)]
        intro i hi
        by_cases hlt : MC.weight i < r
        · exact (mem_hatG_iff_coord_zero MC hr1 (by omega) remHr.1).mp remHr.2.2 i hlt
        · have heq : MC.weight i = r := by omega
          have hψ_prod : ψ (Additive.ofMul prodHr) = ψ (Additive.ofMul xHr) := by
            have hsum_ψ : ψ (Additive.ofMul prodHr) = ∑ k : Fin m, a k • ψ (Additive.ofMul (f k)) := by
              have haux : ∀ (n : ℕ) (g : Fin n → Hr),
                  ψ (Additive.ofMul (orderedBitProd g (fun _ => true))) =
                    ∑ k : Fin n, ψ (Additive.ofMul (g k)) := by
                intro n
                induction n with
                | zero => intro _; simp [orderedBitProd]
                | succ n ihn =>
                  intro g
                  simp only [orderedBitProd, ↓reduceIte, Fin.sum_univ_castSucc]
                  have hadd : Additive.ofMul (orderedBitProd (fun k : Fin n => g k.castSucc) (fun _ => true) *
                      g ⟨n, Nat.lt_succ_self n⟩) =
                      Additive.ofMul (orderedBitProd (fun k : Fin n => g k.castSucc) (fun _ => true)) +
                      Additive.ofMul (g ⟨n, Nat.lt_succ_self n⟩) := rfl
                  rw [hadd, map_add, ihn]
                  rfl
              rw [haux m (fun k => (f k) ^ (a k))]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hz : Additive.ofMul ((f k) ^ (a k)) = a k • Additive.ofMul (f k) := rfl
              rw [hz, map_zsmul]
            rw [hsum_ψ]
            have hrep : (⟨ψ (Additive.ofMul xHr), ⟨Additive.ofMul xHr, rfl⟩⟩ : L) = ∑ k : Fin m, a k • Bfin k :=
              (Bfin.sum_repr _).symm
            have := congrArg Subtype.val hrep
            rw [Submodule.coe_sum] at this
            simpa [hf] using this.symm
          have hψ_rem : ψ (Additive.ofMul remHr) = 0 := by
            have hadd : Additive.ofMul remHr = -Additive.ofMul prodHr + Additive.ofMul xHr := rfl
            rw [hadd, map_add, map_neg, hψ_prod, neg_add_cancel]
          have := congrFun hψ_rem i
          simpa [ψ, heq] using this
      let remHbar : Hbar := ⟨remHr.1, remHr.2.1⟩
      have hPrem_eval : ∀ i : Fin MC.D,
          MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ)) (Prem i) = (MC.coord remHbar.1 i : ℚ) := by
        intro i
        simp only [Prem, eval_aeval_poly]
        have harg : (fun u : Fin MC.D ⊕ Fin MC.D => MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ))
            (Sum.elim Pinv MvPolynomial.X u)) =
            Sum.elim (fun s => (MC.coord prodHr.1⁻¹ s : ℚ)) (fun s => (MC.coord x.1 s : ℚ)) := by
          funext u
          cases u with
          | inl s =>
            simp only [Sum.elim_inl, Pinv, eval_aeval_poly]
            have harg2 : (fun t => MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ)) (Pprod t)) =
                fun t => (MC.coord prodHr.1 t : ℚ) := by
              funext t
              rw [hPprod xHr t, hprod_val]
            rw [harg2, MC.inv_eq]
          | inr s => simp
        rw [harg, MC.mul_eq]
        rfl
      have hφ_decomp : (evalInt φbar x : ℚ) =
          (∑ k : Fin m, (a k : ℚ) * (evalInt φbar ⟨(f k).1, (f k).2.1⟩ : ℚ)) + (evalInt φbar remHbar : ℚ) := by
        have hprodHbar : x = orderedBitProd (fun k : Fin m => (⟨(f k).1, (f k).2.1⟩ : Hbar) ^ (a k)) (fun _ => true) *
            remHbar := by
          apply Subtype.ext
          change x.1 = (Hbar.subtype (orderedBitProd _ _)) * (prodHr.1⁻¹ * x.1)
          rw [map_orderedBitProd_true Hbar.subtype]
          have hsub_eq : orderedBitProd (fun k : Fin m => Hbar.subtype ((⟨(f k).1, (f k).2.1⟩ : Hbar) ^ (a k)))
              (fun _ => true) = prodHr.1 := by
            rw [hprod_val]
            refine orderedBitProd_true_congr fun k => by simp
          rw [hsub_eq]; group
        have hφ_prod : ∀ (n : ℕ) (g : Fin n → Hbar),
            evalInt φbar (orderedBitProd g (fun _ => true)) = ∑ k : Fin n, evalInt φbar (g k) := by
          intro n
          induction n with
          | zero => intro _; simp [orderedBitProd, evalInt]
          | succ n ihn =>
            intro g
            simp only [orderedBitProd, ↓reduceIte, Fin.sum_univ_castSucc]
            change Multiplicative.toAdd (φbar (_ * _)) = _
            rw [map_mul, toAdd_mul]
            change evalInt φbar (orderedBitProd (fun i : Fin n => g i.castSucc) (fun _ => true)) +
              evalInt φbar (g ⟨n, Nat.lt_succ_self n⟩) = _
            rw [ihn]
            rfl
        have hmul_int : evalInt φbar x =
            (∑ k : Fin m, a k * evalInt φbar ⟨(f k).1, (f k).2.1⟩) + evalInt φbar remHbar := by
          conv_lhs => rw [hprodHbar]
          change Multiplicative.toAdd (φbar (_ * remHbar)) = _
          rw [map_mul, toAdd_mul]
          change evalInt φbar (orderedBitProd (fun k : Fin m => (⟨(f k).1, (f k).2.1⟩ : Hbar) ^ (a k)) (fun _ => true)) +
            evalInt φbar remHbar = _
          rw [hφ_prod]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          change Multiplicative.toAdd (φbar ((⟨(f k).1, (f k).2.1⟩ : Hbar) ^ (a k))) = _
          rw [map_zpow, toAdd_zpow]
          simp [evalInt]
        rw [hmul_int]
        push_cast
        rfl
      simp only [Qcur, map_add, map_sum, map_mul, MvPolynomial.eval_C, eval_aeval_poly]
      rw [hφ_decomp]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by rw [hLpoly_eval xHr k]
      · have harg : (fun i => MvPolynomial.eval (fun j => (MC.coord x.1 j : ℚ)) (Prem i)) =
            fun i => (MC.coord remHbar.1 i : ℚ) := funext hPrem_eval
        rw [harg, hQnext remHbar hrem_mem]
  rcases hind c (le_refl c) with ⟨Q, hQ⟩
  refine ⟨Q, fun g => ?_⟩
  have h1 : c + 1 - c = 1 := by omega
  rw [h1] at hQ
  have hmem1 : (⟨π g.1, ⟨g.1, g.2, rfl⟩⟩ : Hbar).1 ∈ MC.hatG 1 := by
    rw [MC.hatG_one]; exact Subgroup.mem_top _
  have := hQ ⟨π g.1, ⟨g.1, g.2, rfl⟩⟩ hmem1
  rw [hφbar_apply g] at this
  exact this

/-- Lemma 13(b) (second sentence): For any `U, V` in any `c`-step nilpotent group `G` and any
`φ : H_{U,V} → ℤ`, the map `φ ∘ y_r : ℤ^r → ℤ` is an integer-valued rational polynomial. -/
theorem lem_malcev_b_engel {c : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (U V : G) (φ : IntHom (subgroupH_UV c U V)) :
    ∃ Q : MvPolynomial (Fin (engelLength c U V)) ℚ,
      ∀ h : Fin (engelLength c U V) → ℤ,
        MvPolynomial.eval (fun i => (h i : ℚ)) Q =
          (evalInt φ ⟨terminalEngelShift c U V h, Subgroup.subset_closure (Or.inr ⟨h, rfl⟩)⟩ : ℚ) := by
  classical
  let K : Subgroup G := Subgroup.closure ({U, V} : Set G)
  have hUK : U ∈ K := Subgroup.subset_closure (by simp)
  have hVK : V ∈ K := Subgroup.subset_closure (by simp)
  let UK : K := ⟨U, hUK⟩
  let VK : K := ⟨V, hVK⟩
  let S_K : Finset K := {UK, UK⁻¹, VK, VK⁻¹}
  have hSK : IsSymmetricGenSet S_K := by
    constructor
    · intro s hs
      simp only [S_K, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl <;> simp
    · rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      refine Subgroup.closure_induction
        (p := fun w hw => (⟨w, hw⟩ : K) ∈ Subgroup.closure (S_K : Set K)) ?_ ?_ ?_ ?_ hx
      · rintro w (rfl | rfl)
        · exact Subgroup.subset_closure (by simp [S_K, UK])
        · exact Subgroup.subset_closure (by simp [S_K, VK])
      · exact Subgroup.one_mem _
      · intro a b _ _ iha ihb; exact Subgroup.mul_mem _ iha ihb
      · intro a _ iha; exact Subgroup.inv_mem _ iha
  have hK_step : IsNilpotentOfStep c K := isNilpotentOfStep_subgroup hG K
  rcases (lem_malcev_a hK_step S_K hSK).2 with ⟨MC⟩
  have hengelX_mem : ∀ (j : ℕ) (h : Fin (j + 1) → ℤ), engelX U V j h ∈ K := by
    intro j
    induction j with
    | zero => intro h; exact K.zpow_mem hVK _
    | succ j ih =>
      intro h
      exact K.mul_mem (K.mul_mem (K.mul_mem (K.zpow_mem hUK _) (ih _))
        (K.inv_mem (K.zpow_mem hUK _))) (K.inv_mem (ih _))
  have hterm_mem : ∀ h : Fin (engelLength c U V) → ℤ, terminalEngelShift c U V h ∈ K := by
    intro h
    unfold terminalEngelShift
    split_ifs with h1 h2
    · exact K.zpow_mem (K.mul_mem hUK (K.inv_mem hVK)) _
    · exact hengelX_mem _ _
    · exact K.one_mem
  have hH_le_K : subgroupH_UV c U V ≤ K := by
    unfold subgroupH_UV
    rw [Subgroup.closure_le]
    rintro x (rfl | ⟨h, rfl⟩)
    · exact hUK
    · exact hterm_mem h
  let H_K : Subgroup K := (subgroupH_UV c U V).comap K.subtype
  let φ_K : IntHom H_K :=
    { toFun := fun x => φ ⟨x.1.1, x.2⟩
      map_one' := map_one φ
      map_mul' := fun x y => map_mul φ ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ }
  rcases lem_malcev_b_hom hK_step S_K hSK MC H_K φ_K with ⟨Qφ, hQφ⟩
  -- Closure properties of polynomial-coordinate maps `(Fin m → ℤ) → K`
  let IsPolyMap {m : ℕ} (f : (Fin m → ℤ) → K) : Prop :=
    ∀ i : Fin MC.D, ∃ P : MvPolynomial (Fin m) ℚ, ∀ h : Fin m → ℤ,
      MvPolynomial.eval (fun j => (h j : ℚ)) P = (MC.coord (QuotientGroup.mk (f h)) i : ℚ)
  have hpoly_const : ∀ {m : ℕ} (g : K), IsPolyMap (fun _ : Fin m → ℤ => g) := fun g i =>
    ⟨MvPolynomial.C (MC.coord (QuotientGroup.mk g) i : ℚ), fun _ => by simp⟩
  have hpoly_mul : ∀ {m : ℕ} {f₁ f₂ : (Fin m → ℤ) → K},
      IsPolyMap f₁ → IsPolyMap f₂ → IsPolyMap (fun h => f₁ h * f₂ h) := by
    intro m f₁ f₂ hf₁ hf₂ i
    choose P₁ hP₁ using hf₁
    choose P₂ hP₂ using hf₂
    refine ⟨MvPolynomial.aeval (Sum.elim P₁ P₂) (MC.mulPoly i), fun h => ?_⟩
    rw [eval_aeval_poly]
    have harg : (fun u : Fin MC.D ⊕ Fin MC.D => MvPolynomial.eval (fun j => (h j : ℚ)) (Sum.elim P₁ P₂ u)) =
        Sum.elim (fun r => (MC.coord (QuotientGroup.mk (f₁ h)) r : ℚ))
                 (fun r => (MC.coord (QuotientGroup.mk (f₂ h)) r : ℚ)) := by
      funext u; cases u with | inl r => exact hP₁ r h | inr r => exact hP₂ r h
    rw [harg, MC.mul_eq]
    rfl
  have hpoly_inv : ∀ {m : ℕ} {f : (Fin m → ℤ) → K},
      IsPolyMap f → IsPolyMap (fun h => (f h)⁻¹) := by
    intro m f hf i
    choose P hP using hf
    refine ⟨MvPolynomial.aeval P (MC.invPoly i), fun h => ?_⟩
    rw [eval_aeval_poly]
    have harg : (fun r => MvPolynomial.eval (fun j => (h j : ℚ)) (P r)) =
        fun r => (MC.coord (QuotientGroup.mk (f h)) r : ℚ) := funext fun r => hP r h
    rw [harg, MC.inv_eq]
    rfl
  have hpoly_zpow_coord : ∀ {m : ℕ} (g : K) (k : Fin m) (sgn : ℤ),
      IsPolyMap (fun h : Fin m → ℤ => g ^ (sgn * h k)) := by
    intro m g k sgn i
    refine ⟨MvPolynomial.aeval
      (Sum.elim (fun r => MvPolynomial.C (MC.coord (QuotientGroup.mk g) r : ℚ))
                (fun _ : Unit => MvPolynomial.C (sgn : ℚ) * MvPolynomial.X k))
      (MC.powPoly i), fun h => ?_⟩
    rw [eval_aeval_poly]
    have harg : (fun u : Fin MC.D ⊕ Unit => MvPolynomial.eval (fun j => (h j : ℚ))
        (Sum.elim (fun r => MvPolynomial.C (MC.coord (QuotientGroup.mk g) r : ℚ))
                  (fun _ : Unit => MvPolynomial.C (sgn : ℚ) * MvPolynomial.X k) u)) =
        Sum.elim (fun r => (MC.coord (QuotientGroup.mk g) r : ℚ))
                 (fun _ : Unit => ((sgn * h k : ℤ) : ℚ)) := by
      funext u
      cases u with
      | inl r => simp
      | inr _ => simp
    rw [harg, MC.pow_eq]
    rfl
  have hpoly_engelX : ∀ j : ℕ, IsPolyMap (fun h : Fin (j + 1) → ℤ => engelX UK VK j h) := by
    intro j
    induction j with
    | zero =>
      have hcongr : (fun h : Fin 1 → ℤ => engelX UK VK 0 h) = (fun h => VK ^ ((-1 : ℤ) * h 0)) :=
        funext fun h => by simp [engelX]
      rw [hcongr]
      exact hpoly_zpow_coord VK 0 (-1)
    | succ j ih =>
      have hprev : IsPolyMap (fun h : Fin (j + 2) → ℤ => engelX UK VK j (fun k => h k.castSucc)) := by
        intro i
        rcases ih i with ⟨P, hP⟩
        refine ⟨MvPolynomial.aeval (fun k : Fin (j + 1) => MvPolynomial.X k.castSucc) P, fun h => ?_⟩
        rw [eval_aeval_poly]
        simpa using hP (fun k => h k.castSucc)
      have hu : IsPolyMap (fun h : Fin (j + 2) → ℤ => UK ^ ((1 : ℤ) * h ⟨j + 1, Nat.lt_succ_self _⟩)) :=
        hpoly_zpow_coord UK ⟨j + 1, Nat.lt_succ_self _⟩ 1
      have hcomm_eq : (fun h : Fin (j + 2) → ℤ => engelX UK VK (j + 1) h) =
          (fun h => (UK ^ ((1 : ℤ) * h ⟨j + 1, Nat.lt_succ_self _⟩) *
            engelX UK VK j (fun k => h k.castSucc)) *
            ((UK ^ ((1 : ℤ) * h ⟨j + 1, Nat.lt_succ_self _⟩))⁻¹ *
              (engelX UK VK j (fun k => h k.castSucc))⁻¹)) := by
        funext h; simp [engelX, commutatorElement_def, mul_assoc]
      rw [hcomm_eq]
      exact hpoly_mul (hpoly_mul hu hprev) (hpoly_mul (hpoly_inv hu) (hpoly_inv hprev))
  have hengelX_val : ∀ (j : ℕ) (h : Fin (j + 1) → ℤ), (engelX UK VK j h).1 = engelX U V j h := by
    intro j
    induction j with
    | zero => intro h; rfl
    | succ j ih =>
      intro h
      change ⁅UK.1 ^ _, (engelX UK VK j _).1⁆ = _
      rw [ih]; rfl
  have hpoly_term : IsPolyMap (fun h : Fin (engelLength c U V) → ℤ =>
      (⟨terminalEngelShift c U V h, hterm_mem h⟩ : K)) := by
    by_cases hcomm : Commute U V
    · have heq : (fun h : Fin (engelLength c U V) → ℤ =>
          (⟨terminalEngelShift c U V h, hterm_mem h⟩ : K)) =
          (fun h => (UK * VK⁻¹) ^ ((1 : ℤ) * h ⟨0, by unfold engelLength; simp [hcomm]⟩)) := by
        funext h
        apply Subtype.ext
        unfold terminalEngelShift
        simp [hcomm, UK, VK]
      rw [heq]
      exact hpoly_zpow_coord (UK * VK⁻¹) ⟨0, by unfold engelLength; simp [hcomm]⟩ 1
    · by_cases hr : 1 ≤ engelLength c U V
      · intro i
        rcases hpoly_engelX (engelLength c U V - 1) i with ⟨P, hP⟩
        refine ⟨MvPolynomial.aeval (fun k : Fin (engelLength c U V - 1 + 1) =>
            MvPolynomial.X (k.cast (by omega))) P, fun h => ?_⟩
        rw [eval_aeval_poly]
        have harg : (fun k : Fin (engelLength c U V - 1 + 1) => MvPolynomial.eval (fun j => (h j : ℚ))
            (MvPolynomial.X (k.cast (by omega)))) = fun k => ((h ∘ Fin.cast (by omega)) k : ℚ) := by
          funext k; simp
        rw [harg, hP (h ∘ Fin.cast (by omega))]
        have hval_eq : engelX UK VK (engelLength c U V - 1) (h ∘ Fin.cast (by omega)) =
            (⟨terminalEngelShift c U V h, hterm_mem h⟩ : K) := by
          apply Subtype.ext
          rw [hengelX_val]
          unfold terminalEngelShift
          simp [hcomm, hr]
        dsimp only
        rw [hval_eq]
      · have heq : (fun h : Fin (engelLength c U V) → ℤ =>
            (⟨terminalEngelShift c U V h, hterm_mem h⟩ : K)) = fun _ => 1 := by
          funext h; apply Subtype.ext; unfold terminalEngelShift; simp [hcomm, hr]
        rw [heq]
        exact hpoly_const 1
  choose Pterm hPterm using hpoly_term
  refine ⟨MvPolynomial.aeval Pterm Qφ, fun h => ?_⟩
  rw [eval_aeval_poly]
  have harg : (fun i => MvPolynomial.eval (fun j => (h j : ℚ)) (Pterm i)) =
      fun i => (MC.coord (QuotientGroup.mk (⟨terminalEngelShift c U V h, hterm_mem h⟩ : K)) i : ℚ) :=
    funext fun i => hPterm i h
  rw [harg]
  let gHK : H_K := ⟨⟨terminalEngelShift c U V h, hterm_mem h⟩, Subgroup.subset_closure (Or.inr ⟨h, rfl⟩)⟩
  exact hQφ gHK

/-- Lemma 13(c): Word-length small-value count (eq. (26)): if `P : ℤ^d → G` has polynomial
Mal'cev coordinates in `G / Tor(G)` and is nonconstant modulo `Tor(G)`, then with `θ₀ = 1/(2c)`
the fraction of `x ∈ (-N, N)^d` with `|P(x)|_G ≤ N^{θ₀}` is `≤ C N^{-1/2}` for all `N ≥ 2`. -/
theorem lem_malcev_c {c d : ℕ} {G : Type*} [Group G] (hG : IsNilpotentOfStep c G)
    (S : Finset G) (_hS : IsSymmetricGenSet S) (MC : MalcevCoords c G S)
    (P : (Fin d → ℤ) → G)
    (hpoly : ∀ i : Fin MC.D, ∃ Q : MvPolynomial (Fin d) ℚ, ∀ x : Fin d → ℤ,
      MvPolynomial.eval (fun j => (x j : ℚ)) Q = (MC.coord (QuotientGroup.mk (P x)) i : ℚ))
    (hnonconst : ∃ x y : Fin d → ℤ,
      QuotientGroup.mk (s := MC.torSub) (P x) ≠ QuotientGroup.mk (s := MC.torSub) (P y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N →
      (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => (wordLength S (P x) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))))).card : ℝ) /
          ((2 * (N : ℝ) - 1) ^ d) ≤
        C * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  classical
  rcases hnonconst with ⟨x₀, y₀, hxy_ne⟩
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have : x₀ = y₀ := Subsingleton.elim _ _
    exact hxy_ne (by rw [this])
  have hi_ex : ∃ i : Fin MC.D,
      MC.coord (QuotientGroup.mk (P x₀)) i ≠ MC.coord (QuotientGroup.mk (P y₀)) i := by
    by_contra hall
    push Not at hall
    exact hxy_ne (MC.coord_bijective.1 (funext hall))
  rcases hi_ex with ⟨i₀, hi₀⟩
  rcases hpoly i₀ with ⟨Q, hQ⟩
  have hQne_eval : MvPolynomial.eval (fun j => (x₀ j : ℚ)) Q ≠
      MvPolynomial.eval (fun j => (y₀ j : ℚ)) Q := by
    rw [hQ x₀, hQ y₀]
    exact_mod_cast hi₀
  have hQ_ne : Q ≠ 0 := by
    intro h0; subst h0; simp at hQne_eval
  have hQ_deg : 1 ≤ Q.totalDegree := by
    by_contra h0
    have hdeg0 : Q.totalDegree = 0 := by omega
    have hconst : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    rw [hconst] at hQne_eval
    simp at hQne_eval
  have hQ_int : ∀ x : Fin d → ℤ, ∃ z : ℤ, MvPolynomial.eval (fun j => (x j : ℚ)) Q = (z : ℚ) :=
    fun x => ⟨MC.coord (QuotientGroup.mk (P x)) i₀, hQ x⟩
  rcases lem_smallval_b Q hQ_ne hQ_deg hQ_int with ⟨C_Q, hCQ_pos, hsmall⟩
  let C : ℝ := C_Q * (MC.C_G * (2 : ℝ) ^ c + 1)
  have hCG_pos : 0 < MC.C_G := MC.C_G_pos
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h2N1_ge : (N : ℝ) ≤ 2 * (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := lt_of_lt_of_le hN_pos h2N1_ge
  let M : ℝ := MC.C_G * (2 : ℝ) ^ c * (N : ℝ) ^ ((1 : ℝ) / 2)
  have hM_nonneg : 0 ≤ M := by positivity
  have hsub : (Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => (wordLength S (P x) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ)))) ⊆
      (Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => |(MvPolynomial.eval (fun j => (x j : ℚ)) Q : ℝ)| ≤ M) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hwb := MC.word_bound (P x) i₀
    have hev : (MvPolynomial.eval (fun j => (x j : ℚ)) Q : ℝ) =
        (MC.coord (QuotientGroup.mk (P x)) i₀ : ℝ) := by
      rw [hQ x]; norm_cast
    rw [hev]
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hG.1
    have htheta_nonneg : 0 ≤ (1 : ℝ) / (2 * (c : ℝ)) := by positivity
    have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))) :=
      Real.one_le_rpow hN_ge1 htheta_nonneg
    have h1_le : (1 : ℝ) + (wordLength S (P x) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))) := by
      linarith [hx.2, hNpow_ge1]
    have h2Npow_ge1 : (1 : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))) := by linarith
    have hw_le_c : MC.weight i₀ ≤ c := (MC.weight_bounds i₀).2
    have hpow1 : (1 + (wordLength S (P x) : ℝ)) ^ (MC.weight i₀) ≤
        (2 * (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ)))) ^ (MC.weight i₀) :=
      pow_le_pow_left₀ (by positivity) h1_le _
    have hpow2 : (2 * (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ)))) ^ (MC.weight i₀) ≤
        (2 * (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ)))) ^ c :=
      pow_le_pow_right₀ h2Npow_ge1 hw_le_c
    have hpow3 : (2 * (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ)))) ^ c =
        (2 : ℝ) ^ c * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ)))) c,
        ← Real.rpow_mul (le_of_lt hN_pos)]
      congr 2
      have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
      field_simp [hc_ne]
    calc |(MC.coord (QuotientGroup.mk (P x)) i₀ : ℝ)|
        ≤ MC.C_G * (1 + (wordLength S (P x) : ℝ)) ^ (MC.weight i₀) := hwb
      _ ≤ MC.C_G * ((2 : ℝ) ^ c * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [← hpow3]
            exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (le_of_lt hCG_pos)
      _ = M := by ring
  have hcard : (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => (wordLength S (P x) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))))).card : ℝ) ≤
      C_Q * (M + 1) * ((2 * (N : ℝ) - 1) ^ (d - 1)) := by
    have hle : (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
        (fun x => (wordLength S (P x) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))))).card : ℝ) ≤
        (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
          (fun x => |(MvPolynomial.eval (fun j => (x j : ℚ)) Q : ℝ)| ≤ M)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (hsmall N (by omega) M hM_nonneg)
  have hpow_split : (2 * (N : ℝ) - 1) ^ d = (2 * (N : ℝ) - 1) ^ (d - 1) * (2 * (N : ℝ) - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hd_pos]
  have hNhalf_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow hN_ge1 (by norm_num)
  have hM1_le : M + 1 ≤ (MC.C_G * (2 : ℝ) ^ c + 1) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp only [M]; nlinarith
  have hdiv_rpow : (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [show (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) ^ (1 : ℝ) by
      rw [Real.rpow_one], ← Real.rpow_sub hN_pos]
    norm_num
  rw [div_le_iff₀ (pow_pos h2N1_pos d)]
  calc (((Fintype.piFinset (fun _ : Fin d => symBox N)).filter
          (fun x => (wordLength S (P x) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (c : ℝ))))).card : ℝ)
      ≤ C_Q * (M + 1) * (2 * (N : ℝ) - 1) ^ (d - 1) := hcard
    _ ≤ C_Q * ((MC.C_G * (2 : ℝ) ^ c + 1) * (N : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (N : ℝ) - 1) ^ (d - 1) := by
          have h1 : 0 ≤ (2 * (N : ℝ) - 1) ^ (d - 1) := by positivity
          have h2 : C_Q * (M + 1) ≤ C_Q * ((MC.C_G * (2 : ℝ) ^ c + 1) * (N : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hM1_le (le_of_lt hCQ_pos)
          exact mul_le_mul_of_nonneg_right h2 h1
    _ = C * ((N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ)) * (N : ℝ) * (2 * (N : ℝ) - 1) ^ (d - 1) := by
          have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
          dsimp only [C]; field_simp [hN_ne]
    _ = C * (N : ℝ) ^ (-(1 : ℝ) / 2) * ((2 * (N : ℝ) - 1) ^ (d - 1) * (N : ℝ)) := by
          rw [hdiv_rpow]; ring
    _ ≤ C * (N : ℝ) ^ (-(1 : ℝ) / 2) * ((2 * (N : ℝ) - 1) ^ (d - 1) * (2 * (N : ℝ) - 1)) := by
          have hpref : 0 ≤ C * (N : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2N1_ge (by positivity)) hpref
    _ = C * (N : ℝ) ^ (-(1 : ℝ) / 2) * (2 * (N : ℝ) - 1) ^ d := by rw [← hpow_split]

end MalcevBC

end NilpotentGowers.Proofs
