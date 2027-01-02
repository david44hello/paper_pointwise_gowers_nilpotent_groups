-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal commutatorElement
namespace NilpotentGowers
/-- Complex conjugation iterated `k` times: identity if `k` is even, complex conjugate if odd. -/
noncomputable def conjPow (k : ℕ) (z : ℂ) : ℂ := if Even k then z else starRingEnd ℂ z
/-- Hamming weight `|ω|` of a Boolean cube vertex `ω ∈ {0,1}^q`. -/
def bitWeight {q : ℕ} (ω : Fin q → Bool) : ℕ := (Finset.univ.filter fun i => ω i = true).card
/-- Dot product `ω · v = ∑_{j} ω_j v_j` for `ω ∈ {0,1}^q` and `v ∈ ℤ^q`. -/
def bitDot {q : ℕ} (ω : Fin q → Bool) (v : Fin q → ℤ) : ℤ := ∑ i : Fin q, if ω i then v i else 0
/-- Truncation `a · 1_{[1,N]}` of a sequence `a : ℤ → ℂ` to `[1, N] ∩ ℤ`. -/
def onInterval (N : ℕ) (a : ℤ → ℂ) (n : ℤ) : ℂ := if 1 ≤ n ∧ n ≤ (N : ℤ) then a n else 0
/-- Symmetric integer box `(-N, N) ∩ ℤ = {-(N-1), ..., N-1}` of size `2N - 1` (for `N ≥ 1`). -/
def symBox (N : ℕ) : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
/-- Uniform average `𝔼_{h ∈ (-N,N)^m} F(h)` over the symmetric integer cube `(-N, N)^m ∩ ℤ^m`. -/
noncomputable def avgSymBox {m : ℕ} (N : ℕ) (F : (Fin m → ℤ) → ℝ) : ℝ := ((2 * (N : ℝ) - 1) ^ m)⁻¹ *
    ∑ h ∈ Fintype.piFinset (fun _ : Fin m => symBox N), F h
/-- The `2^q`-linear Gowers form `⟨(a_ω)⟩_{U^q([1,N])}` for sequences truncated to `[1, N]`. -/
noncomputable def gowersInner (q N : ℕ) (a : (Fin q → Bool) → ℤ → ℂ) : ℂ := ((N : ℂ) ^ (q + 1))⁻¹ *
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∑ v ∈ Fintype.piFinset (fun _ : Fin q => symBox N),
        ∏ ω : Fin q → Bool, conjPow (bitWeight ω) (onInterval N (a ω) (n + bitDot ω v))
/-- The unrooted finite-interval Gowers quantity `‖a · 1_{[1,N]}‖_{U^q([1,N])}^{2^q}` (eq. (3)). -/
noncomputable def gowersPow (q N : ℕ) (a : ℤ → ℂ) : ℂ := gowersInner q N (fun _ => a)
/-- The finite-interval Gowers `U^q([1,N])`-norm `‖a · 1_{[1,N]}‖_{U^q([1,N])}`. -/
noncomputable def gowersNorm (q N : ℕ) (a : ℤ → ℂ) : ℝ :=
  (max 0 (gowersPow q N a).re) ^ ((1 : ℝ) / ((2 ^ q : ℕ) : ℝ))
/-- Standard additive character `e(t) = exp(2π i t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
/-- Cesàro average `(1/N) ∑_{n=1}^N a(n)`. -/
noncomputable def ergAvg (N : ℕ) (a : ℤ → ℂ) : ℂ := ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n
/-- Weighted Cesàro average `(1/N) ∑_{n=1}^N w(n) a(n)`. -/
noncomputable def weightedErgAvg (N : ℕ) (w a : ℤ → ℂ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n * a n
/-- A basic `d`-step nilsequence `ψ(n) = F(g^n x_0)` on a compact quotient `N_0 / Γ` of a `d`-step nilpotent topological group `N_0` by a discrete cocompact subgroup `Γ` (constant for `d = 0`). -/
def IsBasicNilsequence (d : ℕ) (ψ : ℤ → ℂ) : Prop := if d = 0 then
    ∃ c : ℂ, ∀ n : ℤ, ψ n = c
  else
    ∃ (N₀ : Type) (_ : Group N₀) (_ : TopologicalSpace N₀) (_ : IsTopologicalGroup N₀)
      (Γ : Subgroup N₀) (_ : CompactSpace (N₀ ⧸ Γ)) (_ : DiscreteTopology Γ)
      (g : N₀) (x₀ : N₀ ⧸ Γ) (F : C(N₀ ⧸ Γ, ℂ)),
      Subgroup.lowerCentralSeries (⊤ : Subgroup N₀) d = ⊥ ∧ ∀ n : ℤ, ψ n = F ((g ^ n : N₀) • x₀)
/-- A `d`-step nilsequence is a uniform limit on `ℤ` of basic `d`-step nilsequences. -/
def IsNilsequence (d : ℕ) (ψ : ℤ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ψ₀ : ℤ → ℂ, IsBasicNilsequence d ψ₀ ∧ ∀ n : ℤ, ‖ψ n - ψ₀ n‖ < ε
/-- The Host–Kra uniformity condition (eq. (22)) for `a : ℤ → ℂ` at order `q ≥ 1`. -/
def SatisfiesHKCondition (q : ℕ) (a : ℤ → ℂ) : Prop := Tendsto
    (fun H : ℕ =>
      limsup
        (fun N : ℕ =>
          ((H : ℝ) ^ q)⁻¹ * ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
              ‖((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  ∏ η : Fin q → Bool,
                    conjPow (bitWeight η) (a (n + bitDot η (fun i => (h i : ℤ))))‖)
        atTop)
    atTop (𝓝 0)
/-- Published external input [HK] (Host–Kra, J. Anal. Math. 108 (2009), Prop. 2.2 & Cor. 2.14): for `q ≥ 2`, `1`-bounded sequences satisfying eq. (22) are orthogonal to all `(q-1)`-step nilsequences. -/
def HostKraNilsequenceCriterion : Prop := ∀ (q : ℕ), 2 ≤ q → ∀ (a : ℤ → ℂ), (∀ n : ℤ, ‖a n‖ ≤ 1) →
    SatisfiesHKCondition q a → ∀ (ψ : ℤ → ℂ), IsNilsequence (q - 1) ψ →
      Tendsto (fun N : ℕ => weightedErgAvg N ψ a) atTop (𝓝 0)
/-- Published external input [Leibman] (Leibman, ETDS 25 (2005), Theorem A): every finite-step nilsequence has a convergent Cesàro mean. -/
def LeibmanNilsequenceLimit : Prop := ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
    ∃ L : ℂ, Tendsto (fun N : ℕ => ergAvg N ψ) atTop (𝓝 L)
/-- A measure-preserving left action of a group `G` on a probability space `(X, μ)`. -/
structure MPSystem (G : Type*) [Group G] (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  isProb : IsProbabilityMeasure μ
  act : G → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  mp : ∀ g, MeasurePreserving (act g) μ μ
/-- Orbit product `g_x(n) = ∏_{m=1}^k f_m(T_m^n x)` (eq. (2)). -/
def orbitProd {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {k : ℕ} (T : Fin k → G) (f : Fin k → X → ℂ) (x : X) (n : ℤ) : ℂ :=
  ∏ m : Fin k, f m (S.act ((T m) ^ n) x)
/-- Product (diagonal) left `G`-system on `(X₀ × X₁, μ₀ ⊗ μ₁)`. -/
noncomputable def prodMPSystem {G X₀ X₁ : Type*} [Group G]
    [MeasurableSpace X₀] [MeasurableSpace X₁] {μ₀ : Measure X₀} {μ₁ : Measure X₁}
    (S₀ : MPSystem G X₀ μ₀) (S₁ : MPSystem G X₁ μ₁) :
    MPSystem G (X₀ × X₁) (μ₀.prod μ₁) where
  isProb := by
    have := S₀.isProb
    have := S₁.isProb
    infer_instance
  act g p := (S₀.act g p.1, S₁.act g p.2)
  act_one p := Prod.ext (S₀.act_one p.1) (S₁.act_one p.2)
  act_mul g h p := Prod.ext (S₀.act_mul g h p.1) (S₁.act_mul g h p.2)
  mp g := by
    have := S₀.isProb
    have := S₁.isProb
    exact (S₀.mp g).prod (S₁.mp g)
/-- Bernoulli shift `(Ω^G, ν₀^{⊗G})` of a group `G` with base probability space `(Ω, ν₀)` and left-shift action `(T_g x)(u) = x(g⁻¹ u)` (Corollary 6(b)). -/
noncomputable def bernoulliMPSystem (G Ω : Type*) [Group G] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] :
    MPSystem G (G → Ω) (Measure.infinitePi (fun _ : G => ν₀)) where
  isProb := inferInstance
  act g x u := x (g⁻¹ * u)
  act_one x := by funext u; simp
  act_mul g h x := by funext u; simp [mul_assoc]
  mp g := by
    have hfg : (fun (x : G → Ω) (u : G) => x (g⁻¹ * u)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : G => Ω) (Equiv.mulLeft g)) := by
      ext x u
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      rfl
    rw [hfg]
    exact ⟨(MeasurableEquiv.piCongrLeft (fun _ : G => Ω) (Equiv.mulLeft g)).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : G => ν₀) (Equiv.mulLeft g)⟩
/-- A group `G` is `c`-step nilpotent (`c ≥ 1`) when its `(c+1)`-st lower central subgroup `G_{c+1} = lowerCentralSeries ⊤ c` is trivial. -/
def IsNilpotentOfStep (c : ℕ) (G : Type*) [Group G] : Prop :=
  1 ≤ c ∧ Subgroup.lowerCentralSeries (⊤ : Subgroup G) c = ⊥
/-- A finite symmetric generating set `S` for `G`. -/
def IsSymmetricGenSet {G : Type*} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤
/-- Word length `|g|_G` relative to a finite symmetric generating set `S`. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}
/-- Recursive Engel commutator maps `x_{j+1} : ℤ^{j+1} → G_{j+1}`: `x_1(h_1) = V^{-h_1}` and `x_{j+1}(h_1,...,h_{j+1}) = [U^{h_{j+1}}, x_j(h_1,...,h_j)]`. -/
def engelX {G : Type*} [Group G] (U V : G) : (j : ℕ) → (Fin (j + 1) → ℤ) → G
  | 0, h => V ^ (-(h 0))
  | j + 1, h => ⁅U ^ (h ⟨j + 1, Nat.lt_succ_self _⟩), engelX U V j (fun i => h i.castSucc)⁆
/-- Engel length `r(U, V) ∈ {1, ..., c}` of `V` with respect to `U` (Definition 1). -/
noncomputable def engelLength {G : Type*} [Group G] (c : ℕ) (U V : G) : ℕ := open Classical in
  if Commute U V then 1
  else Nat.findGreatest
    (fun r => ∃ hr : 2 ≤ r, ∃ h : Fin r → ℤ,
      engelX U V (r - 1) (h ∘ Fin.cast (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hr))) ≠ 1) c
/-- Terminal commuting shift `y_r : ℤ^r → C_G(U)` (Definition 1). -/
noncomputable def terminalEngelShift {G : Type*} [Group G] (c : ℕ) (U V : G)
    (h : Fin (engelLength c U V) → ℤ) : G := open Classical in
  if hcomm : Commute U V then
    (U * V⁻¹) ^ (h ⟨0, Eq.subst (motive := fun n => 0 < n) (ite_cond_eq_true _ _ (eq_true hcomm)).symm Nat.zero_lt_one⟩)
  else if hr : 1 ≤ engelLength c U V then
    engelX U V (engelLength c U V - 1) (h ∘ Fin.cast (Nat.sub_add_cancel hr))
  else
    1
/-- The subgroup `H_{U,V} = ⟨U, {y_r(h) : h ∈ ℤ^r}⟩ ≤ C_G(U)` (Definition 1). -/
noncomputable def subgroupH_UV {G : Type*} [Group G] (c : ℕ) (U V : G) : Subgroup G :=
  Subgroup.closure ({U} ∪ Set.range (terminalEngelShift c U V))
/-- The commuting `(s+2)`-fold box integral `I_{U, y_r}(f_1; v, h)` (eq. (5)). -/
noncomputable def engelBoxIntegral {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (c : ℕ) (U V : G) (s : ℕ) (f₁ : X → ℂ)
    (v : Fin (s + 1) → ℤ) (h : Fin (engelLength c U V) → ℤ) : ℂ := ∫ w,
    (∏ ω : Fin (s + 1) → Bool,
      ∏ ε : Bool,
        conjPow (bitWeight ω + if ε then 1 else 0)
          (f₁ (S.act (U ^ (bitDot ω v) * (if ε then terminalEngelShift c U V h else 1)) w))) ∂μ
/-- Left-to-right ordered product `∏_{t=0}^{t₀-1} (if τ t then d t else 1)`. -/
def orderedBitProd {G : Type*} [Group G] : {n : ℕ} → (Fin n → G) → (Fin n → Bool) → G
  | 0, _, _ => 1
  | n + 1, d, τ =>
      orderedBitProd (fun i : Fin n => d i.castSucc) (fun i : Fin n => τ i.castSucc) *
        (if τ ⟨n, Nat.lt_succ_self n⟩ then d ⟨n, Nat.lt_succ_self n⟩ else 1)
/-- Vertex shift `g_{ω,τ,ε}(v, h)` in Theorem 3 (eq. (7)). -/
def twoStepVertexShift {G : Type*} [Group G] {s t₀ L p : ℕ}
    (T_l : G)
    (d : Fin t₀ → (Fin p → ℤ) → G)
    (z : Fin L → (Fin p → ℤ) → G)
    (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ)
    (ω : Fin (s + 1) → Bool) (τ : Fin t₀ → Bool) (ε : Fin L → Bool) : G := T_l ^ (bitDot ω v) *
    orderedBitProd (fun t => d t h) τ * orderedBitProd (fun j => z j h) ε
/-- The `2^{s+1+t₀+L}`-vertex box integral `𝒥_s(f_l; v, h)` of Theorem 3 (eq. (8)). -/
noncomputable def twoStepBoxIntegral {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) {s t₀ L p : ℕ}
    (T_l : G)
    (d : Fin t₀ → (Fin p → ℤ) → G)
    (z : Fin L → (Fin p → ℤ) → G)
    (f_l : X → ℂ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ) : ℂ := ∫ w,
    (∏ ω : Fin (s + 1) → Bool,
      ∏ τ : Fin t₀ → Bool,
        ∏ ε : Fin L → Bool,
          conjPow (bitWeight ω + bitWeight τ + bitWeight ε)
            (f_l (S.act (twoStepVertexShift T_l d z v h ω τ ε) w))) ∂μ
/-- A map `q : (Fin p → ℤ) → G` takes values in `Z(G)` as a finite product of powers of commutators `[T_i, T_j]` with integer-valued polynomial exponents of degree `≤ 2`. -/
def IsCentralPolyDegLe2 {G : Type*} [Group G] {k p : ℕ} (T : Fin k → G)
    (q : (Fin p → ℤ) → G) : Prop := ∃ (m : ℕ) (idx₁ idx₂ : Fin m → Fin k)
    (P : Fin m → MvPolynomial (Fin p) ℚ) (val : Fin m → (Fin p → ℤ) → ℤ),
    (∀ r, (P r).totalDegree ≤ 2) ∧
    (∀ r (h : Fin p → ℤ), MvPolynomial.eval (fun i => (h i : ℚ)) (P r) = (val r h : ℚ)) ∧ ∀ h : Fin p → ℤ,
      q h = orderedBitProd (fun r => ⁅T (idx₁ r), T (idx₂ r)⁆ ^ (val r h)) (fun _ => true)
/-- A group homomorphism `φ : H → ℤ` (represented cleanly via `H →* Multiplicative ℤ`). -/
abbrev IntHom (H : Type*) [Group H] := H →* Multiplicative ℤ
/-- Evaluate `φ : IntHom H` as an integer. -/
def evalInt {H : Type*} [Group H] (φ : IntHom H) (h : H) : ℤ := Multiplicative.toAdd (φ h)
/-- Inclusion of sub-σ-algebras modulo `μ`-null sets. -/
def SigmaAlgebraLeAE {X : Type*} {mX : MeasurableSpace X} (μ : @Measure X mX)
    (m₁ m₂ : MeasurableSpace X) : Prop := ∀ s : Set X, m₁.MeasurableSet' s →
    ∃ t : Set X, m₂.MeasurableSet' t ∧ μ (symmDiff s t) = 0
/-- Equality of sub-σ-algebras modulo `μ`-null sets. -/
def SigmaAlgebraEqAE {X : Type*} {mX : MeasurableSpace X} (μ : @Measure X mX)
    (m₁ m₂ : MeasurableSpace X) : Prop := @SigmaAlgebraLeAE X mX μ m₁ m₂ ∧ @SigmaAlgebraLeAE X mX μ m₂ m₁
/-- A sub-σ-algebra is trivial modulo `μ`-null sets (`{∅, X}`). -/
def IsTrivialSigmaAlgebraAE {X : Type*} {mX : MeasurableSpace X} (μ : @Measure X mX)
    (m : MeasurableSpace X) : Prop := ∀ s : Set X, m.MeasurableSet' s → μ s = 0 ∨ μ sᶜ = 0
/-- An `H`-covariant `φ`-filtration `(ℱ_m)_{m ∈ ℤ}` on `(X, μ, G)`. -/
structure CovariantFiltration {G X : Type*} [Group G] [mX : MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H) where
  F : ℤ → MeasurableSpace X
  le_ambient : ∀ m : ℤ, F m ≤ mX
  mono : Monotone F
  covariant : ∀ (g : H) (m : ℤ),
    SigmaAlgebraEqAE μ (MeasurableSpace.comap (S.act g.1) (F m)) (F (m + evalInt φ g))
/-- The asymptotic future σ-algebra `ℱ_∞ = ⋁_{m ∈ ℤ} ℱ_m`. -/
def CovariantFiltration.F_infty {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    {S : MPSystem G X μ} {H : Subgroup G} {φ : IntHom H}
    (fil : CovariantFiltration S H φ) : MeasurableSpace X := ⨆ m : ℤ, fil.F m
/-- The asymptotic past/tail σ-algebra `ℱ_{-∞} = ⋂_{m ∈ ℤ} ℱ_m`. -/
def CovariantFiltration.F_neg_infty {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    {S : MPSystem G X μ} {H : Subgroup G} {φ : IntHom H}
    (fil : CovariantFiltration S H φ) : MeasurableSpace X := ⨅ m : ℤ, fil.F m
/-- Definition 4, Case I: `1`-transversality of `φ : H_{U,V} → ℤ` for a `c`-step pair `(U, V)`. -/
def IsTransverseCaseI {G : Type*} [Group G] (c : ℕ) (U V : G)
    (φ : IntHom (subgroupH_UV c U V)) : Prop := evalInt φ ⟨U, Subgroup.subset_closure (Or.inl rfl)⟩ ≠ 0 ∧
  ∃ h : Fin (engelLength c U V) → ℤ,
    evalInt φ ⟨terminalEngelShift c U V h, Subgroup.subset_closure (Or.inr ⟨h, rfl⟩)⟩ ≠ 0
/-- Definition 4, Case II: `l`-transversality of `φ : H → ℤ` for a `2`-step `k`-tuple. -/
def IsTransverseCaseII {G : Type*} [Group G] {k : ℕ} (T : Fin k → G) (l : Fin k)
    (H : Subgroup G) (φ : IntHom H) : Prop := (∃ hTl : T l ∈ H, evalInt φ ⟨T l, hTl⟩ ≠ 0) ∧
  (∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ∃ hTm : T l * (T m)⁻¹ ∈ H, evalInt φ ⟨T l * (T m)⁻¹, hTm⟩ ≠ 0) ∧
  (∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ∃ hcm : ⁅T l, T m⁆ ∈ H, evalInt φ ⟨⁅T l, T m⁆, hcm⟩ ≠ 0)
/-- Shannon entropy `H(p)` of a finite measurable partition `p : X → ι`. -/
noncomputable def shannonEntropy {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (p : X → ι) : ℝ := ∑ a : ι, Real.negMulLog (μ (p ⁻¹' {a})).toReal
/-- The join partition `⋁_{g ∈ F} T_g^{-1} p` represented as `x ↦ (g ↦ p (T_g x))`. -/
def joinOver {G X ι : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (F : Finset G) (p : X → ι) (x : X) : F → ι := fun g => p (S.act g.1 x)
/-- Følner entropy `h_G(p)` of a finite partition along a Følner sequence `Fseq : ℕ → Finset G`. -/
noncomputable def folnerPartitionEntropy {G X ι : Type*} [Group G] [MeasurableSpace X]
    [Fintype ι] {μ : Measure X} (S : MPSystem G X μ) (Fseq : ℕ → Finset G) (p : X → ι) : ℝ := open Classical in
  limsup (fun N : ℕ => ((Fseq N).card : ℝ)⁻¹ * shannonEntropy μ (joinOver S (Fseq N) p)) atTop
/-- System Følner entropy `h_G(X) = sup_p h_G(p) ∈ [0, ∞]` over all finite measurable partitions. -/
noncomputable def systemFolnerEntropy {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} (S : MPSystem G X μ) (Fseq : ℕ → Finset G) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (p : X → Fin n) (_ : Measurable p),
    ENNReal.ofReal (folnerPartitionEntropy S Fseq p)
/-- The half-space filtration `ℋ_m(p) = ⋁_{φ(g) ≤ m} T_g^{-1}(p)` generated by a partition `p`. -/
def partitionHalfSpace {G X ι : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H) (p : X → ι) (m : ℤ) :
    MeasurableSpace X := ⨆ (g : H) (_ : evalInt φ g ≤ m), MeasurableSpace.comap (fun x => p (S.act g.1 x)) ⊤
/-- The half-space tail `𝒯_φ(p) = ⋂_{m ∈ ℤ} ℋ_m(p)`. -/
def partitionHalfSpaceTail {G X ι : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) (φ : IntHom H) (p : X → ι) : MeasurableSpace X :=
  ⨅ m : ℤ, partitionHalfSpace S H φ p m
/-- Standard Følner boxes `B_N × F` for a finitely generated abelian subgroup `H` given an isomorphism `e : H ≃* (Multiplicative (Fin d → ℤ)) × F` with finite `F`. -/
def fgAbelianBox {H F : Type*} [Group H] [Group F] [Fintype F] {d : ℕ}
    (e : H ≃* Multiplicative (Fin d → ℤ) × F) (N : ℕ) : Finset H :=
  ((Fintype.piFinset (fun _ : Fin d => Finset.range N)) ×ˢ (Finset.univ : Finset F)).map
    ⟨fun p => e.symm (Multiplicative.ofAdd (fun i => (p.1 i : ℤ)), p.2), by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
      have h' := e.symm.injective h
      simp only [Prod.mk.injEq] at h'
      have h1 : (fun i => (p1 i : ℤ)) = (fun i => (q1 i : ℤ)) := Multiplicative.ofAdd.injective h'.1
      exact Prod.ext (funext fun i => Int.ofNat.inj (congrFun h1 i)) h'.2⟩
/-- Abelian-subgroup Pinsker factor `Π_H(X)` for a finitely generated abelian subgroup `H` via a decomposition `e : H ≃* Multiplicative (Fin d → ℤ) × F` (independent of `e` up to equivalence). -/
noncomputable def abelianPinsker {G X : Type*} [Group G] [mX : MeasurableSpace X] {μ : Measure X}
    (S : MPSystem G X μ) (H : Subgroup G) {F : Type*} [Group F] [Fintype F] {d : ℕ}
    (e : H ≃* Multiplicative (Fin d → ℤ) × F) : MeasurableSpace X := open Classical in
  sSup {m : MeasurableSpace X | ∃ A : Set X, mX.MeasurableSet' A ∧ m = MeasurableSpace.generateFrom {A} ∧
    @folnerPartitionEntropy G X Bool _ mX _ μ S
      (fun N => (fgAbelianBox e N).map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun x => decide (x ∈ A)) = 0}
/-- The discrete Heisenberg group `H_3(ℤ) = ⟨U, V, Z : [U,V] = Z, [U,Z] = [V,Z] = 1⟩`, represented in normal form `U^a V^b Z^c`. -/
structure Heisenberg3 where
  a : ℤ
  b : ℤ
  c : ℤ
@[ext]
theorem Heisenberg3.ext {x y : Heisenberg3} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y :=
  Heisenberg3.rec
    (fun xa xb xc => Heisenberg3.rec
      (fun ya yb yc (ha : xa = ya) (hb : xb = yb) (hc : xc = yc) =>
        congr (congr (congrArg Heisenberg3.mk ha) hb) hc) y) x ha hb hc
instance : DecidableEq Heisenberg3 := fun x y =>
  if h : x.a = y.a ∧ x.b = y.b ∧ x.c = y.c then
    isTrue (by cases x; cases y; simp_all)
  else
    isFalse (by intro heq; subst heq; exact h ⟨rfl, rfl, rfl⟩)
def Heisenberg3.mulDef (x y : Heisenberg3) : Heisenberg3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c - x.b * y.a⟩
def Heisenberg3.oneDef : Heisenberg3 := ⟨0, 0, 0⟩
def Heisenberg3.invDef (x : Heisenberg3) : Heisenberg3 := ⟨-x.a, -x.b, -x.c - x.a * x.b⟩
instance : Group Heisenberg3 where
  one := Heisenberg3.oneDef
  mul := Heisenberg3.mulDef
  inv := Heisenberg3.invDef
  mul_assoc x y z := by
    apply Heisenberg3.ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c - x.b * y.a) + z.c - (x.b + y.b) * z.a =
        x.c + (y.c + z.c - y.b * z.a) - x.b * (y.a + z.a); ring
  one_mul x := by
    apply Heisenberg3.ext
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
    · change 0 + x.c - 0 * x.a = x.c; ring
  mul_one x := by
    apply Heisenberg3.ext
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 - x.b * 0 = x.c; ring
  inv_mul_cancel x := by
    apply Heisenberg3.ext
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change (-x.c - x.a * x.b) + x.c - (-x.b) * x.a = 0; ring
namespace Heisenberg3
def U : Heisenberg3 := ⟨1, 0, 0⟩
def V : Heisenberg3 := ⟨0, 1, 0⟩
def Z : Heisenberg3 := ⟨0, 0, 1⟩
/-- Standard symmetric generating set `{U^{±1}, V^{±1}, Z^{±1}}` of `H_3(ℤ)`. -/
def stdGenSet : Finset Heisenberg3 := {U, U⁻¹, V, V⁻¹, Z, Z⁻¹}
/-- The left Følner sequence `F_N = {V^b U^a Z^c : |a|,|b| ≤ N, |c| ≤ N^2}` (Theorem 7(a)). -/
def folnerBox (N : ℕ) : Finset Heisenberg3 := ((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ
    Finset.Icc (-((N : ℤ) ^ 2)) ((N : ℤ) ^ 2)).image
    (fun p => V ^ p.1.2 * U ^ p.1.1 * Z ^ p.2)
/-- Subgroup `⟨U, Z⟩ ≤ H_3(ℤ)`. -/
def subUZ : Subgroup Heisenberg3 := Subgroup.closure {U, Z}
/-- Subgroup `⟨V, Z⟩ ≤ H_3(ℤ)`. -/
def subVZ : Subgroup Heisenberg3 := Subgroup.closure {V, Z}
/-- Rectangular Følner sequence `F_N = {U^a Z^c : 0 ≤ a, c < N}` of `⟨U, Z⟩` (Theorem 8(c)(i)). -/
def folnerBoxUZ (N : ℕ) : Finset Heisenberg3 :=
  (Finset.range N ×ˢ Finset.range N).image (fun p => U ^ (p.1 : ℤ) * Z ^ (p.2 : ℤ))
/-- Rectangular Følner sequence `F_N = {V^b Z^c : 0 ≤ b, c < N}` of `⟨V, Z⟩` (Theorem 8(c)(i)). -/
def folnerBoxVZ (N : ℕ) : Finset Heisenberg3 :=
  (Finset.range N ×ˢ Finset.range N).image (fun p => V ^ (p.1 : ℤ) * Z ^ (p.2 : ℤ))
end Heisenberg3
/-- The compact abelian 6-adic solenoid `Σ_6 = {(t_j)_{j≥0} ∈ 𝕋^ℕ : 6 t_{j+1} = t_j}`. -/
def solenoidSubgroup : AddSubgroup (ℕ → AddCircle (1 : ℝ)) where
  carrier := {t | ∀ j : ℕ, (6 : ℕ) • t (j + 1) = t j}
  zero_mem' j := by simp
  add_mem' {x y} hx hy j := by simp [smul_add, hx j, hy j]
  neg_mem' {x} hx j := by simp [hx j]
abbrev Solenoid6 : Type := ↥solenoidSubgroup
/-- The solenoid subgroup is closed in `ℕ → AddCircle 1`, hence compact. -/
theorem isClosed_solenoidSubgroup : IsClosed (solenoidSubgroup : Set (ℕ → AddCircle (1 : ℝ))) := by
  have h : (solenoidSubgroup : Set (ℕ → AddCircle (1 : ℝ))) =
      ⋂ j : ℕ, {t : ℕ → AddCircle (1 : ℝ) | (6 : ℕ) • t (j + 1) = t j} := by
    ext t; simp [solenoidSubgroup]
  rw [h]
  refine isClosed_iInter fun j => isClosed_eq ?_ (continuous_apply j)
  exact Continuous.comp (continuous_zsmul (6 : ℤ)) (continuous_apply (j + 1))
instance : CompactSpace Solenoid6 := isCompact_iff_compactSpace.mp isClosed_solenoidSubgroup.isCompact
/-- Dual automorphism `α_2` (multiplication by 2) on `Σ_6`. -/
def solenoidAlpha2 : AddAut Solenoid6 where
  toFun t := ⟨fun j => (2 : ℕ) • t.1 j, fun j => by
    have ht := t.2 j
    calc (6 : ℕ) • ((2 : ℕ) • t.1 (j + 1)) = (2 : ℕ) • ((6 : ℕ) • t.1 (j + 1)) := by
          rw [smul_comm]
      _ = (2 : ℕ) • t.1 j := by rw [ht]⟩
  invFun t := ⟨fun j => (3 : ℕ) • t.1 (j + 1), fun j => by
    have ht := t.2 (j + 1)
    calc (6 : ℕ) • ((3 : ℕ) • t.1 (j + 2)) = (3 : ℕ) • ((6 : ℕ) • t.1 (j + 2)) := by
          rw [smul_comm]
      _ = (3 : ℕ) • t.1 (j + 1) := by rw [ht]⟩
  left_inv t := by
    ext j
    change (3 : ℕ) • ((2 : ℕ) • t.1 (j + 1)) = t.1 j
    rw [← mul_smul]
    exact t.2 j
  right_inv t := by
    ext j
    change (2 : ℕ) • ((3 : ℕ) • t.1 (j + 1)) = t.1 j
    rw [← mul_smul]
    exact t.2 j
  map_add' x y := by ext j; exact smul_add (2 : ℕ) (x.1 j) (y.1 j)
/-- Dual automorphism `α_3` (multiplication by 3) on `Σ_6`. -/
def solenoidAlpha3 : AddAut Solenoid6 where
  toFun t := ⟨fun j => (3 : ℕ) • t.1 j, fun j => by
    have ht := t.2 j
    calc (6 : ℕ) • ((3 : ℕ) • t.1 (j + 1)) = (3 : ℕ) • ((6 : ℕ) • t.1 (j + 1)) := by
          rw [smul_comm]
      _ = (3 : ℕ) • t.1 j := by rw [ht]⟩
  invFun t := ⟨fun j => (2 : ℕ) • t.1 (j + 1), fun j => by
    have ht := t.2 (j + 1)
    calc (6 : ℕ) • ((2 : ℕ) • t.1 (j + 2)) = (2 : ℕ) • ((6 : ℕ) • t.1 (j + 2)) := by
          rw [smul_comm]
      _ = (2 : ℕ) • t.1 (j + 1) := by rw [ht]⟩
  left_inv t := by
    ext j
    change (2 : ℕ) • ((3 : ℕ) • t.1 (j + 1)) = t.1 j
    rw [← mul_smul]
    exact t.2 j
  right_inv t := by
    ext j
    change (3 : ℕ) • ((2 : ℕ) • t.1 (j + 1)) = t.1 j
    rw [← mul_smul]
    exact t.2 j
  map_add' x y := by ext j; exact smul_add (3 : ℕ) (x.1 j) (y.1 j)
/-- Explicit `H_3(ℤ)` automorphism action on `Σ_6^ℤ` (eq. (15)/(34)): `(T_{U^a V^b Z^c} x)_k = α_3^b α_2^{c - b(k-a)}(x_{k-a})`. -/
def solenoidAct (g : Heisenberg3) (x : ℤ → Solenoid6) : ℤ → Solenoid6 := fun k =>
    ((solenoidAlpha3.toEquiv : Equiv.Perm Solenoid6) ^ g.b)
      (((solenoidAlpha2.toEquiv : Equiv.Perm Solenoid6) ^ (g.c - g.b * (k - g.a))) (x (k - g.a)))
/-- Normalized Haar probability measure on `Σ_6` (`m_{Σ_6}(Σ_6) = 1`). -/
noncomputable def solenoidHaarMeasure : Measure Solenoid6 :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts Solenoid6)
/-- Normalized product Haar measure on `Σ_6^ℤ`. -/
noncomputable def solenoidProductMeasure : Measure (ℤ → Solenoid6) :=
  Measure.infinitePi (fun _ : ℤ => solenoidHaarMeasure)
/-- A function `φ : G → ℝ` is symmetric and positive-definite. -/
def IsSymmPosDef {G : Type*} [Group G] (φ : G → ℝ) : Prop := (∀ g, φ g⁻¹ = φ g) ∧
  ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, c i * starRingEnd ℂ (c j) * (φ ((g i)⁻¹ * g j) : ℂ)).re
/-- A stationary centered real Gaussian left `G`-system on `(G → ℝ, μ_φ)` with covariance `φ`. -/
structure StationaryGaussianSystem (G : Type*) [Group G] (φ : G → ℝ) (μ : Measure (G → ℝ)) where
  isProb : IsProbabilityMeasure μ
  isGaussian : IsGaussianProcess (fun (u : G) (y : G → ℝ) => y u) μ
  centered : ∀ u : G, ∫ y, y u ∂μ = 0
  cov : ∀ u u' : G, ∫ y, y u * y u' ∂μ = φ (u⁻¹ * u')
  mp : ∀ g : G, MeasurePreserving (fun (y : G → ℝ) (u : G) => y (g⁻¹ * u)) μ μ
/-- The `MPSystem` induced by a `StationaryGaussianSystem`. -/
def StationaryGaussianSystem.toMPSystem {G : Type*} [Group G] {φ : G → ℝ} {μ : Measure (G → ℝ)}
    (GS : StationaryGaussianSystem G φ μ) : MPSystem G (G → ℝ) μ where
  isProb := GS.isProb
  act g y u := y (g⁻¹ * u)
  act_one y := by funext u; simp
  act_mul g h y := by funext u; simp [mul_assoc]
  mp := GS.mp
/-- Fourier coefficient `ν̂(n) = ∫_𝕋 e(-n θ) dν(θ)` of a Borel measure `ν` on `AddCircle 1`. -/
noncomputable def torusFourierCoeff (ν : Measure (AddCircle (1 : ℝ))) (n : ℤ) : ℂ :=
  ∫ θ, AddCircle.toCircle (-(n • θ)) ∂ν
/-- The Heisenberg covariance `φ(U^a V^b Z^c) = 1_{a=0} ν̂(b) ν̂(c)` (eq. (17)). -/
noncomputable def heisRieszCov (ν : Measure (AddCircle (1 : ℝ))) (g : Heisenberg3) : ℝ :=
  if g.a = 0 then (torusFourierCoeff ν g.b).re * (torusFourierCoeff ν g.c).re else 0
namespace Statements
/-- Theorem 2(a): Exact `c`-step Engel-commutator Gowers `U^{s+1}([1,N])` box bound (eq. (4)) for a measure-preserving action of a `c`-step nilpotent group `G`, `U ≠ 1`, `U ≠ V`, `1`-bounded measurable `f_1, f_2`, any `s ≥ 0`, and any `N ≥ 1`. -/
theorem thm_engel_a {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1)
    (s N : ℕ) (hN : 1 ≤ N) :
    ∫ x, (gowersNorm (s + 1) N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) ^
        (2 ^ (s + 1)) ∂μ ≤ (2 : ℝ) ^ (s + 2) *
        (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
          avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
            ‖engelBoxIntegral S c U V s f₁ v h‖))) ^
          ((2 : ℝ) ^ (-(engelLength c U V : ℤ))) := by sorry
/-- Theorem 2(b): Uniformly weighted `L²` bound (eq. (6)) for `c`-step Engel-commutator peeling, uniform over all `1`-bounded weights `w : ℤ → ℂ`, for `U ≠ 1`, `U ≠ V`, and `N ≥ 1`. -/
theorem thm_engel_b {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (f₁ f₂ : X → ℂ) (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1)
    (w : ℤ → ℂ) (hw : ∀ n : ℤ, ‖w n‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ∫ x, ‖weightedErgAvg N w (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ^ 2 ∂μ ≤ 2 *
        (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
          avgSymBox N (fun h : Fin (engelLength c U V) → ℤ =>
            ‖engelBoxIntegral S c U V 0 f₁ v₁ h‖ ^ 2))) ^
          ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ))) := by sorry
/-- Theorem 3: For a `2`-step nilpotent group `G`, `k ≥ 2`, pairwise distinct `T_1, ..., T_k ∈ G`, and target slot `l` with `T_l ≠ 1`, there exist `(k, T, l)`-dependent integers `M₁, t₀, L, R` (`R ≥ 1`) and explicit box-direction maps `d_t` (into `C_G(T_l)`) and `z_j` (into `Z(G)`) satisfying structure/non-degeneracy (i) and the `s`-independent Gowers `U^{s+1}` and uniformly weighted `L²` bounds (ii) (eqs. (9)–(10)) for every measure-preserving left `G`-system. -/
theorem thm_2step {G : Type*} [Group G] (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1) :
    ∃ (M₁ t₀ L R p : ℕ) (ht₀ : t₀ ≤ M₁ + 1) (hp : p = M₁ + 1 + L)
      (d : Fin t₀ → (Fin p → ℤ) → G)
      (z : Fin L → (Fin p → ℤ) → G)
      (b : Fin L → Multiplicative (Fin (M₁ + 1) → ℤ) →* G),
      1 ≤ R ∧ (let hasC := ∃ m : Fin k, m ≠ l ∧ Commute (T l) (T m)
       let hasN := ∃ m : Fin k, m ≠ l ∧ ¬ Commute (T l) (T m)
       ((¬ hasC → t₀ = 0 ∧ 1 ≤ L ∧ ∀ (s : ℕ) (v : Fin (s + 1) → ℤ) (h : Fin p → ℤ)
            (ω : Fin (s + 1) → Bool) (τ : Fin t₀ → Bool) (ε : Fin L → Bool),
            twoStepVertexShift (T l) d z v h ω τ ε ∈
              Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))) ∧ (hasC ∧ hasN → 1 ≤ t₀ ∧ t₀ ≤ M₁ ∧ 1 ≤ L) ∧
        (¬ hasN → t₀ = M₁ + 1 ∧ L = 0))) ∧ (∀ t : Fin t₀,
        let tIdx : Fin p := ⟨t.1, hp ▸ Nat.lt_of_lt_of_le t.2 (Nat.le_trans ht₀ (Nat.le_add_right _ _))⟩
        (∀ h, d t h ∈ Subgroup.centralizer ({T l} : Set G)) ∧
        (∀ h₁ h₂ : Fin p → ℤ, (∀ i : Fin p, i.1 ≤ t.1 → h₁ i = h₂ i) → d t h₁ = d t h₂) ∧ ∃ (m_t : Fin k),
          m_t ≠ l ∧ Commute (T l) (T m_t) ∧ (∀ h, h tIdx = 0 → d t h = 1) ∧
          (∀ a : ℤ, d t (Pi.single tIdx a) = (T l * (T m_t)⁻¹) ^ a) ∧
          (∀ h, d t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹ ∈ Subgroup.center G) ∧
          IsCentralPolyDegLe2 T (fun h => d t h * ((T l * (T m_t)⁻¹) ^ (h tIdx))⁻¹)) ∧ (∀ j : Fin L,
        let uIdx : Fin p := ⟨M₁ + 1 + j.1, hp ▸ Nat.add_lt_add_left j.2 (M₁ + 1)⟩
        let proj : (Fin p → ℤ) → Fin (M₁ + 1) → ℤ := fun h i => h ⟨i.1, hp ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
        (∀ u, b j u ∈ Subgroup.center G) ∧ (∀ h, z j h = (b j (Multiplicative.ofAdd (proj h))) ^ (h uIdx)) ∧
        (∀ h, z j h ∈ Subgroup.center G) ∧ ((∃ m_star : Fin k, m_star ≠ l ∧ ¬ Commute (T l) (T m_star) ∧
            ∀ a : ℤ,
              b j (Multiplicative.ofAdd (Pi.single ⟨M₁, Nat.lt_succ_self M₁⟩ a)) = ⁅T l, T m_star⁆ ^ (-a)) ∨
         (∃ (r : Fin (M₁ + 1)) (m_r : Fin k) (sgn : ℤ),
            t₀ ≤ r.1 ∧ r.1 < M₁ ∧ (sgn = 1 ∨ sgn = -1) ∧ m_r ≠ l ∧ ¬ Commute (T l) (T m_r) ∧
            ∀ a : ℤ,
              b j (Multiplicative.ofAdd (Pi.single r a)) = ⁅T l, T m_r⁆ ^ (sgn * a)))) ∧
      (∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) (S : MPSystem G X μ)
         (f : Fin k → X → ℂ),
         (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) → (∀ (s N : ℕ), 1 ≤ N →
           ∫ x, (gowersNorm (s + 1) N (orbitProd S T f x)) ^ (2 ^ (s + 1)) ∂μ ≤ (2 : ℝ) ^ (s + 2) *
               (avgSymBox N (fun v : Fin (s + 1) → ℤ =>
                 avgSymBox N (fun h : Fin p → ℤ =>
                   ‖twoStepBoxIntegral S (T l) d z (f l) v h‖))) ^
                 ((2 : ℝ) ^ (-(R : ℤ)))) ∧ (∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) → ∀ (N : ℕ), 1 ≤ N →
           ∫ x, ‖weightedErgAvg N w (orbitProd S T f x)‖ ^ 2 ∂μ ≤ 2 *
               (avgSymBox N (fun v₁ : Fin 1 → ℤ =>
                 avgSymBox N (fun h : Fin p → ℤ =>
                   ‖twoStepBoxIntegral S (T l) d z (f l) v₁ h‖ ^ 2))) ^
                 ((2 : ℝ) ^ (-((R + 1 : ℕ) : ℤ))))) := by sorry
/-- Theorem 5(a) (Case I, `c`-step pairs): Quantitative Gowers `U^{s+1}` and uniformly weighted `L²` decay (eqs. (12)–(13)) for `H_{U,V}`-covariant `φ`-martingale differences with `1`-transverse `φ`. -/
theorem thm_halfspace_a_caseI {c : ℕ} {G : Type*} [Group G]
    (hG : IsNilpotentOfStep c G)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    (φ : IntHom (subgroupH_UV c U V)) (hφ : IsTransverseCaseI c U V φ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
        (S : MPSystem G X μ)
        (fil : CovariantFiltration S (subgroupH_UV c U V) φ)
        (m₀ : ℤ) (d f₂ : X → ℂ),
        Measurable[fil.F m₀] d → Measurable f₂ → (∀ x, ‖d x‖ ≤ 1) → (∀ x, ‖f₂ x‖ ≤ 1) →
        (μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) → (∀ (s N : ℕ), 2 ≤ N →
          ∫ x, (gowersNorm (s + 1) N (fun n => d (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) ^
              (2 ^ (s + 1)) ∂μ ≤ (2 : ℝ) ^ (s + 2) *
              ((C₀ + (s : ℝ) + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-(engelLength c U V : ℤ)))) ∧
        (∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) → ∀ (N : ℕ), 2 ≤ N →
          ∫ x, ‖weightedErgAvg N w (fun n => d (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))‖ ^ 2 ∂μ ≤
            2 * ((C₀ + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-((engelLength c U V + 1 : ℕ) : ℤ)))) := by sorry
/-- Theorem 5(a) (Case II, `2`-step `k`-tuples): Quantitative Gowers `U^{s+1}` and uniformly weighted `L²` decay (eqs. (12)–(13)) for `H`-covariant `φ`-martingale differences. -/
theorem thm_halfspace_a_caseII {G : Type*} [Group G]
    (hG : IsNilpotentOfStep 2 G)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1)
    (H : Subgroup G) (hH : H = Subgroup.centralizer ({T l} : Set G) ∨
      ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧ H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))))
    (φ : IntHom H) (hφ : IsTransverseCaseII T l H φ) :
    ∃ (r₀ : ℕ) (C₀ : ℝ), 1 ≤ r₀ ∧ 0 < C₀ ∧ ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
        (S : MPSystem G X μ)
        (fil : CovariantFiltration S H φ)
        (m₀ : ℤ) (d : X → ℂ) (f : Fin k → X → ℂ),
        Measurable[fil.F m₀] d → (∀ m, Measurable (f m)) → (∀ x, ‖d x‖ ≤ 1) → (∀ m x, ‖f m x‖ ≤ 1) →
        (μ[d | fil.F (m₀ - 1)] =ᵐ[μ] 0) → let fd : Fin k → X → ℂ := Function.update f l d
        (∀ (s N : ℕ), 2 ≤ N → ∫ x, (gowersNorm (s + 1) N (orbitProd S T fd x)) ^ (2 ^ (s + 1)) ∂μ ≤
            (2 : ℝ) ^ (s + 2) * ((C₀ + (s : ℝ) + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-(r₀ : ℤ)))) ∧
        (∀ (w : ℤ → ℂ), (∀ n : ℤ, ‖w n‖ ≤ 1) → ∀ (N : ℕ), 2 ≤ N →
          ∫ x, ‖weightedErgAvg N w (orbitProd S T fd x)‖ ^ 2 ∂μ ≤
            2 * ((C₀ + 1) / (2 * (N : ℝ) - 1)) ^ ((2 : ℝ) ^ (-((r₀ + 1 : ℕ) : ℤ)))) := by sorry
/-- Theorem 5(b) (Case I): Pointwise Gowers uniformity for all `q ≥ 1`, simultaneous nilsequence vanishing (given `[HK]`), and fixed-weight a.e. vanishing for `f₁ ∈ L^∞(ℱ_∞)` with `𝔼[f₁|ℱ_{-∞}]=0`. -/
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
        atTop (𝓝 0)) ∧ (HostKraNilsequenceCriterion →
      ∀ᵐ x ∂μ, ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ → Tendsto (fun N => weightedErgAvg N ψ
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
    (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) → ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) := by sorry
/-- Theorem 5(b) (Case II): Pointwise Gowers uniformity, simultaneous nilsequence vanishing (given `[HK]`), and fixed-weight a.e. vanishing for `2`-step `k`-tuples. -/
theorem thm_halfspace_b_caseII {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G) (S : MPSystem G X μ)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1)
    (H : Subgroup G) (hH : H = Subgroup.centralizer ({T l} : Set G) ∨
      ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧ H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))))
    (φ : IntHom H) (hφ : IsTransverseCaseII T l H φ)
    (fil : CovariantFiltration S H φ)
    (f : Fin k → X → ℂ) (hflm : Measurable[fil.F_infty] (f l)) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C)
    (hfl0 : μ[f l | fil.F_neg_infty] =ᵐ[μ] 0) :
    (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q → Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
    (HostKraNilsequenceCriterion → ∀ᵐ x ∂μ, ∀ (d : ℕ) (ψ : ℤ → ℂ), IsNilsequence d ψ →
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
    (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
      ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0)) := by sorry
/-- Corollary 6(a) (Case I): When `H_{U,V}` is finitely generated abelian (`≃* ℤ^d × F`) and `U` and some `y_r(h₀)` have infinite order, a `1`-transverse `φ : H_{U,V} → ℤ` exists and `𝔼[f₁ | Π_H(X)] = 0` yields all conclusions of Theorem 5(b). -/
theorem cor_pinsker_a_caseI {c : ℕ} {G X F : Type*} [Group G] [MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (S : MPSystem G X μ)
    (U V : G) (hU : U ≠ 1) (hUV : U ≠ V)
    {d : ℕ} (e : subgroupH_UV c U V ≃* Multiplicative (Fin d → ℤ) × F)
    (hUinf : ¬ IsOfFinOrder U)
    (hyinf : ∃ h₀ : Fin (engelLength c U V) → ℤ, ¬ IsOfFinOrder (terminalEngelShift c U V h₀)) :
    (∃ φ : IntHom (subgroupH_UV c U V), IsTransverseCaseI c U V φ) ∧
    (∀ (f₁ f₂ : X → ℂ), Measurable f₁ → Measurable f₂ → (∃ C : ℝ, ∀ x, ‖f₁ x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖f₂ x‖ ≤ C) →
      (μ[f₁ | abelianPinsker S (subgroupH_UV c U V) e] =ᵐ[μ] 0) → (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x)))
          atTop (𝓝 0)) ∧ (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ → Tendsto (fun N => weightedErgAvg N ψ
            (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) → ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0))) := by sorry
/-- Corollary 6(a) (Case II): Existence of an `l`-transverse `φ : H → ℤ` and reduction to `Π_H(X)` for a `2`-step `k`-tuple when `H ≃* ℤ^d × F` and all directions have infinite order. -/
theorem cor_pinsker_a_caseII {G X F : Type*} [Group G] [MeasurableSpace X]
    [CommGroup F] [Fintype F] {μ : Measure X}
    (hG : IsNilpotentOfStep 2 G) (S : MPSystem G X μ)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTl : T l ≠ 1)
    (H : Subgroup G) (hH : H = Subgroup.centralizer ({T l} : Set G) ∨
      ((∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m)) ∧ H = Subgroup.closure ({T l} ∪ (Subgroup.center G : Set G))))
    {d : ℕ} (e : H ≃* Multiplicative (Fin d → ℤ) × F)
    (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    (∃ φ : IntHom H, IsTransverseCaseII T l H φ) ∧
    (∀ (f : Fin k → X → ℂ), (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
      (μ[f l | abelianPinsker S H e] =ᵐ[μ] 0) → (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧ (HostKraNilsequenceCriterion →
        ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
          Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop (𝓝 0)) ∧
      (∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x)) atTop (𝓝 0))) := by sorry
/-- Corollary 6(b): Simultaneous-nilsequence convergence (eq. (14)) for torsion-free `c`-step nilpotent actions whose relevant finitely generated abelian subgroups `H_l` have trivial Pinsker factor `Π_{H_l}(X) = {∅, X}` (covering both Case I pairs and Case II `2`-step `k`-tuples with at most one central element). -/
theorem cor_pinsker_b (hHK : HostKraNilsequenceCriterion) (hLeib : LeibmanNilsequenceLimit)
    {c : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}
    (hG : IsNilpotentOfStep c G) (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    (S : MPSystem G X μ) {k : ℕ} (hk : 1 ≤ k)
    (T : Fin k → G) (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (hcases :
      (k = 2 ∧ ∀ (i j : Fin k), i ≠ j →
        ∃ (d : ℕ) (e : subgroupH_UV c (T i) (T j) ≃* Multiplicative (Fin d → ℤ) × PUnit),
          IsTrivialSigmaAlgebraAE μ (abelianPinsker S (subgroupH_UV c (T i) (T j)) e)) ∨ (c ≤ 2 ∧
        (∀ m : Fin k, T m ∉ Subgroup.center G →
          ∃ (H : Subgroup G) (d : ℕ) (e : H ≃* Multiplicative (Fin d → ℤ) × PUnit),
            (H = Subgroup.centralizer ({T m} : Set G) ∨ ((∀ j : Fin k, j ≠ m → ¬ Commute (T m) (T j)) ∧
                H = Subgroup.closure ({T m} ∪ (Subgroup.center G : Set G)))) ∧
            IsTrivialSigmaAlgebraAE μ (abelianPinsker S H e)) ∧
        (∀ m₁ m₂ : Fin k, T m₁ ∈ Subgroup.center G → T m₂ ∈ Subgroup.center G → m₁ = m₂) ∧
        (∀ m : Fin k, T m ∈ Subgroup.center G →
          ∃ (e : Subgroup.zpowers (T m) ≃* Multiplicative (Fin 1 → ℤ) × PUnit),
            IsTrivialSigmaAlgebraAE μ (abelianPinsker S (Subgroup.zpowers (T m)) e))))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ → ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ) * L)) := by sorry
/-- Corollary 6(b) (Bernoulli shift specialization): Unconditional simultaneous-nilsequence convergence (eq. (14)) for every Bernoulli shift `(Ω^G, ν₀^{⊗G})` of a countable torsion-free `c`-step nilpotent group `G` (covering Case I pairs with `H_{T_1,T_2}, H_{T_2,T_1}` abelian, and Case II `c ≤ 2, k ≥ 1` restricting to `G₀ = ⟨T_1, ..., T_k⟩` with `H_l^{(0)}` abelian for non-central slots and at most one central element in `Z(G)`). -/
theorem cor_pinsker_b_bernoulli (hHK : HostKraNilsequenceCriterion)
    (hLeib : LeibmanNilsequenceLimit)
    {c : ℕ} {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀]
    (hG : IsNilpotentOfStep c G) (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    {k : ℕ} (hk : 1 ≤ k)
    (T : Fin k → G) (hTinj : Function.Injective T) (hTne : ∀ m, T m ≠ 1)
    (hcases :
      (k = 2 ∧ ∀ (i j : Fin k), i ≠ j →
        ∀ x ∈ subgroupH_UV c (T i) (T j), ∀ y ∈ subgroupH_UV c (T i) (T j), Commute x y) ∨ (c ≤ 2 ∧
        (let G₀ : Subgroup G := Subgroup.closure (Set.range T)
         let ZG₀ : Subgroup G := G₀ ⊓ Subgroup.centralizer (G₀ : Set G)
         (∀ m : Fin k, T m ∉ Subgroup.center G → ∃ H₀ : Subgroup G,
             (H₀ = G₀ ⊓ Subgroup.centralizer ({T m} : Set G) ∨ ((∀ j : Fin k, j ≠ m → ¬ Commute (T m) (T j)) ∧
                 H₀ = Subgroup.closure ({T m} ∪ (ZG₀ : Set G)))) ∧ (∀ x ∈ H₀, ∀ y ∈ H₀, Commute x y)) ∧
         (∀ m₁ m₂ : Fin k, T m₁ ∈ Subgroup.center G → T m₂ ∈ Subgroup.center G → m₁ = m₂))))
    (f : Fin k → (G → Ω) → ℂ) (hfm : ∀ m, Measurable (f m))
    (hfb : ∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) :
    let μ := Measure.infinitePi (fun _ : G => ν₀)
    let S := bernoulliMPSystem G Ω ν₀
    ∀ᵐ x ∂μ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ → ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd S T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ) * L)) := by sorry
/-- Theorem 7(a): The explicit automorphism action `solenoidAct` of `H_3(ℤ)` on `Σ_6^ℤ` equipped with `solenoidProductMeasure` is a faithful measure-preserving left action by continuous group automorphisms with zero `H_3(ℤ)`-entropy along `Heisenberg3.folnerBox`. -/
theorem thm_solenoid_a :
    ∃ S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure,
      (∀ g x, S.act g x = solenoidAct g x) ∧ (∀ g : Heisenberg3, Continuous (solenoidAct g) ∧
        ∀ x y : ℤ → Solenoid6, solenoidAct g (x + y) = solenoidAct g x + solenoidAct g y) ∧
      (∀ g : Heisenberg3, (∀ x, S.act g x = x) → g = 1) ∧
      systemFolnerEntropy S Heisenberg3.folnerBox = 0 := by sorry
/-- Theorem 7(b): Explicit trivial-tail `C_{H_3(ℤ)}(T)`-covariant `φ`-filtrations for every `T = U^a V^b Z^c` with `a ≠ 0` (any `φ(T₀) = λ ∈ ℤ`, `φ(Z) = -1`) and trivial-tail `⟨T⟩`-covariant filtrations for every `T ∈ ⟨V, Z⟩ \ {1}`. -/
theorem thm_solenoid_b
    (S : MPSystem Heisenberg3 (ℤ → Solenoid6) solenoidProductMeasure)
    (hS : ∀ g x, S.act g x = solenoidAct g x) :
    (∀ (T : Heisenberg3), T.a ≠ 0 → let g₀ : ℤ := (Int.gcd T.a T.b : ℤ)
      let T₀ : Heisenberg3 := ⟨T.a / g₀, T.b / g₀, 0⟩
      Subgroup.centralizer ({T} : Set Heisenberg3) = Subgroup.closure {T₀, Heisenberg3.Z} ∧
      ∀ lam : ℤ, ∃ (φ : IntHom (Subgroup.centralizer ({T} : Set Heisenberg3)))
        (fil : CovariantFiltration S (Subgroup.centralizer ({T} : Set Heisenberg3)) φ),
        (∃ hT₀ : T₀ ∈ Subgroup.centralizer ({T} : Set Heisenberg3), evalInt φ ⟨T₀, hT₀⟩ = lam) ∧
        (∃ hZ : Heisenberg3.Z ∈ Subgroup.centralizer ({T} : Set Heisenberg3), evalInt φ ⟨Heisenberg3.Z, hZ⟩ = -1) ∧
        SigmaAlgebraEqAE solenoidProductMeasure fil.F_infty inferInstance ∧
        IsTrivialSigmaAlgebraAE solenoidProductMeasure fil.F_neg_infty) ∧
    (∀ (T : Heisenberg3), T ∈ Heisenberg3.subVZ → T ≠ 1 → ∃ (φ : IntHom (Subgroup.zpowers T))
        (fil : CovariantFiltration S (Subgroup.zpowers T) φ),
        evalInt φ ⟨T, Subgroup.mem_zpowers T⟩ ≠ 0 ∧
        SigmaAlgebraEqAE solenoidProductMeasure fil.F_infty inferInstance ∧
        IsTrivialSigmaAlgebraAE solenoidProductMeasure fil.F_neg_infty) := by sorry
/-- Theorem 7(c): Unconditional simultaneous-nilsequence convergence (eq. (14)) on the zero-entropy solenoid action for all pairwise distinct `T_1, ..., T_k ∈ H_3(ℤ) \ {1}` with at most one in `⟨V, Z⟩`. -/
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
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂solenoidProductMeasure) * L)) := by sorry
/-- Theorem 8(a) (Case I, `c`-step pairs): Product factor reduction on `Y = X₀ × X_φ` for arbitrary logarithmic decay `α > 0` (eq. (16)), and fixed bounded weights when `α > 2^{r-1}`. -/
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
        atTop (𝓝 0)) ∧ (HostKraNilsequenceCriterion →
      ∀ᵐ y ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ → Tendsto (fun N => weightedErgAvg N ψ
          (fun n => f₁ (SY.act (U ^ n) y) * f₂ (SY.act (V ^ n) y))) atTop (𝓝 0)) ∧
    ((2 : ℝ) ^ ((engelLength c U V : ℤ) - 1) < α → ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ y ∂(μ₀.prod μ_φ), Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (SY.act (U ^ n) y) * f₂ (SY.act (V ^ n) y))) atTop (𝓝 0)) := by sorry
/-- Theorem 8(a) (Case II, `2`-step `k`-tuples): Product factor reduction on `Y = X₀ × X_φ` for arbitrary logarithmic decay `α > 0`, and fixed bounded weights when `α > 2^{R-1}`. -/
theorem thm_gaussian_a_caseII {G : Type*} [Group G]
    (hG : IsNilpotentOfStep 2 G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ (X₀ : Type*) [MeasurableSpace X₀] (μ₀ : Measure X₀)
        (φ : G → ℝ) (μ_φ : Measure (G → ℝ))
        (S₀ : MPSystem G X₀ μ₀) (GS : StationaryGaussianSystem G φ μ_φ)
        (C_φ α : ℝ), 0 < C_φ → 0 < α → (∀ g : G, |φ g| ≤ C_φ * (Real.log (2 + (wordLength Sgen g : ℝ))) ^ (-α)) →
        ∀ (f : Fin k → X₀ × (G → ℝ) → ℂ),
          (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ y, ‖f m y‖ ≤ C) →
          ((μ₀.prod μ_φ)[f l | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ₀.prod μ_φ] 0) →
          let SY := prodMPSystem S₀ GS.toMPSystem
          (∀ᵐ y ∂(μ₀.prod μ_φ), ∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N => gowersNorm q N (orbitProd SY T f y)) atTop (𝓝 0)) ∧ (HostKraNilsequenceCriterion →
            ∀ᵐ y ∂(μ₀.prod μ_φ), ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
              Tendsto (fun N => weightedErgAvg N ψ (orbitProd SY T f y)) atTop (𝓝 0)) ∧
          ((2 : ℝ) ^ ((r₀ : ℤ) - 1) < α → ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
              ∀ᵐ y ∂(μ₀.prod μ_φ), Tendsto (fun N => weightedErgAvg N w (orbitProd SY T f y))
                atTop (𝓝 0)) := by sorry
/-- Theorem 8(b): Unconditional simultaneous-nilsequence convergence (eq. (14)) on `X_φ` for torsion-free finitely generated `c`-step nilpotent `G` (`k = 2` arbitrary `c`, or `c ≤ 2` arbitrary `k ≥ 2`) with any logarithmic decay `α > 0`. -/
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
    ∀ᵐ x ∂μ_φ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ → ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
        Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T f x)) atTop
          (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ_φ) * L)) := by sorry
/-- Theorem 8(c): Zero-entropy singular Heisenberg Gaussian separation: for every `0 < α < 1/2`, there exists a symmetric purely singular Borel probability measure `ν ⟂ₘ haarAddCircle` with `|ν̂(n)| = O((log(2+|n|))^{-α})` such that `φ = heisRieszCov ν` is symmetric positive-definite on `H_3(ℤ)` satisfying logarithmic word-metric decay, and any stationary Gaussian `H_3(ℤ)`-action with covariance `φ` has (i) zero entropies on `H_3(ℤ)`, `⟨U, Z⟩`, `⟨V, Z⟩`, (ii) full coordinate and finite coordinate-grid half-space tails on `⟨U, Z⟩` and `⟨V, Z⟩`, and (iii) simultaneous nilsequence convergence (eq. (14)) for all pairwise distinct `k`-tuples (`k ≥ 2`) in `H_3(ℤ) \ {1}`. -/
theorem thm_gaussian_c
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < (1 : ℝ) / 2) :
    ∃ (ν : Measure (AddCircle (1 : ℝ))) (C_ν C_φ : ℝ),
      IsProbabilityMeasure ν ∧ ν ⟂ₘ (volume : Measure (AddCircle (1 : ℝ))) ∧
      0 < C_ν ∧ 0 < C_φ ∧ (∀ n : ℤ, torusFourierCoeff ν (-n) = torusFourierCoeff ν n ∧
        (torusFourierCoeff ν n).im = 0 ∧ ‖torusFourierCoeff ν n‖ ≤ C_ν * (Real.log (2 + (|n| : ℝ))) ^ (-α)) ∧
      IsSymmPosDef (heisRieszCov ν) ∧ (∀ g : Heisenberg3,
        |heisRieszCov ν g| ≤ C_φ * (Real.log (2 + (wordLength Heisenberg3.stdGenSet g : ℝ))) ^ (-α)) ∧
      (∃ (μ_φ : Measure (Heisenberg3 → ℝ)),
        Nonempty (StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ)) ∧
      (∀ (μ_φ : Measure (Heisenberg3 → ℝ))
        (GS : StationaryGaussianSystem Heisenberg3 (heisRieszCov ν) μ_φ),
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBox = 0 ∧
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBoxUZ = 0 ∧
        systemFolnerEntropy GS.toMPSystem Heisenberg3.folnerBoxVZ = 0 ∧
        (∀ (H : Subgroup Heisenberg3), (H = Heisenberg3.subUZ ∨ H = Heisenberg3.subVZ) → ∀ (φH : IntHom H),
            (∃ hZ : Heisenberg3.Z ∈ H, evalInt φH ⟨Heisenberg3.Z, hZ⟩ ≠ 0) →
            ∀ (F : Finset Heisenberg3) (n : F → ℕ) (q : (u : F) → ℝ → Fin (n u)),
              (∀ u : F, Measurable (q u) ∧ ∀ i : Fin (n u), ((q u) ⁻¹' {i}).OrdConnected) →
              let gridPart : (Heisenberg3 → ℝ) → ((u : F) → Fin (n u)) := fun y u => q u (y u.1)
              SigmaAlgebraEqAE μ_φ
                (partitionHalfSpaceTail GS.toMPSystem H φH gridPart)
                (⨆ g : H, MeasurableSpace.comap
                  (fun y : Heisenberg3 → ℝ => gridPart (GS.toMPSystem.act g.1 y)) ⊤)) ∧
        (∀ (H : Subgroup Heisenberg3), (H = Heisenberg3.subUZ ∨ H = Heisenberg3.subVZ) → ∀ (φH : IntHom H),
            (∃ hZ : Heisenberg3.Z ∈ H, evalInt φH ⟨Heisenberg3.Z, hZ⟩ ≠ 0) → ∀ (u₀ : Heisenberg3),
              SigmaAlgebraLeAE μ_φ
                (MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y u₀) inferInstance)
                (⨅ m : ℤ, ⨆ (g : H) (_ : evalInt φH g ≤ m),
                  MeasurableSpace.comap (fun y : Heisenberg3 → ℝ => y (g.1⁻¹ * u₀))
                    inferInstance)) ∧ (HostKraNilsequenceCriterion → LeibmanNilsequenceLimit →
          ∀ {k : ℕ}, 2 ≤ k → ∀ (T : Fin k → Heisenberg3),
            Function.Injective T → (∀ m, T m ≠ 1) → ∀ (f : Fin k → (Heisenberg3 → ℝ) → ℂ),
              (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) →
              ∀ᵐ x ∂μ_φ, ∀ (d₀ : ℕ) (ψ : ℤ → ℂ), IsNilsequence d₀ ψ →
                ∃ L : ℂ, Tendsto (fun N => ergAvg N ψ) atTop (𝓝 L) ∧
                  Tendsto (fun N => weightedErgAvg N ψ (orbitProd GS.toMPSystem T f x)) atTop
                    (𝓝 ((∏ m : Fin k, ∫ y, f m y ∂μ_φ) * L)))) := by sorry
/-- Theorem 9(a) (Case I, `c`-step pairs): Quantitative multiple mixing at order `2^{s+2}` with `β > 2^r` implies fixed-weight a.e. vanishing (`s = 0`), a.e. Gowers `U^{s+1}` vanishing (`s ≥ 1`), and simultaneous `U^q` and polynomial-phase vanishing when satisfied for infinitely many `s ≥ 1`. -/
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
    let qMixAt (s : ℕ) : Prop := ∃ β : ℝ, (2 : ℝ) ^ (engelLength c U V) < β ∧
        ∀ f ∈ D, ∃ C_f : ℝ, 0 < C_f ∧ ∀ (F : Finset G), F.card = 2 ^ (s + 2) →
            ∀ (Δ : ℕ), 1 ≤ Δ → (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
              ∀ (σ : G → Bool),
                ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (f (S.act g w))) ∂μ‖ ≤
                  C_f * (Real.log (2 + (Δ : ℝ))) ^ (-β)
    (qMixAt 0 → ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
        ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧ (∀ s : ℕ, 1 ≤ s → qMixAt s →
      ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N
        (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧ ((∃ᶠ s : ℕ in atTop, qMixAt s) →
      (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q → Tendsto (fun N => gowersNorm q N
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0)) ∧ (∀ᵐ x ∂μ, ∀ (P : Polynomial ℝ),
        Tendsto (fun N => weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ)))
          (fun n => f₁ (S.act (U ^ n) x) * f₂ (S.act (V ^ n) x))) atTop (𝓝 0))) := by sorry
/-- Theorem 9(a) (Case II, `2`-step `k`-tuples): Quantitative multiple mixing at order `2^{s+1+t₀+L}` with `β > 2^{r₀}` implies fixed-weight a.e. vanishing (`s = 0`), Gowers `U^{s+1}` a.e. vanishing (`s ≥ 1`), and simultaneous `U^q` and polynomial-phase a.e. vanishing when satisfied for infinitely many `s ≥ 1`. -/
theorem thm_mixing_a_caseII {G : Type*} [Group G]
    (hG : IsNilpotentOfStep 2 G) (Sgen : Finset G) (hSgen : IsSymmetricGenSet Sgen)
    {k : ℕ} (hk : 2 ≤ k) (T : Fin k → G) (hT : Function.Injective T)
    (l : Fin k) (hTlinf : ¬ IsOfFinOrder (T l))
    (hCinf : ∀ m : Fin k, m ≠ l → Commute (T l) (T m) → ¬ IsOfFinOrder (T l * (T m)⁻¹))
    (hNinf : ∀ m : Fin k, m ≠ l → ¬ Commute (T l) (T m) → ¬ IsOfFinOrder ⁅T l, T m⁆) :
    ∃ (r₀ t₀ L : ℕ), 1 ≤ r₀ ∧ 1 ≤ t₀ + L ∧ ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
        (S : MPSystem G X μ)
        (D : Set (X → ℂ)),
        (∀ f ∈ D, Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ ∫ x, f x ∂μ = 0) →
        (∀ (f : X → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∫ x, f x ∂μ = 0 →
          ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (cs : Fin n → ℂ) (gs : Fin n → X → ℂ),
            (∀ i, gs i ∈ D) ∧ ∫ x, ‖f x - ∑ i : Fin n, cs i * gs i x‖ ^ 2 ∂μ < ε) → ∀ (f : Fin k → X → ℂ),
          (∀ m, Measurable (f m)) → (∀ m, ∃ C : ℝ, ∀ x, ‖f m x‖ ≤ C) → ∫ x, f l x ∂μ = 0 →
          let qMixAt (s : ℕ) : Prop := ∃ β : ℝ, (2 : ℝ) ^ r₀ < β ∧
              ∀ g₀ ∈ D, ∃ C_g : ℝ, 0 < C_g ∧ ∀ (F : Finset G), F.card = 2 ^ (s + 1 + t₀ + L) →
                  ∀ (Δ : ℕ), 1 ≤ Δ → (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' → Δ ≤ wordLength Sgen (g * g'⁻¹)) →
                    ∀ (σ : G → Bool),
                      ‖∫ w, (∏ g ∈ F, conjPow (if σ g then 1 else 0) (g₀ (S.act g w))) ∂μ‖ ≤
                        C_g * (Real.log (2 + (Δ : ℝ))) ^ (-β)
          (qMixAt 0 → ∀ (w : ℤ → ℂ), (∃ B : ℝ, ∀ n : ℤ, ‖w n‖ ≤ B) →
              ∀ᵐ x ∂μ, Tendsto (fun N => weightedErgAvg N w (orbitProd S T f x))
                atTop (𝓝 0)) ∧ (∀ s : ℕ, 1 ≤ s → qMixAt s →
            ∀ᵐ x ∂μ, Tendsto (fun N => gowersNorm (s + 1) N (orbitProd S T f x))
              atTop (𝓝 0)) ∧ ((∃ᶠ s : ℕ in atTop, qMixAt s) →
            (∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q → Tendsto (fun N => gowersNorm q N (orbitProd S T f x)) atTop (𝓝 0)) ∧
            (∀ᵐ x ∂μ, ∀ (P : Polynomial ℝ),
              Tendsto (fun N => weightedErgAvg N (fun n => ePhase (P.eval (n : ℝ)))
                (orbitProd S T f x)) atTop (𝓝 0))) := by sorry
/-- Theorem 9(b): Sharpness of commutator transversality: there exists a faithful measure-preserving `H_3(ℤ)`-action with a `⟨U, Z⟩`-covariant `φ`-filtration for `φ(U^a Z^c) = a` (`φ(U) = 1`, `φ(Z) = 0`) and `1`-bounded `f_1, f_2` satisfying `𝔼[f_1 | ℱ_{-∞}] = 0` and `𝔼[f_1 | Π_{⟨U⟩}(X)] = 0`, yet `f_1(U^n x) f_2(V^n x) = 1` identically for all `n ∈ ℤ` and all `x ∈ X`. -/
theorem thm_mixing_b :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
      (S : MPSystem Heisenberg3 X μ)
      (φ : IntHom Heisenberg3.subUZ)
      (fil : CovariantFiltration S Heisenberg3.subUZ φ)
      (eU : Subgroup.zpowers Heisenberg3.U ≃* Multiplicative (Fin 1 → ℤ) × PUnit)
      (f₁ f₂ : X → ℂ),
      (∀ g : Heisenberg3, (∀ x, S.act g x = x) → g = 1) ∧
      (evalInt φ ⟨Heisenberg3.U, Subgroup.subset_closure (Or.inl rfl)⟩ = 1) ∧
      (evalInt φ ⟨Heisenberg3.Z, Subgroup.subset_closure (Or.inr rfl)⟩ = 0) ∧ Measurable f₁ ∧ Measurable f₂ ∧
      (∀ x, ‖f₁ x‖ ≤ 1) ∧ (∀ x, ‖f₂ x‖ ≤ 1) ∧ (μ[f₁ | fil.F_neg_infty] =ᵐ[μ] 0) ∧
      (μ[f₁ | abelianPinsker S (Subgroup.zpowers Heisenberg3.U) eU] =ᵐ[μ] 0) ∧ (∀ (n : ℤ) (x : X),
        f₁ (S.act (Heisenberg3.U ^ n) x) * f₂ (S.act (Heisenberg3.V ^ n) x) = 1) := by sorry
end Statements
end NilpotentGowers
