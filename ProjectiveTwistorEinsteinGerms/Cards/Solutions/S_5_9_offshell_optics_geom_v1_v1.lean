module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_optics_geom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_fresh_optics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_compose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_fundamental_eq_on_same_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_projective_covariance
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an18_clock_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof solution for `T_5_9_offshell_optics_geom_v1` (Block I-B Card B5b2)

Upgrades B5b1 (`T_5_9_offshell_fresh_optics_v1`) to deliver:
1. Exact off-shell `IsStoredRayGeometry D (Y p ε) (normalized p ε)` (universal Wronskian `det = 1`,
   exact off-shell Ricci potential reparametrization covariance along rehit rays, and optical bundle
   cocycle without any Einstein equation or Cartan witness `W`);
2. Full joint analyticity `∀ s, StoredRayAnalyticOn U₀ 0 D Y s` and 0-parameter slice
   `∀ p ∈ U₀, ∀ s, StoredRayAnalyticOn Set.univ 0 D (fun _ => Y p) s` across all 14 stored
   component families (including `.cauchy`, `.hit`, `.hitTime`, `.optical`, `.affine`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology BigOperators

/-! ### Part 1: Off-shell optical bundle algebra & cocycle -/

private def b5b2_diag (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, c]

private theorem b5b2_diag_mul (a b : ℂ) : b5b2_diag a * b5b2_diag b = b5b2_diag (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b5b2_diag, Matrix.mul_apply, Fin.sum_univ_two]

private theorem b5b2_diag_one : b5b2_diag 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b5b2_diag]

private theorem b5b2_diag_det (c : ℂ) : (b5b2_diag c).det = c := by
  simp [b5b2_diag, Matrix.det_fin_two_of]

private theorem b5b2_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem b5b2_sign_sq (i : K5Chart) : generationHilbertFrameSign i ^ 2 = 1 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem b5b2_fundamental_det {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsOpticalFundamentalOn U κ F) (hU : IsPreconnected U) {τ : ℂ} (hτ : τ ∈ U) :
    (F τ).det = 1 := by
  obtain ⟨hUo, h0, hF0, hd⟩ := h
  have e : (fun s => (F s).det) = fun s => F s 0 0 * F s 1 1 - F s 0 1 * F s 1 0 :=
    funext fun s => Matrix.det_fin_two (F s)
  have hD : ∀ t ∈ U, HasDerivAt (fun s => (F s).det) 0 t := by
    intro t ht
    have key := ((hd t ht 0).1.mul (hd t ht 1).2).sub ((hd t ht 1).1.mul (hd t ht 0).2)
    rw [e]
    convert key using 1
    ring
  have hdiff : DifferentiableOn ℂ (fun s => (F s).det) U :=
    fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  have hzero : U.EqOn (deriv fun s => (F s).det) 0 := fun t ht => (hD t ht).deriv
  have hc : (F τ).det = (F 0).det := hUo.is_const_of_deriv_eq_zero hU hdiff hzero hτ h0
  rw [hc, hF0, Matrix.det_one]

private theorem b5b2_affine_deriv {G : ℂ → ℂ} {G' : ℂ} {τ c t : ℂ}
    (h : HasDerivAt G G' (τ + c * t)) : HasDerivAt (fun s => G (τ + c * s)) (G' * c) t := by
  have ha : HasDerivAt (fun s : ℂ => τ + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add τ
  exact h.comp t ha

private theorem b5b2_fundamental_reparam
    (huniq : T_5_3_optical_fundamental_eq_on_same_potential)
    {Ui V : Set ℂ} {κi κj : ℂ → ℂ} {Fi Fj : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {τ c : ℂ}
    (hc : c ≠ 0) (hFi : IsOpticalFundamentalOn Ui κi Fi) (hUi : IsPreconnected Ui)
    (hτ : τ ∈ Ui) (hFj : IsOpticalFundamentalOn V κj Fj) (hV : IsPreconnected V)
    (hmap : ∀ u ∈ V, τ + c * u ∈ Ui)
    (hκ : ∀ u ∈ V, κj u = c ^ 2 * κi (τ + c * u)) :
    ∀ u ∈ V, Fj u * (b5b2_diag c * Fi τ) = b5b2_diag c * Fi (τ + c * u) := by
  have hdetF : IsUnit (Fi τ).det := by
    rw [b5b2_fundamental_det hFi hUi hτ]; exact isUnit_one
  have hdetD : IsUnit (b5b2_diag c).det := by
    rw [b5b2_diag_det]; exact Ne.isUnit hc
  set K : Matrix (Fin 2) (Fin 2) ℂ := (Fi τ)⁻¹ * (b5b2_diag c)⁻¹ with hK
  have hKinv : K * (b5b2_diag c * Fi τ) = 1 := by
    rw [hK, Matrix.mul_assoc, ← Matrix.mul_assoc (b5b2_diag c)⁻¹,
      Matrix.nonsing_inv_mul _ hdetD, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdetF]
  set H : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s => b5b2_diag c * Fi (τ + c * s) * K with hH
  have e00 : b5b2_diag c 0 0 = 1 := rfl
  have e01 : b5b2_diag c 0 1 = 0 := rfl
  have e10 : b5b2_diag c 1 0 = 0 := rfl
  have e11 : b5b2_diag c 1 1 = c := rfl
  have hrow0 : ∀ s k, H s 0 k = Fi (τ + c * s) 0 0 * K 0 k + Fi (τ + c * s) 0 1 * K 1 k := by
    intro s k
    simp only [hH, Matrix.mul_apply, Fin.sum_univ_two, e00, e01]
    ring
  have hrow1 : ∀ s k,
      H s 1 k = c * (Fi (τ + c * s) 1 0 * K 0 k + Fi (τ + c * s) 1 1 * K 1 k) := by
    intro s k
    simp only [hH, Matrix.mul_apply, Fin.sum_univ_two, e10, e11]
    ring
  have hdi := hFi.2.2.2
  have hHfund : IsOpticalFundamentalOn V κj H := by
    refine ⟨hFj.1, hFj.2.1, ?_, ?_⟩
    · show b5b2_diag c * Fi (τ + c * 0) * K = 1
      rw [mul_zero, add_zero, Matrix.mul_assoc, hK, ← Matrix.mul_assoc (Fi τ),
        Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdetD]
    · intro t ht k
      have hm := hmap t ht
      have d00 := b5b2_affine_deriv (hdi (τ + c * t) hm 0).1
      have d01 := b5b2_affine_deriv (hdi (τ + c * t) hm 1).1
      have d10 := b5b2_affine_deriv (hdi (τ + c * t) hm 0).2
      have d11 := b5b2_affine_deriv (hdi (τ + c * t) hm 1).2
      constructor
      · have key := (d00.mul_const (K 0 k)).add (d01.mul_const (K 1 k))
        have e : (fun s => H s 0 k) =
            fun s => Fi (τ + c * s) 0 0 * K 0 k + Fi (τ + c * s) 0 1 * K 1 k :=
          funext fun s => hrow0 s k
        rw [e, hrow1]
        convert key using 1
        ring
      · have key := ((d10.mul_const (K 0 k)).add (d11.mul_const (K 1 k))).const_mul c
        have e : (fun s => H s 1 k) =
            fun s => c * (Fi (τ + c * s) 1 0 * K 0 k + Fi (τ + c * s) 1 1 * K 1 k) :=
          funext fun s => hrow1 s k
        rw [e, hrow0, hκ t ht]
        convert key using 1
        ring
  intro u hu
  have hEq : Fj u = H u := huniq V κj Fj H hV hFj hHfund hu
  rw [hEq]
  show b5b2_diag c * Fi (τ + c * u) * K * (b5b2_diag c * Fi τ) = _
  rw [Matrix.mul_assoc, hKinv, Matrix.mul_one]

private theorem b5b2_convex_inter2 {Ui Uj : Set ℂ} (hUi : Convex ℝ Ui) (hUj : Convex ℝ Uj)
    (τ c : ℂ) : Convex ℝ (Uj ∩ {u | τ + c * u ∈ Ui}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hUj hx.1 hy.1 ha hb hab, ?_⟩
  have h := hUi hx.2 hy.2 ha hb hab
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have e : a • (τ + c * x) + b • (τ + c * y) = τ + c * (a • x + b • y) := by
    simp only [Complex.real_smul]
    linear_combination τ * hab'
  show τ + c * (a • x + b • y) ∈ Ui
  rw [← e]
  exact h

private theorem b5b2_optical_cocycle (huniq : T_5_3_optical_fundamental_eq_on_same_potential)
    {Ui Uj : Set ℂ} {κi κj : ℂ → ℂ} {Fi Fj : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {τij τjl τil cij cjl cil : ℂ}
    (hc : cij ≠ 0) (hFi : IsOpticalFundamentalOn Ui κi Fi) (hUi : Convex ℝ Ui)
    (hFj : IsOpticalFundamentalOn Uj κj Fj) (hUj : Convex ℝ Uj)
    (hτij : τij ∈ Ui) (hτjl : τjl ∈ Uj) (hτil : τil = τij + cij * τjl) (hτilU : τil ∈ Ui)
    (hcil : cil = cij * cjl)
    (hκ : ∀ u ∈ Uj, τij + cij * u ∈ Ui → κj u = cij ^ 2 * κi (τij + cij * u)) :
    b5b2_diag cjl * Fj τjl * (b5b2_diag cij * Fi τij) = b5b2_diag cil * Fi τil := by
  set V : Set ℂ := Uj ∩ {u | τij + cij * u ∈ Ui}
  have hVo : IsOpen V := by
    refine hFj.1.inter (hFi.1.preimage ?_)
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hV0 : (0 : ℂ) ∈ V := ⟨hFj.2.1, by simpa using hτij⟩
  have hVc : Convex ℝ V := b5b2_convex_inter2 hUi hUj τij cij
  have hFV : IsOpticalFundamentalOn V κj Fj :=
    ⟨hVo, hV0, hFj.2.2.1, fun t ht => hFj.2.2.2 t ht.1⟩
  have hτV : τjl ∈ V := ⟨hτjl, by show τij + cij * τjl ∈ Ui; rw [← hτil]; exact hτilU⟩
  have key := b5b2_fundamental_reparam huniq hc hFi hUi.isPreconnected hτij hFV
    hVc.isPreconnected (fun u hu => hu.2) (fun u hu => hκ u hu.1 hu.2) τjl hτV
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, b5b2_diag_mul, ← hτil, hcil, mul_comm cjl cij]

private theorem b5b2_opticalBundle (huniq : T_5_3_optical_fundamental_eq_on_same_potential)
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hA : IsHoloAtlas n U O φ)
    (R : ι → (Fin n → ℂ) → Set ℂ) (κ : ι → (Fin n → ℂ) → ℂ → ℂ)
    (F : ι → (Fin n → ℂ) → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (τ c : ι → ι → (Fin n → ℂ) → ℂ)
    (hF : ∀ i, ∀ z ∈ U i, IsOpticalFundamentalOn (R i z) (κ i z) (F i z) ∧ Convex ℝ (R i z))
    (hτ : ∀ i j, ∀ z ∈ O i j, τ i j z ∈ R i z)
    (hc : ∀ i j, ∀ z ∈ O i j, c i j z ≠ 0)
    (hdiag : ∀ i, ∀ z ∈ U i, τ i i z = 0 ∧ c i i z = 1)
    (hτc : ∀ i j l, ∀ z ∈ O i j, φ i j z ∈ O j l →
      τ i l z = τ i j z + c i j z * τ j l (φ i j z))
    (hcc : ∀ i j l, ∀ z ∈ O i j, φ i j z ∈ O j l → c i l z = c i j z * c j l (φ i j z))
    (hκ : ∀ i j, ∀ z ∈ O i j, ∀ u ∈ R j (φ i j z), τ i j z + c i j z * u ∈ R i z →
      κ j (φ i j z) u = c i j z ^ 2 * κ i z (τ i j z + c i j z * u))
    (hd : ∀ i j a b,
      DifferentiableOn ℂ (fun z => (b5b2_diag (c i j z) * F i z (τ i j z)) a b) (O i j)) :
    IsHoloBundle U O φ 2 (fun i j z => b5b2_diag (c i j z) * F i z (τ i j z)) ∧
    ∀ i j, ∀ z ∈ O i j, (b5b2_diag (c i j z) * F i z (τ i j z))⁻¹ =
      b5b2_diag (c j i (φ i j z)) * F j (φ i j z) (τ j i (φ i j z)) := by
  have hsub : ∀ i j, O i j ⊆ U i := fun i j => (hA.2.1 i j).2
  have hcoc : ∀ i j l, ∀ z ∈ O i j, φ i j z ∈ O j l →
      b5b2_diag (c j l (φ i j z)) * F j (φ i j z) (τ j l (φ i j z)) *
        (b5b2_diag (c i j z) * F i z (τ i j z)) = b5b2_diag (c i l z) * F i z (τ i l z) := by
    intro i j l z hz hφ
    have hzi : z ∈ U i := hsub i j hz
    have hφj : φ i j z ∈ U j := hsub j l hφ
    have hzl : z ∈ O i l := (hA.2.2.2.2.2.2.1 i j l z hz hφ).1
    exact b5b2_optical_cocycle huniq (hc i j z hz) (hF i z hzi).1 (hF i z hzi).2
      (hF j (φ i j z) hφj).1 (hF j (φ i j z) hφj).2 (hτ i j z hz) (hτ j l (φ i j z) hφ)
      (hτc i j l z hz hφ) (hτ i l z hzl) (hcc i j l z hz hφ) (hκ i j z hz)
  have hid : ∀ i, ∀ z ∈ U i, b5b2_diag (c i i z) * F i z (τ i i z) = 1 := by
    intro i z hz
    rw [(hdiag i z hz).1, (hdiag i z hz).2, b5b2_diag_one, (hF i z hz).1.2.2.1, Matrix.one_mul]
  refine ⟨⟨hd, hid, hcoc⟩, ?_⟩
  intro i j z hz
  have hφ : φ i j z ∈ O j i := hA.2.2.2.2.1 i j hz
  apply Matrix.inv_eq_left_inv
  rw [hcoc i j i z hz hφ]
  exact hid i z (hsub i j hz)

/-! ### Part 2: Hit time, ray reparametrization, clock cocycle, and off-shell potential covariance -/

private def b5b2_physHitTime (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Tm : ℝ) (Y : StoredRayTuple ℂ) (i j : K5Chart)
    (z : P9Pt) : ℂ :=
  Classical.epsilon fun τ : ℂ => ∃ s : ℂ,
    canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s τ

private def b5b2_hitTime (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Tm : ℝ) (Y : StoredRayTuple ℂ) (i j : K5Chart)
    (z : P9Pt) : ℂ :=
  an20ChartUnit Y i z *
    an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) (b5b2_physHitTime e F γ Tm Y i j z)

private theorem b5b2_physHitTime_eq (unique : T_4_2_hit_unique) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    (e : K5Chart ≃ Bool × Bool) (Y : StoredRayTuple ℂ) (i j : K5Chart) (z : P9Pt)
    (hw : storedMoser Y i false z ∈ canonChart r (e i))
    (hw' : storedMoser Y j false (storedPoint Y i j z) ∈ canonChart r (e j)) {s τ : ℂ}
    (hit : canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s τ) :
    b5b2_physHitTime e F γ Tm Y i j z = τ := by
  have hex : ∃ τ : ℂ, ∃ s : ℂ, canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s τ := ⟨τ, s, hit⟩
  obtain ⟨s₀, hs₀⟩ := Classical.epsilon_spec hex
  exact (unique g F γ ρ₀ R K T r Tm hflow hr hTm (e i) (e j) _ _ _ s₀ s _ τ hw hw' hw'
    hs₀ hit).2.2

private theorem b5b2_physHitTime_compose (unique : T_4_2_hit_unique) (compose : T_4_2_hit_compose)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr0 : 0 < r)
    (hr : r ≤ R) (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T) (e : K5Chart ≃ Bool × Bool)
    (Y : StoredRayTuple ℂ) (i j l : K5Chart) (z : P9Pt)
    (hw : storedMoser Y i false z ∈ canonChart r (e i))
    (hw1 : storedMoser Y j false (storedPoint Y i j z) ∈ canonChart r (e j))
    (hw2 : storedMoser Y l false (storedPoint Y i l z) ∈ canonChart r (e l))
    (hφ : storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z)) =
      storedMoser Y l false (storedPoint Y i l z))
    {s₁ τ₁ s₂ τ₂ : ℂ}
    (h1 : canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s₁ τ₁)
    (h2 : canonHitAt F γ Tm (hitBase (e j) (storedMoser Y j false (storedPoint Y i j z)))
      (canonDir F (e j) (storedMoser Y j false (storedPoint Y i j z))) (e l)
      (storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z))) s₂ τ₂) :
    canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e l)
      (storedMoser Y l false (storedPoint Y i l z)) (s₁ * s₂) (τ₁ + s₁⁻¹ * τ₂) ∧
    b5b2_physHitTime e F γ Tm Y i j z = τ₁ ∧
    b5b2_physHitTime e F γ Tm Y j l (storedPoint Y i j z) = τ₂ ∧
    b5b2_physHitTime e F γ Tm Y i l z = τ₁ + s₁⁻¹ * τ₂ := by
  have hw2' : storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z)) ∈
      canonChart r (e l) := by
    rw [hφ]; exact hw2
  have h12 := compose g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm (e i) (e j) (e l) _ _ _ s₁ s₂ τ₁ τ₂
    hw hw1 hw2' h1 h2
  rw [hφ] at h12
  exact ⟨h12, b5b2_physHitTime_eq unique hflow hr hTm e Y i j z hw hw1 h1,
    b5b2_physHitTime_eq unique hflow hr hTm e Y j l (storedPoint Y i j z) hw1 hw2' h2,
    b5b2_physHitTime_eq unique hflow hr hTm e Y i l z hw hw2 h12⟩

private theorem b5b2_ray_reparam (reparam : T_4_2_flow_reparam) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    {c d : Bool × Bool} {w w₁ : Fin 5 → ℂ} {s τ : ℂ} (hw : w ∈ canonChart r c)
    (hw₁ : w₁ ∈ canonChart r d) (hs : s ≠ 0)
    (hit : canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w₁ s τ) {t : ℂ}
    (ht : ‖t‖ < T) (ht' : ‖τ + s⁻¹ * t‖ < T) :
    γ (hitBase d w₁) (canonDir F d w₁) t = γ (hitBase c w) (canonDir F c w) (τ + s⁻¹ * t) := by
  obtain ⟨hτ, hx, hv⟩ := hit
  have hxR : ‖hitBase c w‖ < R := lt_of_lt_of_le hw.1 hr
  have hkK : ‖canonDir F c w‖ < K :=
    hflow.2.2.2.2.2.2.2.1 c _ (hitDir w) hxR hw.2.1 hw.2.2
  have hxR₁ : ‖hitBase d w₁‖ < R := lt_of_lt_of_le hw₁.1 hr
  have hkK₁ : ‖canonDir F d w₁‖ < K :=
    hflow.2.2.2.2.2.2.2.1 d _ (hitDir w₁) hxR₁ hw₁.2.1 hw₁.2.2
  have hk' : s⁻¹ • deriv (γ (hitBase c w) (canonDir F c w)) τ = canonDir F d w₁ := by
    rw [hv, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have key := reparam g γ ρ₀ R K T
    (fun y hy => ⟨(hflow.2.2.2.2.1 y hy).1, (hflow.2.2.2.2.1 y hy).2.2⟩)
    hflow.2.2.2.2.2.2.1 hflow.2.2.2.2.2.2.2.2.1 (hitBase c w) (canonDir F c w) τ s⁻¹ hxR hkK
    (lt_of_lt_of_le hτ hTm) (by rw [hx]; exact hxR₁) (by rw [hk']; exact hkK₁) t ht ht'
  rw [hx, hk'] at key
  exact key.1

private theorem b5b2_clock_reparam (hClock1 : T_6_2_an20_clock1)
    {fi fj : ℂ → ℂ} {ρ : ℝ} {τ c : ℂ} (hρ : 0 < ρ)
    (hfi : DifferentiableOn ℂ fi (ball (0 : ℂ) ρ)) (hbi : ∀ t ∈ ball (0 : ℂ) ρ, ‖fi t - 1‖ ≤ 1 / 2)
    (hfj : DifferentiableOn ℂ fj (ball (0 : ℂ) ρ)) (hbj : ∀ t ∈ ball (0 : ℂ) ρ, ‖fj t - 1‖ ≤ 1 / 2)
    (hτ : τ ∈ ball (0 : ℂ) ρ)
    (hrate : ∀ t ∈ ball (0 : ℂ) ρ, τ + c * t ∈ ball (0 : ℂ) ρ → fj t = fi (τ + c * t))
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) (ht' : τ + c * t ∈ ball (0 : ℂ) ρ) :
    c * an20Clock1 fj t = an20Clock1 fi (τ + c * t) - an20Clock1 fi τ := by
  unfold T_6_2_an20_clock1 at hClock1
  obtain ⟨_, hid, _⟩ := hClock1 hρ hfi hbi
  obtain ⟨hj0, hjd, _⟩ := hClock1 hρ hfj hbj
  have hVo : IsOpen (ball (0 : ℂ) ρ ∩ {u | τ + c * u ∈ ball (0 : ℂ) ρ}) := by
    refine isOpen_ball.inter (isOpen_ball.preimage ?_)
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hVc := b5b2_convex_inter2 (convex_ball (0 : ℂ) ρ) (convex_ball (0 : ℂ) ρ) τ c
  have hD : ∀ u ∈ ball (0 : ℂ) ρ ∩ {u | τ + c * u ∈ ball (0 : ℂ) ρ},
      HasDerivAt (fun x => c * an20Clock1 fj x - (an20Clock1 fi (τ + c * x) - an20Clock1 fi τ))
        0 u := by
    intro u hu
    have h1 : HasDerivAt (an20Clock1 fj) (fj u) u := hjd u hu.1
    have haff : HasDerivAt (fun x : ℂ => τ + c * x) c u := by
      simpa using ((hasDerivAt_id u).const_mul c).const_add τ
    have hi : HasDerivAt (an20Clock1 fi) (fi (τ + c * u)) (τ + c * u) := hid _ hu.2
    have h2 : HasDerivAt (fun x => an20Clock1 fi (τ + c * x)) (fi (τ + c * u) * c) u :=
      HasDerivAt.comp (h₂ := an20Clock1 fi) (h := fun x : ℂ => τ + c * x) u hi haff
    have h3 := (h1.const_mul c).sub (h2.sub_const (an20Clock1 fi τ))
    convert h3 using 1
    rw [hrate u hu.1 hu.2]
    ring
  have hdiff : DifferentiableOn ℂ
      (fun x => c * an20Clock1 fj x - (an20Clock1 fi (τ + c * x) - an20Clock1 fi τ))
      (ball (0 : ℂ) ρ ∩ {u | τ + c * u ∈ ball (0 : ℂ) ρ}) :=
    fun u hu => (hD u hu).differentiableAt.differentiableWithinAt
  have hzero : (ball (0 : ℂ) ρ ∩ {u | τ + c * u ∈ ball (0 : ℂ) ρ}).EqOn
      (deriv fun x => c * an20Clock1 fj x - (an20Clock1 fi (τ + c * x) - an20Clock1 fi τ)) 0 :=
    fun u hu => (hD u hu).deriv
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ ∩ {u | τ + c * u ∈ ball (0 : ℂ) ρ} := by
    refine ⟨mem_ball_self hρ, ?_⟩
    show τ + c * 0 ∈ ball (0 : ℂ) ρ
    rw [mul_zero, add_zero]
    exact hτ
  have hc : c * an20Clock1 fj t - (an20Clock1 fi (τ + c * t) - an20Clock1 fi τ) =
      c * an20Clock1 fj 0 - (an20Clock1 fi (τ + c * 0) - an20Clock1 fi τ) :=
    hVo.is_const_of_deriv_eq_zero hVc.isPreconnected hdiff hzero
      (⟨ht, ht'⟩ : t ∈ ball (0 : ℂ) ρ ∩ {u | τ + c * u ∈ ball (0 : ℂ) ρ}) h0
  simp only [hj0, mul_zero, add_zero, sub_self] at hc
  linear_combination hc

private theorem b5b2_hitTime_cocycle (hClock1 : T_6_2_an20_clock1)
    (est : T_4_2_hit_estimates) (unique : T_4_2_hit_unique) (compose : T_4_2_hit_compose)
    (reparam : T_4_2_flow_reparam) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr0 : 0 < r) (hr : r ≤ R)
    (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T) (h4 : 4 * r ≤ T) (e : K5Chart ≃ Bool × Bool)
    (Y : StoredRayTuple ℂ) (i j l : K5Chart) (z : P9Pt)
    (hw : storedMoser Y i false z ∈ canonChart r (e i))
    (hw1 : storedMoser Y j false (storedPoint Y i j z) ∈ canonChart r (e j))
    (hw2 : storedMoser Y l false (storedPoint Y i l z) ∈ canonChart r (e l))
    (hφ : storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z)) =
      storedMoser Y l false (storedPoint Y i l z))
    {s₁ τ₁ s₂ τ₂ : ℂ}
    (h1 : canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s₁ τ₁)
    (h2 : canonHitAt F γ Tm (hitBase (e j) (storedMoser Y j false (storedPoint Y i j z)))
      (canonDir F (e j) (storedMoser Y j false (storedPoint Y i j z))) (e l)
      (storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z))) s₂ τ₂)
    (hfi : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y i z)) (ball (0 : ℂ) (4 * r)))
    (hbi : ∀ t ∈ ball (0 : ℂ) (4 * r), ‖an20Rate Y (an20PhysRay e F γ Y i z) t - 1‖ ≤ 1 / 2)
    (hfj : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z)))
      (ball (0 : ℂ) (4 * r)))
    (hbj : ∀ t ∈ ball (0 : ℂ) (4 * r),
      ‖an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z)) t - 1‖ ≤ 1 / 2)
    {c : ℂ} (haj : an20ChartUnit Y j (storedPoint Y i j z) ≠ 0)
    (hc : c = an20ChartUnit Y i z / (s₁ * an20ChartUnit Y j (storedPoint Y i j z))) :
    b5b2_hitTime e F γ Tm Y i l z =
      b5b2_hitTime e F γ Tm Y i j z + c * b5b2_hitTime e F γ Tm Y j l (storedPoint Y i j z) := by
  obtain ⟨h12, hA, hB, hC⟩ :=
    b5b2_physHitTime_compose unique compose hflow hr0 hr h3 hTm e Y i j l z hw hw1 hw2 hφ h1 h2
  have hw2' : storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z)) ∈
      canonChart r (e l) := by
    rw [hφ]; exact hw2
  have b1 := (est g F γ ρ₀ R K T hflow).2.2 r Tm hr hTm _ _ _ _ _ _ hw hw1 h1
  have b2 := (est g F γ ρ₀ R K T hflow).2.2 r Tm hr hTm _ _ _ _ _ _ hw1 hw2' h2
  have b3 := (est g F γ ρ₀ R K T hflow).2.2 r Tm hr hTm _ _ _ _ _ _ hw hw2 h12
  have hs : s₁ ≠ 0 := by
    intro h0; have hb := b1.2.1; rw [h0, norm_zero] at hb; norm_num at hb
  have hρ : (0 : ℝ) < 4 * r := by linarith
  have hτ₁ : τ₁ ∈ ball (0 : ℂ) (4 * r) := by rw [mem_ball_zero_iff]; linarith [b1.1]
  have hτ₂ : τ₂ ∈ ball (0 : ℂ) (4 * r) := by rw [mem_ball_zero_iff]; linarith [b2.1]
  have hτ₃ : τ₁ + s₁⁻¹ * τ₂ ∈ ball (0 : ℂ) (4 * r) := by rw [mem_ball_zero_iff]; linarith [b3.1]
  have hrate : ∀ t ∈ ball (0 : ℂ) (4 * r), τ₁ + s₁⁻¹ * t ∈ ball (0 : ℂ) (4 * r) →
      an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z)) t =
        an20Rate Y (an20PhysRay e F γ Y i z) (τ₁ + s₁⁻¹ * t) := by
    intro t ht ht'
    have htT : ‖t‖ < T := lt_of_lt_of_le (mem_ball_zero_iff.mp ht) h4
    have htT' : ‖τ₁ + s₁⁻¹ * t‖ < T := lt_of_lt_of_le (mem_ball_zero_iff.mp ht') h4
    have hray := b5b2_ray_reparam reparam hflow hr hTm hw hw1 hs h1 htT htT'
    show Y (.density false) (storedEval Y false
        (γ (hitBase (e j) (storedMoser Y j false (storedPoint Y i j z)))
          (canonDir F (e j) (storedMoser Y j false (storedPoint Y i j z))) t)) ^ 2 =
      Y (.density false) (storedEval Y false
        (γ (hitBase (e i) (storedMoser Y i false z)) (canonDir F (e i) (storedMoser Y i false z))
          (τ₁ + s₁⁻¹ * t))) ^ 2
    rw [hray]
  have key := b5b2_clock_reparam hClock1 hρ hfi hbi hfj hbj hτ₁ hrate hτ₂ hτ₃
  have hcm : c * (s₁ * an20ChartUnit Y j (storedPoint Y i j z)) = an20ChartUnit Y i z := by
    rw [hc]; exact div_mul_cancel₀ _ (mul_ne_zero hs haj)
  have hca : c * an20ChartUnit Y j (storedPoint Y i j z) = an20ChartUnit Y i z * s₁⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hs]; linear_combination hcm
  unfold b5b2_hitTime
  rw [hA, hB, hC]
  linear_combination (-an20ChartUnit Y i z) * key +
    (-an20Clock1 (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) τ₂) * hca

private theorem b5b2_selfHit {g : MetricField} {Fr : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g Fr γ ρ₀ R K T)
    {r Tm : ℝ} (hr : r ≤ R) (hTm0 : 0 < Tm) {c : Bool × Bool} {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart r c) :
    canonHitAt Fr γ Tm (hitBase c w) (canonDir Fr c w) c w 1 0 := by
  have hxR : ‖hitBase c w‖ < R := lt_of_lt_of_le hw.1 hr
  have hkK : ‖canonDir Fr c w‖ < K :=
    hflow.2.2.2.2.2.2.2.1 c _ (hitDir w) hxR hw.2.1 hw.2.2
  have init := hflow.2.2.2.2.2.2.1.2 _ _ hxR hkK
  refine ⟨by simpa using hTm0, init.1, ?_⟩
  rw [init.2.1, one_smul]

private theorem b5b2_hitTime_self (unique : T_4_2_hit_unique) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    (hTm0 : 0 < Tm) (e : K5Chart ≃ Bool × Bool) (Y : StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt)
    (hw : storedMoser Y i false z ∈ canonChart r (e i))
    (hself : storedMoser Y i false (storedPoint Y i i z) = storedMoser Y i false z) :
    b5b2_hitTime e F γ Tm Y i i z = 0 := by
  have hw' : storedMoser Y i false (storedPoint Y i i z) ∈ canonChart r (e i) := by
    rw [hself]; exact hw
  have h1 := b5b2_selfHit hflow hr hTm0 hw
  have h1' : canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e i)
      (storedMoser Y i false (storedPoint Y i i z)) 1 0 := by
    rw [hself]; exact h1
  have h0 := b5b2_physHitTime_eq unique hflow hr hTm e Y i i z hw hw' h1'
  unfold b5b2_hitTime
  rw [h0]
  simp [an20Clock1]

private theorem b5b2_hypHitTime_eq_on (est : T_4_2_hit_estimates) {g : MetricField}
    {Fr : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g Fr γ ρ₀ R K T) {r Tm ρ : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    (hρT : ρ ≤ T) (hρr : 5 / 4 * r ≤ ρ)
    (e : K5Chart ≃ Bool × Bool) (Y : StoredRayTuple ℂ) {U : K5Chart → Set P9Pt}
    {O : K5Chart → K5Chart → Set P9Pt} {φ : K5Chart → K5Chart → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ)
    (hφS : ∀ i j, ∀ z ∈ O i j, φ i j z = storedPoint Y i j z)
    (hMemb : ∀ i, ∀ z ∈ U i, storedMoser Y i false z ∈ canonChart r (e i))
    (hHit : ∀ i j, ∀ z ∈ O i j, ∃ s τ : ℂ,
      canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s τ) :
    ∀ i j, ∀ z ∈ O i j, an49HypHitTime e Fr γ ρ Y i j z = b5b2_hitTime e Fr γ Tm Y i j z := by
  intro i j z hz
  have hzi : z ∈ U i := (hA.2.1 i j).2 hz
  have hzj : storedPoint Y i j z ∈ U j := by
    rw [← hφS i j z hz]
    exact (hA.2.1 j i).2 (hA.2.2.2.2.1 i j hz)
  obtain ⟨s, τ, hit⟩ := hHit i j z hz
  have hE := est g Fr γ ρ₀ R K T hflow
  have hEs := hE.2.2 r Tm hr hTm (e i) (e j) _ _ s τ (hMemb i z hzi) (hMemb j _ hzj) hit
  have hxR : ‖hitBase (e i) (storedMoser Y i false z)‖ < R := lt_of_lt_of_le (hMemb i z hzi).1 hr
  have hkK := (hE.1 (e i) _ hxR (hMemb i z hzi).2.1 (hMemb i z hzi).2.2).2.2
  have hkν : 1 / 50 < ‖canonDir Fr (e i) (storedMoser Y i false z)
      (p1Hat (e j).1, p1Hat (e j).2)‖ := by linarith [hEs.2.2.2]
  have hinj := hflow.2.2.2.2.2.2.2.2.2.2.2.2 (p1Hat (e j).1, p1Hat (e j).2) _ _ hxR hkK hkν
  have hex : ∃ t : ℂ, t ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay e Fr γ Y i z t (p1Hat (e j).1, p1Hat (e j).2) = 0 := by
    refine ⟨τ, mem_ball_zero_iff.mpr (lt_of_lt_of_le hEs.1 hρr), ?_⟩
    show γ (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) τ (p1Hat (e j).1, p1Hat (e j).2) = 0
    rw [hit.2.1]
    simp [hitBase]
  obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
  have hex2 : ∃ t : ℂ, ∃ s' : ℂ,
      canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s' t := ⟨τ, s, hit⟩
  obtain ⟨s', h2a, h2b, _⟩ := Classical.epsilon_spec hex2
  have h2c : an20PhysRay e Fr γ Y i z (b5b2_physHitTime e Fr γ Tm Y i j z)
      (p1Hat (e j).1, p1Hat (e j).2) = 0 := by
    show γ (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (b5b2_physHitTime e Fr γ Tm Y i j z)
        (p1Hat (e j).1, p1Hat (e j).2) = 0
    dsimp only [b5b2_physHitTime]
    rw [h2b]
    simp [hitBase]
  have heq : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay e Fr γ Y i z s (p1Hat (e j).1, p1Hat (e j).2) = 0) =
      b5b2_physHitTime e Fr γ Tm Y i j z :=
    hinj _ _ (lt_of_lt_of_le (mem_ball_zero_iff.mp he1) hρT) (lt_of_lt_of_le h2a hTm)
      (he2.trans h2c.symm)
  unfold an49HypHitTime b5b2_hitTime
  rw [heq]

private theorem b5b2_clockInv_norm_le (hClock1 : T_6_2_an20_clock1) {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ 1 / 2) {v : ℂ} (hv : v ∈ ball (0 : ℂ) (ρ / 2)) :
    ‖an20ClockInv1 f ρ v‖ ≤ 2 * ‖v‖ := by
  obtain ⟨h0, hd, -, -, hinv, -⟩ := hClock1 hρ hf hb
  obtain ⟨htb, htv⟩ := hinv v hv
  set t := an20ClockInv1 f ρ v
  have hgd : ∀ s ∈ ball (0 : ℂ) ρ, HasDerivWithinAt (fun x => an20Clock1 f x - x) (f s - 1)
      (ball (0 : ℂ) ρ) s :=
    fun s hs => ((hd s hs).sub (hasDerivAt_id s)).hasDerivWithinAt
  have hmvt := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => an20Clock1 f x - x) (f' := fun s => f s - 1) (C := 1 / 2)
    hgd hb (mem_ball_self hρ) htb
  simp only [h0, sub_zero, htv] at hmvt
  have htri := norm_sub_norm_le t v
  rw [norm_sub_rev] at htri
  linarith

private theorem b5b2_time_hasDeriv (hClock1 : T_6_2_an20_clock1) {f : ℂ → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ 1 / 2) {a s : ℂ}
    (hs : s / a ∈ ball (0 : ℂ) (ρ / 2)) :
    HasDerivAt (fun x => an20ClockInv1 f ρ (x / a))
      ((a * f (an20ClockInv1 f ρ (s / a)))⁻¹) s := by
  obtain ⟨-, hd, -, hInvA, hInv, -⟩ := hClock1 hρ hf hb
  have hI : HasDerivAt (an20ClockInv1 f ρ) (deriv (an20ClockInv1 f ρ) (s / a)) (s / a) :=
    (hInvA _ hs).differentiableAt.hasDerivAt
  have hC : HasDerivAt (an20Clock1 f) (f (an20ClockInv1 f ρ (s / a)))
      (an20ClockInv1 f ρ (s / a)) := hd _ (hInv _ hs).1
  have hcomp : HasDerivAt (fun w => an20Clock1 f (an20ClockInv1 f ρ w))
      (f (an20ClockInv1 f ρ (s / a)) * deriv (an20ClockInv1 f ρ) (s / a)) (s / a) :=
    hC.comp (s / a) hI
  have hid : HasDerivAt (fun w => an20Clock1 f (an20ClockInv1 f ρ w)) 1 (s / a) := by
    refine (hasDerivAt_id (s / a)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hs] with w hw
    exact (hInv w hw).2
  have huniq := hcomp.unique hid
  have hdiv : HasDerivAt (fun x : ℂ => x / a) a⁻¹ s := by
    simpa using (hasDerivAt_id s).div_const a
  have hall : HasDerivAt (fun x => an20ClockInv1 f ρ (x / a))
      (deriv (an20ClockInv1 f ρ) (s / a) * a⁻¹) s :=
    HasDerivAt.comp (h₂ := an20ClockInv1 f ρ) (h := fun x : ℂ => x / a) s hI hdiv
  rw [eq_inv_of_mul_eq_one_right huniq] at hall
  rw [mul_inv, mul_comm a⁻¹]
  exact hall

private theorem b5b2_metricPair_smul (A : Matrix Index Index ℂ) (α : ℂ) (v : Point) :
    metricPair A (α • v) (α • v) = α ^ 2 * metricPair A v v := by
  unfold metricPair
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

private theorem b5b2_iteratedDeriv_affine_comp {fi fj : ℂ → ℂ} {s₁ τ c τ₁ u : ℂ}
    (hfi : AnalyticAt ℂ fi (τ + c * u))
    (hrel : fj =ᶠ[𝓝 u] fun s => s₁ * (fi (τ + c * s) - τ₁)) :
    deriv fj u = s₁ * c * deriv fi (τ + c * u) ∧
    iteratedDeriv 2 fj u = s₁ * c ^ 2 * iteratedDeriv 2 fi (τ + c * u) ∧
    iteratedDeriv 3 fj u = s₁ * c ^ 3 * iteratedDeriv 3 fi (τ + c * u) := by
  have haff : ∀ s : ℂ, HasDerivAt (fun x : ℂ => τ + c * x) c s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul c).const_add τ
  have hcont : ContinuousAt (fun x : ℂ => τ + c * x) u := (haff u).continuousAt
  have hevA : ∀ᶠ s in 𝓝 u, AnalyticAt ℂ fi (τ + c * s) :=
    hcont.eventually ((isOpen_analyticAt ℂ fi).mem_nhds hfi)
  have hd1_ev : ∀ᶠ s in 𝓝 u, HasDerivAt (fun x => s₁ * (fi (τ + c * x) - τ₁))
      (s₁ * c * deriv fi (τ + c * s)) s := by
    filter_upwards [hevA] with s hs
    have h1 : HasDerivAt (fun x => fi (τ + c * x) - τ₁) (deriv fi (τ + c * s) * c) s :=
      (hs.differentiableAt.hasDerivAt.comp s (haff s)).sub_const τ₁
    have h2 := h1.const_mul s₁
    rw [show s₁ * (deriv fi (τ + c * s) * c) = s₁ * c * deriv fi (τ + c * s) by ring] at h2
    exact h2
  have hderiv1 : deriv fj =ᶠ[𝓝 u] fun s => s₁ * c * deriv fi (τ + c * s) := by
    filter_upwards [hrel.eventuallyEq_nhds, hd1_ev] with s hsr hsd
    rw [hsr.deriv_eq, hsd.deriv]
  have hd2_ev : ∀ᶠ s in 𝓝 u, HasDerivAt (fun x => s₁ * c * deriv fi (τ + c * x))
      (s₁ * c ^ 2 * iteratedDeriv 2 fi (τ + c * s)) s := by
    filter_upwards [hevA] with s hs
    have hda : AnalyticAt ℂ (deriv fi) (τ + c * s) := hs.deriv
    have h1 : HasDerivAt (fun x => deriv fi (τ + c * x)) (deriv (deriv fi) (τ + c * s) * c) s := by
      show HasDerivAt (deriv fi ∘ fun x => τ + c * x) _ s
      exact hda.differentiableAt.hasDerivAt.comp s (haff s)
    have h2 : deriv (deriv fi) (τ + c * s) = iteratedDeriv 2 fi (τ + c * s) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2] at h1
    have h3 := h1.const_mul (s₁ * c)
    rw [show s₁ * c * (iteratedDeriv 2 fi (τ + c * s) * c) =
      s₁ * c ^ 2 * iteratedDeriv 2 fi (τ + c * s) by ring] at h3
    exact h3
  have hderiv2 : iteratedDeriv 2 fj =ᶠ[𝓝 u] fun s => s₁ * c ^ 2 * iteratedDeriv 2 fi (τ + c * s) := by
    filter_upwards [hderiv1.eventuallyEq_nhds, hd2_ev] with s hsr hsd
    rw [iteratedDeriv_succ, iteratedDeriv_one, hsr.deriv_eq, hsd.deriv]
  have hd3_at : HasDerivAt (fun x => s₁ * c ^ 2 * iteratedDeriv 2 fi (τ + c * x))
      (s₁ * c ^ 3 * iteratedDeriv 3 fi (τ + c * u)) u := by
    have hit2 : iteratedDeriv 2 fi = deriv (deriv fi) := funext fun x => by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hda : AnalyticAt ℂ (iteratedDeriv 2 fi) (τ + c * u) := by
      rw [hit2]; exact hfi.deriv.deriv
    have h1 : HasDerivAt (fun x => iteratedDeriv 2 fi (τ + c * x))
        (deriv (iteratedDeriv 2 fi) (τ + c * u) * c) u := by
      show HasDerivAt (iteratedDeriv 2 fi ∘ fun x => τ + c * x) _ u
      exact hda.differentiableAt.hasDerivAt.comp u (haff u)
    have h2 : deriv (iteratedDeriv 2 fi) (τ + c * u) = iteratedDeriv 3 fi (τ + c * u) :=
      congrFun (iteratedDeriv_succ (n := 2) (f := fi)).symm (τ + c * u)
    rw [h2] at h1
    have h3 := h1.const_mul (s₁ * c ^ 2)
    rw [show s₁ * c ^ 2 * (iteratedDeriv 3 fi (τ + c * u) * c) =
      s₁ * c ^ 3 * iteratedDeriv 3 fi (τ + c * u) by ring] at h3
    exact h3
  refine ⟨hderiv1.eq_of_nhds, hderiv2.eq_of_nhds, ?_⟩
  rw [iteratedDeriv_succ, hderiv2.deriv_eq, hd3_at.deriv]

private theorem b5b2_potential_reparam_offshell
    (hClock1 : T_6_2_an20_clock1) (est : T_4_2_hit_estimates) (unique : T_4_2_hit_unique)
    (reparam : T_4_2_flow_reparam) (projCov : T_5_3_projective_covariance)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T δ₁ ρX ρ_jac : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    (hδ₁ : 0 < δ₁) (hδ₁R : δ₁ ≤ R) (hρX_eq : ρX = 600 * δ₁)
    (hρX_jac : ρX ≤ ρ_jac) (hρ_jac_T : ρ_jac ≤ T)
    (e : K5Chart ≃ Bool × Bool) (Y : StoredRayTuple ℂ) (i j : K5Chart) (z : P9Pt)
    (hw : storedMoser Y i false z ∈ canonChart δ₁ (e i))
    (hw1 : storedMoser Y j false (storedPoint Y i j z) ∈ canonChart δ₁ (e j))
    {s₁ τ₁ c : ℂ}
    (h1 : canonHitAt F γ T (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s₁ τ₁)
    (hai : an20ChartUnit Y i z ≠ 0) (haj : an20ChartUnit Y j (storedPoint Y i j z) ≠ 0)
    (hc : c = an20ChartUnit Y i z / (s₁ * an20ChartUnit Y j (storedPoint Y i j z)))
    (Mi Mj : ℂ → Fin 2 → Fin 2 → ℂ)
    (hMiA : ∀ t ∈ ball (0 : ℂ) ρ_jac, AnalyticAt ℂ Mi t ∧ (matDeriv 1 Mi t).det ≠ 0 ∧
      opticalPotential Mi t = (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
        (an20PhysRay e F γ Y i z t)))
        (deriv (an20PhysRay e F γ Y i z) t) (deriv (an20PhysRay e F γ Y i z) t))
    (hMjA : ∀ t ∈ ball (0 : ℂ) ρ_jac, AnalyticAt ℂ Mj t ∧ (matDeriv 1 Mj t).det ≠ 0 ∧
      opticalPotential Mj t = (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
        (an20PhysRay e F γ Y j (storedPoint Y i j z) t)))
        (deriv (an20PhysRay e F γ Y j (storedPoint Y i j z)) t)
        (deriv (an20PhysRay e F γ Y j (storedPoint Y i j z)) t))
    (hri : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y i z)) (ball (0 : ℂ) ρX) ∧
      ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e F γ Y i z) t - 1‖ ≤ 1 / 2)
    (hrj : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) (ball (0 : ℂ) ρX) ∧
      ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z)) t - 1‖ ≤ 1 / 2)
    {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) (4 * ‖an20ChartUnit Y j (storedPoint Y i j z)‖ * δ₁))
    (hu' : b5b2_hitTime e F γ T Y i j z + c * u ∈ ball (0 : ℂ) (4 * ‖an20ChartUnit Y i z‖ * δ₁)) :
    opticalPotential (fun v => Mj (an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) ρX
        (v / an20ChartUnit Y j (storedPoint Y i j z)))) u =
      c ^ 2 * opticalPotential (fun v => Mi (an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y i z)) ρX
        (v / an20ChartUnit Y i z))) (b5b2_hitTime e F γ T Y i j z + c * u) := by
  set ai := an20ChartUnit Y i z
  set aj := an20ChartUnit Y j (storedPoint Y i j z)
  set ηi := an20PhysRay e F γ Y i z
  set ηj := an20PhysRay e F γ Y j (storedPoint Y i j z)
  set ri := an20Rate Y ηi
  set rj := an20Rate Y ηj
  set τ := b5b2_hitTime e F γ T Y i j z
  set fi : ℂ → ℂ := fun v => an20ClockInv1 ri ρX (v / ai)
  set fj : ℂ → ℂ := fun v => an20ClockInv1 rj ρX (v / aj)
  have hρX0 : 0 < ρX := by linarith
  have hA := b5b2_physHitTime_eq unique hflow hδ₁R le_rfl e Y i j z hw hw1 h1
  have b1 := (est g F γ ρ₀ R K T hflow).2.2 δ₁ T hδ₁R le_rfl _ _ _ _ _ _ hw hw1 h1
  have hs₁ : s₁ ≠ 0 := by intro h0; have hb := b1.2.1; rw [h0, norm_zero] at hb; norm_num at hb
  have hs₁_inv : ‖s₁⁻¹‖ ≤ 6 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [b1.2.1])
  have hc_ne : c ≠ 0 := by rw [hc]; exact div_ne_zero hai (mul_ne_zero hs₁ haj)
  have hClock_i := hClock1 hρX0 hri.1 hri.2
  have hClock_j := hClock1 hρX0 hrj.1 hrj.2
  have hτ₁_mem : τ₁ ∈ ball (0 : ℂ) ρX := mem_ball_zero_iff.mpr (by linarith [b1.1])
  have hrate : ∀ t ∈ ball (0 : ℂ) ρX, τ₁ + s₁⁻¹ * t ∈ ball (0 : ℂ) ρX → rj t = ri (τ₁ + s₁⁻¹ * t) := by
    intro t ht ht'
    have hray := b5b2_ray_reparam reparam hflow hδ₁R le_rfl hw hw1 hs₁ h1
      ((mem_ball_zero_iff.mp ht).trans_le (hρX_jac.trans hρ_jac_T))
      ((mem_ball_zero_iff.mp ht').trans_le (hρX_jac.trans hρ_jac_T))
    have hray' : ηj t = ηi (τ₁ + s₁⁻¹ * t) := hray
    show Y (.density false) (storedEval Y false (ηj t)) ^ 2 =
      Y (.density false) (storedEval Y false (ηi (τ₁ + s₁⁻¹ * t))) ^ 2
    rw [hray']
  have hrel_on : ∀ v ∈ ball (0 : ℂ) (4 * ‖aj‖ * δ₁),
      fj v ∈ ball (0 : ℂ) (8 * δ₁) ∧ τ₁ + s₁⁻¹ * fj v ∈ ball (0 : ℂ) (ρX / 3) ∧
      fi (τ + c * v) = τ₁ + s₁⁻¹ * fj v := by
    intro v hv
    have hv_div : v / aj ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_div]
      have hvn := mem_ball_zero_iff.mp hv
      have hdiv_lt : ‖v‖ / ‖aj‖ < 4 * δ₁ := (div_lt_iff₀ (norm_pos_iff.mpr haj)).mpr (by linarith)
      linarith
    have hfj_le := b5b2_clockInv_norm_le hClock1 hρX0 hrj.1 hrj.2 hv_div
    have hfj_8 : ‖fj v‖ < 8 * δ₁ := by
      rw [norm_div] at hfj_le
      have hdiv_lt : ‖v‖ / ‖aj‖ < 4 * δ₁ :=
        (div_lt_iff₀ (norm_pos_iff.mpr haj)).mpr (by linarith [mem_ball_zero_iff.mp hv])
      linarith
    have hfj_mem : fj v ∈ ball (0 : ℂ) ρX := mem_ball_zero_iff.mpr (by linarith)
    have hshift_le : ‖τ₁ + s₁⁻¹ * fj v‖ < ρX / 3 := by
      calc ‖τ₁ + s₁⁻¹ * fj v‖ ≤ ‖τ₁‖ + ‖s₁⁻¹ * fj v‖ := norm_add_le _ _
        _ = ‖τ₁‖ + ‖s₁⁻¹‖ * ‖fj v‖ := by rw [norm_mul]
        _ ≤ ‖τ₁‖ + 6 * ‖fj v‖ := by
            have := mul_le_mul_of_nonneg_right hs₁_inv (norm_nonneg (fj v)); linarith
        _ < ρX / 3 := by linarith [b1.1]
    have hshift_mem : τ₁ + s₁⁻¹ * fj v ∈ ball (0 : ℂ) ρX :=
      mem_ball_zero_iff.mpr (by linarith)
    have hclk := b5b2_clock_reparam hClock1 hρX0 hri.1 hri.2 hrj.1 hrj.2 hτ₁_mem hrate hfj_mem hshift_mem
    have hfj_inv : an20Clock1 rj (fj v) = v / aj := (hClock_j.2.2.2.2.1 _ hv_div).2
    rw [hfj_inv] at hclk
    have hca : c = ai * (s₁⁻¹ * aj⁻¹) := by rw [hc, div_eq_mul_inv, mul_inv]
    have harg : (τ + c * v) / ai = an20Clock1 ri (τ₁ + s₁⁻¹ * fj v) := by
      have hτ_eq : τ = ai * an20Clock1 ri τ₁ := by
        show ai * an20Clock1 ri (b5b2_physHitTime e F γ T Y i j z) = _; rw [hA]
      rw [hτ_eq]
      have e1 : ai * an20Clock1 ri τ₁ + c * v = ai * (an20Clock1 ri τ₁ + s₁⁻¹ * (v / aj)) := by
        rw [hca]; ring
      rw [e1, mul_div_cancel_left₀ _ hai]
      linear_combination hclk
    refine ⟨mem_ball_zero_iff.mpr hfj_8, mem_ball_zero_iff.mpr hshift_le, ?_⟩
    show an20ClockInv1 ri ρX ((τ + c * v) / ai) = τ₁ + s₁⁻¹ * fj v
    rw [harg]
    exact (hClock_i.2.2.2.2.2 _ (mem_ball_zero_iff.mpr hshift_le)).2
  -- Derivatives and analyticity of fj, fi at u and τ + c * u
  have hu_div : u / aj ∈ ball (0 : ℂ) (ρX / 2) := by
    rw [mem_ball_zero_iff, norm_div]
    have hdiv_lt : ‖u‖ / ‖aj‖ < 4 * δ₁ :=
      (div_lt_iff₀ (norm_pos_iff.mpr haj)).mpr (by linarith [mem_ball_zero_iff.mp hu])
    linarith
  have hu'_div : (τ + c * u) / ai ∈ ball (0 : ℂ) (ρX / 2) := by
    rw [mem_ball_zero_iff, norm_div]
    have hdiv_lt : ‖τ + c * u‖ / ‖ai‖ < 4 * δ₁ :=
      (div_lt_iff₀ (norm_pos_iff.mpr hai)).mpr (by linarith [mem_ball_zero_iff.mp hu'])
    linarith
  obtain ⟨htj8, hti3, hti_eq⟩ := hrel_on u hu
  set tj := fj u
  set ti := fi (τ + c * u)
  have htj_ρX : tj ∈ ball (0 : ℂ) ρX := mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp htj8])
  have hti_ρX : ti ∈ ball (0 : ℂ) ρX := by rw [hti_eq]; exact mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hti3])
  have htj_jac : tj ∈ ball (0 : ℂ) ρ_jac := ball_subset_ball hρX_jac htj_ρX
  have hti_jac : ti ∈ ball (0 : ℂ) ρ_jac := ball_subset_ball hρX_jac hti_ρX
  have hfj_an : AnalyticAt ℂ fj u :=
    (hClock_j.2.2.2.1 _ hu_div).comp (f := fun v : ℂ => v / aj) (analyticAt_id.div analyticAt_const haj)
  have hfi_an : AnalyticAt ℂ fi (τ + c * u) :=
    (hClock_i.2.2.2.1 _ hu'_div).comp (f := fun v : ℂ => v / ai) (analyticAt_id.div analyticAt_const hai)
  have hfj_d := b5b2_time_hasDeriv hClock1 hρX0 hrj.1 hrj.2 hu_div
  have hfi_d := b5b2_time_hasDeriv hClock1 hρX0 hri.1 hri.2 hu'_div
  have hrj_ne : rj tj ≠ 0 := by
    intro h0; have hb := hrj.2 tj htj_ρX; rw [h0] at hb; norm_num at hb
  have hri_ne : ri ti ≠ 0 := by
    intro h0; have hb := hri.2 ti hti_ρX; rw [h0] at hb; norm_num at hb
  have hdfj_ne : deriv fj u ≠ 0 := by rw [hfj_d.deriv]; exact inv_ne_zero (mul_ne_zero haj hrj_ne)
  have hdfi_ne : deriv fi (τ + c * u) ≠ 0 := by rw [hfi_d.deriv]; exact inv_ne_zero (mul_ne_zero hai hri_ne)
  -- Local relation fj =ᶠ[𝓝 u] s₁ * (fi (τ + c * ·) - τ₁)
  have hrel_ev : fj =ᶠ[𝓝 u] fun s => s₁ * (fi (τ + c * s) - τ₁) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with s hs
    have hEq := (hrel_on s hs).2.2
    rw [hEq, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hs₁, one_mul]
  obtain ⟨hd1, hd2, hd3⟩ := b5b2_iteratedDeriv_affine_comp hfi_an hrel_ev
  -- Physical ray derivative relation: deriv ηj tj = s₁⁻¹ • deriv ηi ti
  have hη_ev : ηj =ᶠ[𝓝 tj] fun t => ηi (τ₁ + s₁⁻¹ * t) := by
    have hVo : IsOpen (ball (0 : ℂ) ρX ∩ {t | τ₁ + s₁⁻¹ * t ∈ ball (0 : ℂ) ρX}) :=
      isOpen_ball.inter (isOpen_ball.preimage (continuous_const.add (continuous_const.mul continuous_id)))
    have hmem : tj ∈ ball (0 : ℂ) ρX ∩ {t | τ₁ + s₁⁻¹ * t ∈ ball (0 : ℂ) ρX} :=
      ⟨htj_ρX, by show τ₁ + s₁⁻¹ * tj ∈ ball (0 : ℂ) ρX; rw [← hti_eq]; exact hti_ρX⟩
    filter_upwards [hVo.mem_nhds hmem] with t ht
    exact b5b2_ray_reparam reparam hflow hδ₁R le_rfl hw hw1 hs₁ h1
      ((mem_ball_zero_iff.mp ht.1).trans_le (hρX_jac.trans hρ_jac_T))
      ((mem_ball_zero_iff.mp ht.2).trans_le (hρX_jac.trans hρ_jac_T))
  have hηi_d : DifferentiableAt ℂ ηi ti := by
    have hxR : ‖hitBase (e i) (storedMoser Y i false z)‖ < R := hw.1.trans_le hδ₁R
    have hkK : ‖canonDir F (e i) (storedMoser Y i false z)‖ < K :=
      hflow.2.2.2.2.2.2.2.1 (e i) _ _ hxR hw.2.1 hw.2.2
    have htiT : ‖ti‖ < T := (mem_ball_zero_iff.mp hti_jac).trans_le hρ_jac_T
    exact (AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => (hitBase (e i) (storedMoser Y i false z),
        canonDir F (e i) (storedMoser Y i false z), s))
      (hflow.2.2.2.2.2.2.2.2.2.1 _ ⟨hxR, hkK, htiT⟩)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
  have hη_deriv : deriv ηj tj = s₁⁻¹ • deriv ηi ti := by
    have haff : HasDerivAt (fun t : ℂ => τ₁ + s₁⁻¹ * t) s₁⁻¹ tj := by
      simpa using ((hasDerivAt_id tj).const_mul s₁⁻¹).const_add τ₁
    have hcomp : HasDerivAt (fun t => ηi (τ₁ + s₁⁻¹ * t)) (s₁⁻¹ • deriv ηi ti) tj := by
      have h1 : HasDerivAt ηi (deriv ηi ti) (τ₁ + s₁⁻¹ * tj) := by
        convert hηi_d.hasDerivAt using 1
        exact hti_eq.symm
      show HasDerivAt (ηi ∘ fun t => τ₁ + s₁⁻¹ * t) (s₁⁻¹ • deriv ηi ti) tj
      exact HasDerivAt.scomp tj h1 haff
    rw [hη_ev.deriv_eq, hcomp.deriv]
  have hη_val : ηj tj = ηi ti := by rw [hti_eq]; exact hη_ev.eq_of_nhds
  -- Physical potential reparametrization via B5a Ricci identity
  have hpot_phys : opticalPotential Mj tj = (s₁⁻¹) ^ 2 * opticalPotential Mi ti := by
    rw [(hMjA tj htj_jac).2.2, (hMiA ti hti_jac).2.2, hη_val, hη_deriv, b5b2_metricPair_smul]
    ring
  -- Two applications of T_5_3_projective_covariance
  have hcov_j := (projCov Mj fj u (hMjA tj htj_jac).1 hfj_an hdfj_ne (hMjA tj htj_jac).2.1).2
  have hcov_i := (projCov Mi fi (τ + c * u) (hMiA ti hti_jac).1 hfi_an hdfi_ne (hMiA ti hti_jac).2.1).2
  have hcov_j' : opticalPotential (Mj ∘ fj) u =
      (deriv fj u) ^ 2 * opticalPotential Mj tj +
      (1 / 2 : ℂ) * (iteratedDeriv 3 fj u / deriv fj u -
        (3 / 2 : ℂ) * (iteratedDeriv 2 fj u / deriv fj u) ^ 2) := by
    have h1 := congrArg ((deriv fj u) ^ 2 * ·) hcov_j
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hdfj_ne), one_mul] at h1
    linear_combination -h1
  have hcov_i' : opticalPotential (Mi ∘ fi) (τ + c * u) =
      (deriv fi (τ + c * u)) ^ 2 * opticalPotential Mi ti +
      (1 / 2 : ℂ) * (iteratedDeriv 3 fi (τ + c * u) / deriv fi (τ + c * u) -
        (3 / 2 : ℂ) * (iteratedDeriv 2 fi (τ + c * u) / deriv fi (τ + c * u)) ^ 2) := by
    have h1 := congrArg ((deriv fi (τ + c * u)) ^ 2 * ·) hcov_i
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hdfi_ne), one_mul] at h1
    linear_combination -h1
  change opticalPotential (Mj ∘ fj) u = c ^ 2 * opticalPotential (Mi ∘ fi) (τ + c * u)
  rw [hcov_j', hcov_i', hpot_phys, hd1, hd2, hd3]
  field_simp [hs₁, hc_ne, hdfi_ne]

/-! ### Part 3: Pointwise off-shell `IsStoredRayGeometry` -/

private theorem b5b2_hitSpeed_eq (unique : T_4_2_hit_unique) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    (e : K5Chart ≃ Bool × Bool) (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (i j : K5Chart) {w : P9Pt} (hw : w ∈ canonChart r (e i)) (hw' : φ i j w ∈ canonChart r (e j))
    {s τ : ℂ} (hit : canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ) :
    hitSpeed F γ Tm e φ i j w = s := by
  have hex : ∃ s' : ℂ, ∃ τ' : ℂ, canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w)
      (e j) (φ i j w) s' τ' := ⟨s, τ, hit⟩
  obtain ⟨τ₀, hτ₀⟩ := Classical.epsilon_spec hex
  exact (unique g F γ ρ₀ R K T r Tm hflow hr hTm (e i) (e j) _ _ _ _ s τ₀ τ hw hw' hw' hτ₀ hit).2.1

private theorem b5b2_stored_ray_geometry_pointwise
    (reparam : T_4_2_flow_reparam) (compose : T_4_2_hit_compose) (est : T_4_2_hit_estimates)
    (unique : T_4_2_hit_unique) (eqPot : T_5_3_optical_fundamental_eq_on_same_potential)
    (projCov : T_5_3_projective_covariance) (hClock1 : T_6_2_an20_clock1)
    {P : GenerationPresentation} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η m ρ ρX ρ_jac : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (hchoice : IsHitTransition F γ T_hit R_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart))
    (hδ₁ : 0 < δ₁) (hm : 0 < m) (hρ_eq : ρ = 200 * δ₁) (hρX_eq : ρX = 600 * δ₁)
    (hρX_jac : ρX ≤ ρ_jac) (hρ_jac_T : ρ_jac ≤ T_hit) (hδ₁R : δ₁ ≤ R_hit)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (Y_base : StoredRayTuple ℂ)
    (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ)
    (Fu : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ)
    (hτ_def : τ = an49HypHitTime P.physicalChart F γ ρ Y_base)
    (hcu_def : ∀ i j z, cu i j z = if h : Y_base (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)
    (M_jac : K5Chart → P9Pt → ℂ → Fin 2 → Fin 2 → ℂ)
    (hM_phys : ∀ i, ∀ w ∈ launchPhysicalTube δ₁ R₁, ∀ t ∈ ball (0 : ℂ) ρ_jac,
      AnalyticAt ℂ (M_jac i w) t ∧ (matDeriv 1 (M_jac i w) t).det ≠ 0 ∧
      opticalPotential (M_jac i w) t = (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
        (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w) t)))
        (deriv (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w)) t)
        (deriv (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w)) t))
    (hFund_i : ∀ i, ∀ z ∈ k5Tube δ Rd,
      IsOpticalFundamentalOn (ball (0 : ℂ) (4 * ‖an20ChartUnit Y_base i z‖ * δ₁))
        (opticalPotential (fun u => M_jac i (storedMoser Y_base i false z)
          (an20ClockInv1 (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z)) ρX
            (u / an20ChartUnit Y_base i z))))
        (Fu i (false, false) z) ∧
      ∀ j u, Fu i j z u = Fu i (false, false) z u)
    (hRate_i : ∀ i, ∀ z ∈ k5Tube δ Rd,
      DifferentiableOn ℂ (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z)) (ball (0 : ℂ) ρX) ∧
      ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z) t - 1‖ ≤ 1 / 2)
    (hThk : ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser Y_base i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base (.moserMultiplier i false) z ≠ 0 ∧
      Y_base (.moserMultiplier i false) z * Y_base (.moserMultiplier i true) z = 1)
    (hOv : ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
      Y_base (.multiplier i j false) z ≠ 0 ∧
      Y_base (.multiplier i j false) z * Y_base (.multiplier i j true) z = 1 ∧
      storedMoser Y_base j false (storedPoint Y_base i j z) =
        hitTransition F γ T_hit R_hit P.physicalChart i j (storedMoser Y_base i false z))
    (hAtlas : IsHoloAtlas 5 (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
      (launchConjugateOverlap (an17Optics Y_base X τ Fu cu) (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
        (fun i j => hitOverlap F γ T_hit R_hit (P.physicalChart i) (P.physicalChart j))
        (hitTransition F γ T_hit R_hit P.physicalChart))
      (launchConjugateTransition (an17Optics Y_base X τ Fu cu)
        (hitTransition F γ T_hit R_hit P.physicalChart)))
    (hOsub : ∀ i j, launchConjugateOverlap (an17Optics Y_base X τ Fu cu)
      (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
      (fun i j => hitOverlap F γ T_hit R_hit (P.physicalChart i) (P.physicalChart j))
      (hitTransition F γ T_hit R_hit P.physicalChart) i j ⊆ launchOverlapCore δ Rd η i j)
    (hOeq : ∀ i j, ∀ z ∈ launchConjugateOverlap (an17Optics Y_base X τ Fu cu)
      (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
      (fun i j => hitOverlap F γ T_hit R_hit (P.physicalChart i) (P.physicalChart j))
      (hitTransition F γ T_hit R_hit P.physicalChart) i j,
      launchConjugateTransition (an17Optics Y_base X τ Fu cu)
        (hitTransition F γ T_hit R_hit P.physicalChart) i j z =
        storedPoint (an17Optics Y_base X τ Fu cu) i j z ∧
      an49NormalizedMultiplier (an17Optics Y_base X τ Fu cu)
        (hitTransition F γ T_hit R_hit P.physicalChart)
        (hitContactScale F γ T_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart)) i j z =
        (an17Optics Y_base X τ Fu cu) (.multiplier i j false) z)
    (hOptDiff : ∀ i j a' b', DifferentiableOn ℂ
      (fun z => storedOptical (an17Optics Y_base X τ Fu cu) i j false z a' b')
      (launchConjugateOverlap (an17Optics Y_base X τ Fu cu) (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
        (fun i j => hitOverlap F γ T_hit R_hit (P.physicalChart i) (P.physicalChart j))
        (hitTransition F γ T_hit R_hit P.physicalChart) i j))
    (Qout : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
    let Y := an17Optics Y_base X τ Fu cu
    let O₀ := fun i j => hitOverlap F γ T_hit R_hit (P.physicalChart i) (P.physicalChart j)
    let φ₀ := hitTransition F γ T_hit R_hit P.physicalChart
    let c₀ := hitContactScale F γ T_hit P.physicalChart φ₀
    let normalized : RayTuple K5Chart :=
      (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀,
        launchConjugateTransition Y φ₀, fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier Y φ₀ c₀, Qout,
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
    IsStoredRayGeometry D Y normalized := by
  intro D Y O₀ φ₀ c₀ normalized
  set O := launchConjugateOverlap Y D.chart O₀ φ₀
  set φ := launchConjugateTransition Y φ₀
  set c := an49NormalizedMultiplier Y φ₀ c₀
  have hY_moser : ∀ i inv z, storedMoser Y i inv z = storedMoser Y_base i inv z := fun _ _ _ => rfl
  have hY_pt : ∀ i j z, storedPoint Y i j z = storedPoint Y_base i j z := fun _ _ _ => rfl
  have hY_mult : ∀ i j inv z, Y (.multiplier i j inv) z = Y_base (.multiplier i j inv) z := fun _ _ _ _ => rfl
  have hY_mm : ∀ i inv z, Y (.moserMultiplier i inv) z = Y_base (.moserMultiplier i inv) z := fun _ _ _ => rfl
  have hφS : ∀ i j, ∀ z ∈ O i j, φ i j z = storedPoint Y_base i j z := fun i j z hz => (hOeq i j z hz).1
  have hMemb : ∀ i, ∀ z ∈ D.chart i, storedMoser Y_base i false z ∈ canonChart δ₁ (P.physicalChart i) :=
    fun i z hz => hcanon _ (hThk i z (self_subset_thickening hm _ hz)).1
  have hunit : ∀ i, ∀ z ∈ D.chart i, an20ChartUnit Y_base i z ≠ 0 :=
    fun i z hz => mul_ne_zero (b5b2_sign_ne i) (hThk i z (self_subset_thickening hm _ hz)).2.1
  have hHit : ∀ i j, ∀ z ∈ O i j, ∃ s t : ℂ,
      canonHitAt F γ T_hit (hitBase (P.physicalChart i) (storedMoser Y_base i false z))
        (canonDir F (P.physicalChart i) (storedMoser Y_base i false z)) (P.physicalChart j)
        (storedMoser Y_base j false (storedPoint Y_base i j z)) s t := by
    intro i j z hz
    have hmem0 : storedMoser Y_base i false z ∈ O₀ i j := hz.2.1
    obtain ⟨-, s, t, hhit, -⟩ := hchoice i j (storedMoser Y_base i false z) hmem0
    have hcore : z ∈ thickening m (launchOverlapCore δ Rd η i j) :=
      self_subset_thickening hm _ (hOsub i j hz)
    rw [← (hOv i j z hcore).2.2] at hhit
    exact ⟨s, t, hhit⟩
  have hρT : ρ ≤ T_hit := by linarith
  have hρr : 5 / 4 * δ₁ ≤ ρ := by linarith
  have hτ_eq : ∀ i j, ∀ z ∈ O i j, τ i j z = b5b2_hitTime P.physicalChart F γ T_hit Y_base i j z := by
    rw [hτ_def]
    exact b5b2_hypHitTime_eq_on est hflow hδ₁R le_rfl hρT hρr P.physicalChart Y_base hAtlas hφS hMemb hHit
  have hcu_eq : ∀ i j, ∀ z ∈ O i j, (cu i j z : ℂ) = c i j z := by
    intro i j z hz
    have hcore : z ∈ thickening m (launchOverlapCore δ Rd η i j) :=
      self_subset_thickening hm _ (hOsub i j hz)
    have hne : Y_base (.multiplier i j false) z ≠ 0 := (hOv i j z hcore).1
    simp only [hcu_def, hne, ↓reduceDIte, Units.val_mk0]
    exact (hOeq i j z hz).2.symm
  have hc_formula : ∀ i j, ∀ z ∈ O i j, ∀ s t : ℂ,
      canonHitAt F γ T_hit (hitBase (P.physicalChart i) (storedMoser Y_base i false z))
        (canonDir F (P.physicalChart i) (storedMoser Y_base i false z)) (P.physicalChart j)
        (storedMoser Y_base j false (storedPoint Y_base i j z)) s t →
      c i j z = an20ChartUnit Y_base i z / (s * an20ChartUnit Y_base j (storedPoint Y_base i j z)) := by
    intro i j z hz s t hhit
    have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
    have hzj : storedPoint Y_base i j z ∈ D.chart j := by
      rw [← hφS i j z hz]; exact (hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hz)
    have hcore : z ∈ thickening m (launchOverlapCore δ Rd η i j) :=
      self_subset_thickening hm _ (hOsub i j hz)
    have hφ0_eq : φ₀ i j (storedMoser Y_base i false z) =
        storedMoser Y_base j false (storedPoint Y_base i j z) := (hOv i j z hcore).2.2.symm
    have hhit' : canonHitAt F γ T_hit (hitBase (P.physicalChart i) (storedMoser Y_base i false z))
        (canonDir F (P.physicalChart i) (storedMoser Y_base i false z)) (P.physicalChart j)
        (φ₀ i j (storedMoser Y_base i false z)) s t := by rw [hφ0_eq]; exact hhit
    have hspd : hitSpeed F γ T_hit P.physicalChart φ₀ i j (storedMoser Y_base i false z) = s :=
      b5b2_hitSpeed_eq unique hflow hδ₁R le_rfl P.physicalChart φ₀ i j (hMemb i z hzi)
        (by rw [hφ0_eq]; exact hMemb j _ hzj) hhit'
    have hμj_inv : Y_base (.moserMultiplier j true) (storedPoint Y_base i j z) =
        (Y_base (.moserMultiplier j false) (storedPoint Y_base i j z))⁻¹ :=
      eq_inv_of_mul_eq_one_right (hThk j _ (self_subset_thickening hm _ hzj)).2.2
    have hsi : generationHilbertFrameSign i ≠ 0 := b5b2_sign_ne i
    have hsj : generationHilbertFrameSign j ≠ 0 := b5b2_sign_ne j
    have hsi2 : generationHilbertFrameSign i ^ 2 = 1 := b5b2_sign_sq i
    have hsj2 : generationHilbertFrameSign j ^ 2 = 1 := b5b2_sign_sq j
    have hs_ne : s ≠ 0 := by
      intro h0
      have hb := ((est g F γ ρ₀ R_hit 5 T_hit hflow).2.2 δ₁ T_hit hδ₁R le_rfl _ _ _ _ _ _
        (hMemb i z hzi) (hMemb j _ hzj) hhit).2.1
      rw [h0, norm_zero] at hb; norm_num at hb
    have hμj_ne : Y_base (.moserMultiplier j false) (storedPoint Y_base i j z) ≠ 0 :=
      (hThk j _ (self_subset_thickening hm _ hzj)).2.1
    change (generationHilbertFrameSign j / generationHilbertFrameSign i) *
      (hitSpeed F γ T_hit P.physicalChart φ₀ i j (storedMoser Y_base i false z))⁻¹ *
      Y_base (.moserMultiplier i false) z *
      Y_base (.moserMultiplier j true) (φ i j z) = _
    rw [hφS i j z hz, hspd, hμj_inv]
    simp only [an20ChartUnit, an20Unit]
    field_simp [hsi, hsj, hs_ne, hμj_ne]
    linear_combination Y_base (.moserMultiplier i false) z * (hsj2 - hsi2)
  -- Optical bundle via b5b2_opticalBundle
  let Rd_ball : K5Chart → P9Pt → Set ℂ :=
    fun i z => ball (0 : ℂ) (4 * ‖an20ChartUnit Y_base i z‖ * δ₁)
  let κ_fn : K5Chart → P9Pt → ℂ → ℂ := fun i z =>
    opticalPotential (fun u => M_jac i (storedMoser Y_base i false z)
      (an20ClockInv1 (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z)) ρX
        (u / an20ChartUnit Y_base i z)))
  let F_fn : K5Chart → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun i z => Fu i (false, false) z
  have hτ_in : ∀ i j, ∀ z ∈ O i j,
      b5b2_hitTime P.physicalChart F γ T_hit Y_base i j z ∈ Rd_ball i z := by
    intro i j z hz
    have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
    have hzj : storedPoint Y_base i j z ∈ D.chart j := by
      rw [← hφS i j z hz]; exact (hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hz)
    obtain ⟨s, t, hhit⟩ := hHit i j z hz
    have ht_eq := b5b2_physHitTime_eq unique hflow hδ₁R le_rfl P.physicalChart Y_base i j z
      (hMemb i z hzi) (hMemb j _ hzj) hhit
    have b1 := (est g F γ ρ₀ R_hit 5 T_hit hflow).2.2 δ₁ T_hit hδ₁R le_rfl _ _ _ _ _ _
      (hMemb i z hzi) (hMemb j _ hzj) hhit
    have ht_mem : t ∈ ball (0 : ℂ) ρX := mem_ball_zero_iff.mpr (by linarith [b1.1])
    have hclk := (hClock1 (by linarith) (hRate_i i z hzi).1 (hRate_i i z hzi).2).2.2.1 t ht_mem
    show an20ChartUnit Y_base i z *
      an20Clock1 (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z))
        (b5b2_physHitTime P.physicalChart F γ T_hit Y_base i j z) ∈
      ball (0 : ℂ) (4 * ‖an20ChartUnit Y_base i z‖ * δ₁)
    rw [ht_eq, mem_ball_zero_iff, norm_mul]
    have ha_pos : 0 < ‖an20ChartUnit Y_base i z‖ := norm_pos_iff.mpr (hunit i z hzi)
    nlinarith [b1.1, hclk]
  have hs_ne : ∀ i j, ∀ z ∈ O i j, ∀ s t : ℂ,
      canonHitAt F γ T_hit (hitBase (P.physicalChart i) (storedMoser Y_base i false z))
        (canonDir F (P.physicalChart i) (storedMoser Y_base i false z)) (P.physicalChart j)
        (storedMoser Y_base j false (storedPoint Y_base i j z)) s t → s ≠ 0 := by
    intro i j z hz s t h h0
    have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
    have hzj : storedPoint Y_base i j z ∈ D.chart j := by
      rw [← hφS i j z hz]; exact (hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hz)
    have hb := ((est g F γ ρ₀ R_hit 5 T_hit hflow).2.2 δ₁ T_hit hδ₁R le_rfl _ _ _ _ _ _
      (hMemb i z hzi) (hMemb j _ hzj) h).2.1
    rw [h0, norm_zero] at hb; norm_num at hb
  have hsp3 : ∀ i j l, ∀ z ∈ O i j, φ i j z ∈ O j l →
      z ∈ O i l ∧ storedPoint Y_base i j z ∈ O j l ∧
      storedPoint Y_base j l (storedPoint Y_base i j z) = storedPoint Y_base i l z := by
    intro i j l z hz hφ
    obtain ⟨hil, hco⟩ := hAtlas.2.2.2.2.2.2.1 i j l z hz hφ
    have e1 := hφS i j z hz
    rw [e1] at hφ hco
    rw [← hφS j l _ hφ, hco, hφS i l z hil]
    exact ⟨hil, hφ, rfl⟩
  have hOptEq : ∀ i j, ∀ z ∈ O i j,
      storedOptical Y i j false z = b5b2_diag (c i j z) * F_fn i z (b5b2_hitTime P.physicalChart F γ T_hit Y_base i j z) := by
    intro i j z hz
    have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
    ext a' b'
    show (!![(1 : ℂ), 0; 0, (cu i j z : ℂ)] * Fu i j z (τ i j z)) a' b' =
      (b5b2_diag (c i j z) * Fu i (false, false) z (b5b2_hitTime P.physicalChart F γ T_hit Y_base i j z)) a' b'
    rw [hcu_eq i j z hz, hτ_eq i j z hz, (hFund_i i z hzi).2 j]; rfl
  have hd_bun : ∀ i j a' b', DifferentiableOn ℂ
      (fun z => (b5b2_diag (c i j z) * F_fn i z (b5b2_hitTime P.physicalChart F γ T_hit Y_base i j z)) a' b')
      (O i j) := by
    intro i j a' b'
    exact (hOptDiff i j a' b').congr fun z hz => congrFun (congrFun (hOptEq i j z hz).symm a') b'
  obtain ⟨hBun0, hRev0⟩ := b5b2_opticalBundle eqPot hAtlas Rd_ball κ_fn F_fn
    (fun i j z => b5b2_hitTime P.physicalChart F γ T_hit Y_base i j z) c
    (fun i z hz => ⟨(hFund_i i z hz).1, convex_ball _ _⟩)
    hτ_in
    (fun i j z hz => by
      obtain ⟨s, t, h⟩ := hHit i j z hz
      rw [hc_formula i j z hz s t h]
      have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
      have hzj : storedPoint Y_base i j z ∈ D.chart j := by
        rw [← hφS i j z hz]; exact (hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hz)
      exact div_ne_zero (hunit i z hzi) (mul_ne_zero (hs_ne i j z hz s t h) (hunit j _ hzj)))
    (fun i z hz => by
      have hzO : z ∈ O i i := by rw [(hAtlas.2.2.1 i).1]; exact hz
      have hsp : storedPoint Y_base i i z = z := (hφS i i z hzO).symm.trans ((hAtlas.2.2.1 i).2 z hz)
      have hw := hMemb i z hz
      refine ⟨b5b2_hitTime_self unique hflow hδ₁R le_rfl (by linarith) P.physicalChart Y_base i z hw
        (by rw [hsp]), ?_⟩
      obtain ⟨s, t, h⟩ := hHit i i z hzO
      have hcv := hc_formula i i z hzO s t h
      rw [hsp] at h hcv
      have h1 := b5b2_selfHit (Tm := T_hit) hflow hδ₁R (by linarith) hw
      have hs1 : s = 1 :=
        (unique g F γ ρ₀ R_hit 5 T_hit δ₁ T_hit hflow hδ₁R le_rfl (P.physicalChart i) (P.physicalChart i)
          _ _ _ s 1 t 0 hw hw hw h h1).2.1
      rw [hcv, hs1, one_mul, div_self (hunit i z hz)])
    (fun i j l z hz hφ => by
      obtain ⟨hil, hspO, hco⟩ := hsp3 i j l z hz hφ
      obtain ⟨s₁, τ₁, h1⟩ := hHit i j z hz
      obtain ⟨s₂, τ₂, h2⟩ := hHit j l _ hspO
      have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
      have hzj : storedPoint Y_base i j z ∈ D.chart j := (hAtlas.2.1 j l).2 hspO
      have hzl : storedPoint Y_base i l z ∈ D.chart l := by
        rw [← hφS i l z hil]; exact (hAtlas.2.1 l i).2 (hAtlas.2.2.2.2.1 i l hil)
      have hφM : storedMoser Y_base l false (storedPoint Y_base j l (storedPoint Y_base i j z)) =
          storedMoser Y_base l false (storedPoint Y_base i l z) := by rw [hco]
      have hri := hRate_i i z hzi
      have hrj := hRate_i j _ hzj
      have h4_le : 4 * δ₁ ≤ ρX := by linarith
      rw [hφS i j z hz]
      exact b5b2_hitTime_cocycle hClock1 est unique compose reparam hflow hδ₁ hδ₁R
        (by linarith) le_rfl (by linarith) P.physicalChart Y_base i j l z
        (hMemb i z hzi) (hMemb j _ hzj) (hMemb l _ hzl) hφM h1 h2
        (hri.1.mono (ball_subset_ball h4_le)) (fun t ht => hri.2 t (ball_subset_ball h4_le ht))
        (hrj.1.mono (ball_subset_ball h4_le)) (fun t ht => hrj.2 t (ball_subset_ball h4_le ht))
        (hunit j _ hzj) (hc_formula i j z hz s₁ τ₁ h1))
    (fun i j l z hz hφ => by
      obtain ⟨hil, hspO, hco⟩ := hsp3 i j l z hz hφ
      obtain ⟨s₁, τ₁, h1⟩ := hHit i j z hz
      obtain ⟨s₂, τ₂, h2⟩ := hHit j l _ hspO
      have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
      have hzj : storedPoint Y_base i j z ∈ D.chart j := (hAtlas.2.1 j l).2 hspO
      have hzl : storedPoint Y_base i l z ∈ D.chart l := by
        rw [← hφS i l z hil]; exact (hAtlas.2.1 l i).2 (hAtlas.2.2.2.2.1 i l hil)
      have hφM : storedMoser Y_base l false (storedPoint Y_base j l (storedPoint Y_base i j z)) =
          storedMoser Y_base l false (storedPoint Y_base i l z) := by rw [hco]
      have h12 := (b5b2_physHitTime_compose unique compose hflow hδ₁ hδ₁R (by linarith) le_rfl
        P.physicalChart Y_base i j l z (hMemb i z hzi) (hMemb j _ hzj) (hMemb l _ hzl) hφM h1 h2).1
      have hs₁ := hs_ne i j z hz s₁ τ₁ h1
      have hs₂ := hs_ne j l _ hspO s₂ τ₂ h2
      have haj := hunit j _ hzj
      have hal := hunit l _ hzl
      have c1 := hc_formula i j z hz s₁ τ₁ h1
      have c2 := hc_formula j l _ hspO s₂ τ₂ h2
      have c3 := hc_formula i l z hil (s₁ * s₂) _ h12
      rw [hco] at c2
      rw [hφS i j z hz, c1, c2, c3]
      field_simp)
    (fun i j z hz u hu hu' => by
      rw [hφS i j z hz] at hu ⊢
      obtain ⟨s₁, τ₁, h1⟩ := hHit i j z hz
      have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
      have hzj : storedPoint Y_base i j z ∈ D.chart j := by
        rw [← hφS i j z hz]; exact (hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hz)
      have hwi := (hThk i z (self_subset_thickening hm _ hzi)).1
      have hwj := (hThk j _ (self_subset_thickening hm _ hzj)).1
      exact b5b2_potential_reparam_offshell hClock1 est unique reparam projCov hflow
        hδ₁ hδ₁R hρX_eq hρX_jac hρ_jac_T P.physicalChart Y_base i j z
        (hMemb i z hzi) (hMemb j _ hzj) h1 (hunit i z hzi) (hunit j _ hzj)
        (hc_formula i j z hz s₁ τ₁ h1)
        (M_jac i (storedMoser Y_base i false z))
        (M_jac j (storedMoser Y_base j false (storedPoint Y_base i j z)))
        (hM_phys i _ hwi) (hM_phys j _ hwj)
        (hRate_i i z hzi) (hRate_i j _ hzj) hu hu')
    hd_bun
  -- Transfer bundle & inverse identities to storedOptical Y
  have hBun : IsHoloBundle D.chart O φ 2 (fun i j => storedOptical Y i j false) := by
    refine ⟨hOptDiff, ?_, ?_⟩
    · intro i z hz
      have hzO : z ∈ O i i := by rw [(hAtlas.2.2.1 i).1]; exact hz
      dsimp only; rw [hOptEq i i z hzO]
      exact hBun0.2.1 i z hz
    · intro i j l z hz hφz
      have hzl : z ∈ O i l := (hAtlas.2.2.2.2.2.2.1 i j l z hz hφz).1
      dsimp only; rw [hOptEq j l _ hφz, hOptEq i j z hz, hOptEq i l z hzl]
      exact hBun0.2.2 i j l z hz hφz
  refine ⟨rfl,
    fun i j q z hz => ⟨hOsub i j hz, hOsub i j hz⟩,
    fun i j z hz => hOsub i j hz,
    fun i j inv z hz => hOsub i j hz,
    fun i j inv b c' z hz => hOsub i j hz,
    fun i q z hz => hz,
    fun i j z hz t ht s => ⟨hOsub i j hz, ht⟩,
    hAtlas, hBun, ?_⟩
  intro i j z hz
  have hcore : z ∈ thickening m (launchOverlapCore δ Rd η i j) :=
    self_subset_thickening hm _ (hOsub i j hz)
  have hφz : φ i j z ∈ O j i := hAtlas.2.2.2.2.1 i j hz
  have hzi : z ∈ D.chart i := (hAtlas.2.1 i j).2 hz
  have hdetF : (F_fn i z (b5b2_hitTime P.physicalChart F γ T_hit Y_base i j z)).det = 1 :=
    b5b2_fundamental_det (hFund_i i z hzi).1 (convex_ball _ _).isPreconnected (hτ_in i j z hz)
  refine ⟨(hOeq i j z hz).1, (hOeq i j z hz).2, (hOv i j z hcore).2.1, rfl, ?_, ?_⟩
  · show (storedOptical Y i j false z)⁻¹ = storedOptical Y j i false (φ i j z)
    rw [hOptEq i j z hz, hOptEq j i _ hφz]
    exact hRev0 i j z hz
  · rw [hOptEq i j z hz, Matrix.det_mul, b5b2_diag_det, hdetF, mul_one]

/-! ### Part 4: W-free family analyticity machinery (Tc = 0 + open ε-ball) -/

private theorem b5b2_root_analytic (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (G : E × ℂ → ℂ) (g : E → ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G (Ω ×ˢ ball (0 : ℂ) ρ))
    (hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => G (q, s)) (g q t) t)
    (hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖g q t - 1‖ ≤ 1 / 2)
    (h0 : ∀ q ∈ Ω, ‖G (q, 0)‖ < ρ / 2)
    (τ₀ : E → ℂ) (hτ : ∀ q ∈ Ω, τ₀ q ∈ ball (0 : ℂ) ρ ∧ G (q, τ₀ q) = 0) :
    AnalyticOnNhd ℂ τ₀ Ω := by
  have hz : ∀ q ∈ Ω, (q, (0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ := fun q hq => ⟨hq, mem_ball_self hρ⟩
  have hG0 : AnalyticOnNhd ℂ (fun q => G (q, 0)) Ω := fun q hq =>
    AnalyticAt.comp (g := G) (f := fun q : E => (q, (0 : ℂ))) (hG _ (hz q hq))
      (analyticAt_id.prod analyticAt_const)
  have hu : AnalyticOnNhd ℂ (fun x : E × ℂ => G x - G (x.1, 0)) (Ω ×ˢ ball (0 : ℂ) ρ) := fun x hx =>
    (hG x hx).sub (AnalyticAt.comp (g := fun q => G (q, 0)) (f := fun x : E × ℂ => x.1)
      (hG0 _ hx.1) analyticAt_fst)
  obtain ⟨T, hTa, _, hTu, _, _⟩ := hClockFam.1 hΩ hρ (fun x : E × ℂ => G x - G (x.1, 0)) g
    hu (fun _ _ => sub_self _)
    (fun q hq t ht => (hd q hq t ht).sub_const (G (q, 0))) hb
  have heq : ∀ q ∈ Ω, τ₀ q = T (q, -G (q, 0)) := by
    intro q hq
    have hw : -G (q, 0) ∈ ball (0 : ℂ) (ρ / 2) := by rw [mem_ball_zero_iff, norm_neg]; exact h0 q hq
    refine hTu q hq _ hw (τ₀ q) (hτ q hq).1 ?_
    show G (q, τ₀ q) - G (q, 0) = -G (q, 0)
    rw [(hτ q hq).2, zero_sub]
  intro q hq
  have hmem : (q, -G (q, 0)) ∈ Ω ×ˢ ball (0 : ℂ) (ρ / 2) :=
    ⟨hq, by rw [mem_ball_zero_iff, norm_neg]; exact h0 q hq⟩
  have hcomp : AnalyticAt ℂ (fun q : E => T (q, -G (q, 0))) q :=
    AnalyticAt.comp (g := T) (f := fun q : E => (q, -G (q, 0))) (hTa _ hmem)
      (analyticAt_id.prod (hG0 q hq).neg)
  refine hcomp.congr ?_
  filter_upwards [hΩ.mem_nhds hq] with q' hq'
  exact (heq q' hq').symm

private theorem b5b2_root_exists_unique (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (G : E × ℂ → ℂ)
    (g : E → ℂ → ℂ) (hG : AnalyticOnNhd ℂ G (Ω ×ˢ ball (0 : ℂ) ρ))
    (hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => G (q, s)) (g q t) t)
    (hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖g q t - 1‖ ≤ 1 / 2)
    (h0 : ∀ q ∈ Ω, ‖G (q, 0)‖ < ρ / 2) (q : E) (hq : q ∈ Ω) :
    (∃ s ∈ ball (0 : ℂ) ρ, G (q, s) = 0) ∧
      ∀ e ∈ ball (0 : ℂ) ρ, ∀ t ∈ ball (0 : ℂ) ρ, G (q, e) = 0 → G (q, t) = 0 → e = t := by
  have hz : ∀ q ∈ Ω, (q, (0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ := fun q hq => ⟨hq, mem_ball_self hρ⟩
  have hG0 : AnalyticOnNhd ℂ (fun q => G (q, 0)) Ω := fun q hq =>
    AnalyticAt.comp (g := G) (f := fun q : E => (q, (0 : ℂ))) (hG _ (hz q hq))
      (analyticAt_id.prod analyticAt_const)
  have hu : AnalyticOnNhd ℂ (fun x : E × ℂ => G x - G (x.1, 0)) (Ω ×ˢ ball (0 : ℂ) ρ) := fun x hx =>
    (hG x hx).sub (AnalyticAt.comp (g := fun q => G (q, 0)) (f := fun x : E × ℂ => x.1)
      (hG0 _ hx.1) analyticAt_fst)
  obtain ⟨T, _, hT1, _, _, low⟩ := hClockFam.1 hΩ hρ
    (fun x : E × ℂ => G x - G (x.1, 0)) g hu (fun _ _ => sub_self _)
    (fun q hq t ht => (hd q hq t ht).sub_const (G (q, 0))) hb
  refine ⟨?_, ?_⟩
  · have hw : -G (q, 0) ∈ ball (0 : ℂ) (ρ / 2) := by rw [mem_ball_zero_iff, norm_neg]; exact h0 q hq
    obtain ⟨hTb, hTe⟩ := hT1 q hq _ hw
    have hTe' : G (q, T (q, -G (q, 0))) - G (q, 0) = -G (q, 0) := hTe
    exact ⟨_, hTb, by simpa using congrArg (· + G (q, 0)) hTe'⟩
  · intro e he t ht hGe hGt
    have hl := low q hq e he t ht
    rw [hGe, hGt] at hl
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hl))

private theorem b5b2_hypHitTime_family (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ ρc : ℝ} (hρ : 0 < ρ) (hρc : ρ ≤ ρc)
    (γ : E → Point → Point → ℂ → Point) (x k : E → Point) (ν : Index)
    (hγ : AnalyticOnNhd ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν) (Ω ×ˢ ball (0 : ℂ) ρ))
    (hk : AnalyticOnNhd ℂ (fun q => k q ν) Ω)
    (hkb : ∀ q ∈ Ω, 1 / 50 < ‖k q ν‖)
    (hder : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => γ q (x q) (k q) s ν) t - k q ν‖ ≤ 1 / 100)
    (hx0 : ∀ q ∈ Ω, ‖γ q (x q) (k q) 0 ν‖ < ρ / 100)
    (h : E × ℂ → ℂ) (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρc))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρc, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (u : E → ℂ) (hu : AnalyticOnNhd ℂ u Ω) :
    AnalyticOnNhd ℂ (fun q => u q * an20Clock1 (fun t => h (q, t))
      (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0)) Ω ∧
    ∀ q ∈ Ω, Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0) ∈
      ball (0 : ℂ) ρ := by
  have hkne : ∀ q ∈ Ω, k q ν ≠ 0 := by
    intro q hq h0; have h1 := hkb q hq; rw [h0, norm_zero] at h1; norm_num at h1
  let G : E × ℂ → ℂ := fun v => γ v.1 (x v.1) (k v.1) v.2 ν / k v.1 ν
  let g : E → ℂ → ℂ := fun q t => deriv (fun s => γ q (x q) (k q) s ν) t / k q ν
  have hG : AnalyticOnNhd ℂ G (Ω ×ˢ ball (0 : ℂ) ρ) := fun v hv =>
    (hγ v hv).div (AnalyticAt.comp (g := fun q => k q ν) (f := Prod.fst) (hk _ hv.1) analyticAt_fst)
      (hkne _ hv.1)
  have hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => G (q, s)) (g q t) t := by
    intro q hq t ht
    have hdiff : DifferentiableAt ℂ (fun s => γ q (x q) (k q) s ν) t :=
      ((hγ (q, t) ⟨hq, ht⟩).comp (f := fun s : ℂ => (q, s))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    exact hdiff.hasDerivAt.div_const (k q ν)
  have hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖g q t - 1‖ ≤ 1 / 2 := by
    intro q hq t ht
    have hk0 := hkne q hq
    rw [show g q t - 1 = (deriv (fun s => γ q (x q) (k q) s ν) t - k q ν) / k q ν from
      div_sub_one hk0, norm_div, div_le_iff₀ (norm_pos_iff.mpr hk0)]
    linarith [hder q hq t ht, hkb q hq]
  have h0 : ∀ q ∈ Ω, ‖G (q, 0)‖ < ρ / 2 := by
    intro q hq
    have hk0 := hkne q hq
    rw [show G (q, 0) = γ q (x q) (k q) 0 ν / k q ν from rfl, norm_div,
      div_lt_iff₀ (norm_pos_iff.mpr hk0)]
    nlinarith [hx0 q hq, hkb q hq, mul_pos hρ (sub_pos.mpr (hkb q hq))]
  let τ₀ : E → ℂ := fun q => Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0
  have hroot : ∀ q ∈ Ω, τ₀ q ∈ ball (0 : ℂ) ρ ∧ G (q, τ₀ q) = 0 := by
    intro q hq
    obtain ⟨⟨s, hs, hGs⟩, -⟩ := b5b2_root_exists_unique hClockFam hΩ hρ G g hG hd hb h0 q hq
    have hs0 : γ q (x q) (k q) s ν = 0 := (div_eq_zero_iff.mp hGs).resolve_right (hkne q hq)
    obtain ⟨he1, he2⟩ := Classical.epsilon_spec (⟨s, hs, hs0⟩ : ∃ s, s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0)
    exact ⟨he1, by show γ q (x q) (k q) (τ₀ q) ν / k q ν = 0; rw [he2, zero_div]⟩
  have hτa : AnalyticOnNhd ℂ τ₀ Ω := b5b2_root_analytic hClockFam hΩ hρ G g hG hd hb h0 τ₀ hroot
  have hc := (hClockFam.2 hΩ (lt_of_lt_of_le hρ hρc) h hh hhb).1
  refine ⟨fun q hq => ?_, fun q hq => (hroot q hq).1⟩
  have hcomp : AnalyticAt ℂ (fun q : E => an18Clock h (q, τ₀ q)) q :=
    AnalyticAt.comp (g := an18Clock h) (f := fun q : E => (q, τ₀ q))
      (hc _ ⟨hq, ball_subset_ball hρc (hroot q hq).1⟩) (analyticAt_id.prod (hτa q hq))
  exact (hu q hq).mul hcomp

private theorem b5b2_mul_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (A B : E → Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ b c, AnalyticOnNhd ℂ (fun q => A q b c) Ω)
    (hB : ∀ b c, AnalyticOnNhd ℂ (fun q => B q b c) Ω) (b c : Fin 2) :
    AnalyticOnNhd ℂ (fun q => (A q * B q) b c) Ω := by
  intro q hq
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA b 0 q hq).mul (hB 0 c q hq)).add ((hA b 1 q hq).mul (hB 1 c q hq))

private theorem b5b2_diag_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (c : E → ℂ) (hc : AnalyticOnNhd ℂ c Ω) (b d : Fin 2) :
    AnalyticOnNhd ℂ (fun q => (!![(1 : ℂ), 0; 0, c q] : Matrix (Fin 2) (Fin 2) ℂ) b d) Ω := by
  revert b d
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro q _; exact analyticAt_const
  · intro q _; exact analyticAt_const
  · intro q _; exact analyticAt_const
  · intro q hq; exact hc q hq

private theorem b5b2_inv_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (A : E → Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ b c, AnalyticOnNhd ℂ (fun q => A q b c) Ω)
    (hdet : ∀ q ∈ Ω, (A q).det ≠ 0) (b c : Fin 2) :
    AnalyticOnNhd ℂ (fun q => (A q)⁻¹ b c) Ω := by
  intro q hq
  have hdA : AnalyticAt ℂ (fun q => (A q).det) q := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0 q hq).mul (hA 1 1 q hq)).sub ((hA 0 1 q hq).mul (hA 1 0 q hq))
  have hinv : AnalyticAt ℂ (fun q => ((A q).det)⁻¹) q := hdA.inv (hdet q hq)
  have hadj : ∀ b c : Fin 2, AnalyticAt ℂ (fun q => (A q).adjugate b c) q := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have e : (fun q' => (A q').adjugate 0 0) = fun q' => A q' 1 1 :=
        funext fun q' => by simp [Matrix.adjugate_fin_two]
      rw [e]; exact hA 1 1 q hq
    · have e : (fun q' => (A q').adjugate 0 1) = fun q' => -A q' 0 1 :=
        funext fun q' => by simp [Matrix.adjugate_fin_two]
      rw [e]; exact (hA 0 1 q hq).neg
    · have e : (fun q' => (A q').adjugate 1 0) = fun q' => -A q' 1 0 :=
        funext fun q' => by simp [Matrix.adjugate_fin_two]
      rw [e]; exact (hA 1 0 q hq).neg
    · have e : (fun q' => (A q').adjugate 1 1) = fun q' => A q' 0 0 :=
        funext fun q' => by simp [Matrix.adjugate_fin_two]
      rw [e]; exact hA 0 0 q hq
  have heq : (fun q => (A q)⁻¹ b c) = fun q => ((A q).det)⁻¹ * (A q).adjugate b c := by
    funext q'
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hinv.mul (hadj b c)

private theorem b5b2_clockInv_family (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (q, t) - 1‖ ≤ 1 / 2) :
    ∃ T : E × ℂ → ℂ, AnalyticOnNhd ℂ T (Ω ×ˢ ball (0 : ℂ) (ρ / 2)) ∧
      ∀ q ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2),
        an20ClockInv1 (fun t => h (q, t)) ρ w = T (q, w) ∧ T (q, w) ∈ ball (0 : ℂ) ρ := by
  obtain ⟨_, _, _, _, T, hTan, hT1, hTuniq, _, _⟩ := hClockFam.2 hΩ hρ h hh hhb
  refine ⟨T, hTan, fun q hq w hw => ⟨?_, (hT1 q hq w hw).1⟩⟩
  have hex : ∃ t ∈ ball (0 : ℂ) ρ, an20Clock1 (fun t => h (q, t)) t = w :=
    ⟨T (q, w), (hT1 q hq w hw).1, (hT1 q hq w hw).2⟩
  unfold an20ClockInv1
  split
  · rename_i h'
    exact hTuniq q hq w hw _ h'.choose_spec.1 h'.choose_spec.2
  · rename_i h'
    exact absurd hex h'

private def b5b2_raySet {E : Type} (Ω : Set E) (a : E → ℂ) (ρ : ℝ) : Set (E × ℂ) :=
  {v | v.1 ∈ Ω ∧ v.2 / a v.1 ∈ ball (0 : ℂ) (ρ / 2)}

private theorem b5b2_raySet_isOpen {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (ρ : ℝ) (a : E → ℂ) (ha : AnalyticOnNhd ℂ a Ω)
    (hane : ∀ q ∈ Ω, a q ≠ 0) : IsOpen (b5b2_raySet Ω a ρ) := by
  have hcont : ContinuousOn (fun v : E × ℂ => v.2 / a v.1) (Ω ×ˢ (Set.univ : Set ℂ)) :=
    ContinuousOn.div continuousOn_snd
      (ha.continuousOn.comp continuousOn_fst (fun v hv => hv.1)) (fun v hv => hane _ hv.1)
  have e : b5b2_raySet Ω a ρ =
      Ω ×ˢ (Set.univ : Set ℂ) ∩ (fun v : E × ℂ => v.2 / a v.1) ⁻¹' ball (0 : ℂ) (ρ / 2) :=
    Set.ext fun v => ⟨fun h => ⟨⟨h.1, Set.mem_univ _⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e]
  exact hcont.isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_ball

private theorem b5b2_graph_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {S : Set (E × ℂ)} (F : E × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F S) (τ : E → ℂ) (hτ : AnalyticOnNhd ℂ τ Ω)
    (hτS : ∀ q ∈ Ω, (q, τ q) ∈ S) :
    AnalyticOnNhd ℂ (fun q => F (q, τ q)) Ω ∧
      AnalyticOnNhd ℂ (fun q => deriv (fun s => F (q, s)) (τ q)) Ω := by
  have hpair : ∀ q ∈ Ω, AnalyticAt ℂ (fun q : E => (q, τ q)) q :=
    fun q hq => analyticAt_id.prod (hτ q hq)
  have hder : ∀ q ∈ Ω, deriv (fun s => F (q, s)) (τ q) =
      fderiv ℂ F (q, τ q) ((0 : E), (1 : ℂ)) := by
    intro q hq
    have hFd := (hF _ (hτS q hq)).differentiableAt.hasFDerivAt
    have hi := hasFDerivAt_prodMk_right (𝕜 := ℂ) q (τ q)
    have hc : HasDerivAt (fun s => F (q, s))
        (((fderiv ℂ F (q, τ q)).comp (ContinuousLinearMap.inr ℂ E ℂ)) 1) (τ q) :=
      (HasFDerivAt.comp (f := fun s : ℂ => (q, s)) (τ q) hFd hi).hasDerivAt
    rw [hc.deriv]; simp
  refine ⟨fun q hq => (hF _ (hτS q hq)).comp (f := fun q' : E => (q', τ q')) (hpair q hq), ?_⟩
  intro q hq
  have h2 : AnalyticAt ℂ (fun q : E => fderiv ℂ F (q, τ q)) q :=
    (hF.fderiv _ (hτS q hq)).comp (f := fun q' : E => (q', τ q')) (hpair q hq)
  have h3 : AnalyticAt ℂ
      (fun q : E => (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))) (fderiv ℂ F (q, τ q))) q :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _).comp h2
  refine (by simpa using h3 : AnalyticAt ℂ (fun q : E => fderiv ℂ F (q, τ q) ((0 : E), (1 : ℂ))) q).congr ?_
  filter_upwards [hΩ.mem_nhds hq] with q' hq'
  exact (hder q' hq').symm

private theorem b5b2_rayJet_family_ne (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (Φ : E × ℂ → ℂ)
    (hΦ : AnalyticOnNhd ℂ Φ (Ω ×ˢ ball (0 : ℂ) ρ)) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (hΦh : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, h (q, t) = Φ (q, t) ^ 2)
    (a : E → ℂ) (ha : AnalyticOnNhd ℂ a Ω) (hane : ∀ q ∈ Ω, a q ≠ 0) :
    (∀ b : Fin 2, AnalyticOnNhd ℂ (fun q => opticalCauchyJet
      (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (s / a q))) 0 b) Ω) ∧
    (∀ q ∈ Ω, opticalCauchyJet
      (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (s / a q))) 0 0 ≠ 0) := by
  obtain ⟨T, hTan, hT⟩ := b5b2_clockInv_family hClockFam hΩ hρ h hh hhb
  have hS := b5b2_raySet_isOpen hΩ ρ a ha hane
  have hΦI : AnalyticOnNhd ℂ
      (fun v : E × ℂ => Φ (v.1, an20ClockInv1 (fun t => h (v.1, t)) ρ (v.2 / a v.1)))
      (b5b2_raySet Ω a ρ) := by
    intro v hv
    have hwA : AnalyticAt ℂ (fun v : E × ℂ => v.2 / a v.1) v :=
      analyticAt_snd.div ((ha _ hv.1).comp analyticAt_fst) (hane _ hv.1)
    have hTv : AnalyticAt ℂ (fun v : E × ℂ => T (v.1, v.2 / a v.1)) v :=
      (hTan (v.1, v.2 / a v.1) ⟨hv.1, hv.2⟩).comp (f := fun v : E × ℂ => (v.1, v.2 / a v.1))
        (analyticAt_fst.prod hwA)
    have hTb : T (v.1, v.2 / a v.1) ∈ ball (0 : ℂ) ρ := (hT v.1 hv.1 (v.2 / a v.1) hv.2).2
    have hΦv : AnalyticAt ℂ (fun v : E × ℂ => Φ (v.1, T (v.1, v.2 / a v.1))) v :=
      (hΦ (v.1, T (v.1, v.2 / a v.1)) ⟨hv.1, hTb⟩).comp
        (f := fun v : E × ℂ => (v.1, T (v.1, v.2 / a v.1))) (analyticAt_fst.prod hTv)
    refine hΦv.congr ?_
    filter_upwards [hS.mem_nhds hv] with v' hv'
    rw [(hT v'.1 hv'.1 (v'.2 / a v'.1) hv'.2).1]
  have h0mem : ∀ q ∈ Ω, (q, (0 : ℂ)) ∈ b5b2_raySet Ω a ρ := fun q hq =>
    ⟨hq, by show (0 : ℂ) / a q ∈ ball (0 : ℂ) (ρ / 2); rw [zero_div]; exact mem_ball_self (by linarith)⟩
  obtain ⟨hv, hd⟩ := b5b2_graph_family hΩ _ hΦI (fun _ => (0 : ℂ))
    (fun _ _ => analyticAt_const) h0mem
  refine ⟨Fin.forall_fin_two.mpr ⟨hv, hd⟩, fun q hq h0 => ?_⟩
  have hmem : an20ClockInv1 (fun t => h (q, t)) ρ (0 / a q) ∈ ball (0 : ℂ) ρ := by
    rw [(hT q hq _ (h0mem q hq).2).1]; exact (hT q hq _ (h0mem q hq).2).2
  have e := hΦh q hq _ hmem
  have h0' : Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (0 / a q)) = 0 := h0
  rw [h0'] at e
  have hb2 := hhb q hq _ hmem
  rw [e] at hb2
  norm_num at hb2

private theorem b5b2_frame_inv (s : P57State ℂ) :
    (p57Frame s)⁻¹ = !![(↑s.1⁻¹ : ℂ), 0; -s.2, (s.1 : ℂ)] := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;> simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem b5b2_adapt01 (s t : P57State ℂ) (c : ℂˣ) (F : P57Matrix ℂ) :
    ((p57Frame t)⁻¹ * (!![1, 0; 0, (c : ℂ)] * F) * p57Frame s) 0 1 =
      generationAffineDisplacement F s.1 t.1 := by
  rw [b5b2_frame_inv]
  have key : ((!![(↑t.1⁻¹ : ℂ), 0; -t.2, (t.1 : ℂ)] * (!![1, 0; 0, (c : ℂ)] * F) *
      p57Frame s) 0 1) = (t.1 : ℂ)⁻¹ * F 0 1 * (s.1 : ℂ)⁻¹ := by
    simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [key, generationAffineDisplacement]
  ring

private theorem b5b2_affine_point (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (q : Fin 6) (hq : (q : ℕ) < 5)
    (p : P9Pt × ℂ) :
    an17AffineValue Y X τ Fm cu i j q p = Y (.contact i j ⟨q, hq⟩) p.1 := by
  dsimp only [an17AffineValue]
  split
  · rfl
  · contradiction

private theorem b5b2_affine_last (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (q : Fin 6) (hq : ¬ (q : ℕ) < 5)
    (p : P9Pt × ℂ) (hi : an17Jet Y X i p.1 0 ≠ 0)
    (hj : an17Jet Y X j (storedPoint Y i j p.1) 0 ≠ 0) :
    an17AffineValue Y X τ Fm cu i j q p =
      (cu i j p.1 : ℂ)⁻¹ * p.2 + -((cu i j p.1 : ℂ)⁻¹ *
        (an17OpticalMatrix τ Fm cu i j p.1 0 1 /
          (an17Jet Y X i p.1 0 * an17Jet Y X j (storedPoint Y i j p.1) 0))) := by
  have hs : ((an17State (an17Jet Y X i p.1)).1 : ℂ) = an17Jet Y X i p.1 0 := by simp [an17State, hi]
  have ht : ((an17State (an17Jet Y X j (storedPoint Y i j p.1))).1 : ℂ) =
      an17Jet Y X j (storedPoint Y i j p.1) 0 := by simp [an17State, hj]
  have hB : an17OpticalMatrix τ Fm cu i j p.1 0 1 = Fm i j p.1 (τ i j p.1) 0 1 := by
    simp [an17OpticalMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hM : (p57Adapt (storedPoint Y i j) (fun z => an17State (an17Jet Y X j z))
      (fun z => an17State (an17Jet Y X i z)) (an17OpticalMatrix τ Fm cu i j) p.1) 0 1 =
      an17OpticalMatrix τ Fm cu i j p.1 0 1 /
        (an17Jet Y X i p.1 0 * an17Jet Y X j (storedPoint Y i j p.1) 0) := by
    have e := b5b2_adapt01 (an17State (an17Jet Y X i p.1))
      (an17State (an17Jet Y X j (storedPoint Y i j p.1))) (cu i j p.1) (Fm i j p.1 (τ i j p.1))
    rw [generationAffineDisplacement, hs, ht] at e
    rw [hB]; exact e
  dsimp only [an17AffineValue]
  split
  · contradiction
  · show (↑(cu i j p.1)⁻¹ : ℂ) * p.2 + p57Translation ((p57Adapt (storedPoint Y i j)
        (fun z => an17State (an17Jet Y X j z)) (fun z => an17State (an17Jet Y X i z))
        (an17OpticalMatrix τ Fm cu i j) p.1) 0 1) (cu i j p.1) = _
    rw [hM, p57Translation, Units.val_inv_eq_inv_val]
    ring

private theorem b5b2_affine_storedAnalytic_zero {k : ℕ} {U₀ : Set (GenerationParam k)}
    {D : GenerationDomains}
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt)
    (τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (Fm : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (q : Fin 6)
    (hproj : ∀ x : P9Pt × ℂ, x ∈ D.parent (.affine i j q) →
      (∀ r, x.1 ∈ D.parent (.contact i j r)) ∧ x.1 ∈ D.parent (.cauchy i 0) ∧
        x.1 ∈ D.parent (.optical i j false 0 1))
    (hcon : ∀ r, StoredRayAnalyticOn U₀ 0 D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)) (.contact i j r))
    (hcau : StoredRayAnalyticOn U₀ 0 D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)) (.cauchy i 0))
    (hopt : StoredRayAnalyticOn U₀ 0 D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)) (.optical i j false 0 1))
    (hc : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
      ((cu v.1 v.2.1 i j v.2.2 : ℂˣ) : ℂ))
      (U₀ ×ˢ (closedBall (0 : ℂ) 0 ×ˢ D.parent (.optical i j false 0 1))))
    (hJi : ∀ p ∈ U₀, ∀ ε ∈ closedBall (0 : ℂ) 0, ∀ x : P9Pt × ℂ,
      x ∈ D.parent (.affine i j q) → an17Jet (Yd p ε) (X p ε) i x.1 0 ≠ 0)
    (W : Set (GenerationParam k × ℂ × P9Pt))
    (hmA : ∀ p ∈ U₀, ∀ ε ∈ closedBall (0 : ℂ) 0, ∀ x : P9Pt × ℂ,
      x ∈ D.parent (.affine i j q) → (p, ε, storedPoint (Yd p ε) i j x.1) ∈ W)
    (hmB : AnalyticOnNhd ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      an17Jet (Yd u.1 u.2.1) (X u.1 u.2.1) j u.2.2 0) W)
    (hmC : ∀ u ∈ W, an17Jet (Yd u.1 u.2.1) (X u.1 u.2.1) j u.2.2 0 ≠ 0) :
    StoredRayAnalyticOn U₀ 0 D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)) (.affine i j q) := by
  intro v hv
  obtain ⟨hp, hε, hx⟩ := hv
  obtain ⟨hxc, hxa, hxo⟩ := hproj v.2.2 hx
  have h21 : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.1) v :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have h22 : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2) v :=
    analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
  have h221 : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2.1) v :=
    analyticAt_fst.comp (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2) h22
  have h222 : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2.2) v :=
    analyticAt_snd.comp (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2) h22
  have hπ : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1)) v :=
    analyticAt_fst.prod (h21.prod h221)
  have hconA : ∀ r : Fin 5, AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      Yd w.1 w.2.1 (.contact i j r) w.2.2.1) v := fun r =>
    ((hcon r) (v.1, v.2.1, v.2.2.1) ⟨hp, hε, hxc r⟩).comp
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1)) hπ
  by_cases hq : (q : ℕ) < 5
  · refine (hconA ⟨q, hq⟩).congr (Filter.Eventually.of_forall fun w => ?_)
    exact (b5b2_affine_point _ _ _ _ _ i j q hq w.2.2).symm
  have hsp : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      storedPoint (Yd w.1 w.2.1) i j w.2.2.1) v := AnalyticAt.pi hconA
  have hσ : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      (w.1, w.2.1, storedPoint (Yd w.1 w.2.1) i j w.2.2.1)) v :=
    analyticAt_fst.prod (h21.prod hsp)
  have hmv := hmA v.1 hp v.2.1 hε v.2.2 hx
  have hJjA : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      an17Jet (Yd w.1 w.2.1) (X w.1 w.2.1) j (storedPoint (Yd w.1 w.2.1) i j w.2.2.1) 0) v :=
    (hmB (v.1, v.2.1, storedPoint (Yd v.1 v.2.1) i j v.2.2.1) hmv).comp
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, storedPoint (Yd w.1 w.2.1) i j w.2.2.1)) hσ
  have hJiA : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      an17Jet (Yd w.1 w.2.1) (X w.1 w.2.1) i w.2.2.1 0) v :=
    (hcau (v.1, v.2.1, v.2.2.1) ⟨hp, hε, hxa⟩).comp
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1)) hπ
  have hOA : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      an17OpticalMatrix (τ w.1 w.2.1) (Fm w.1 w.2.1) (cu w.1 w.2.1) i j w.2.2.1 0 1) v :=
    (hopt (v.1, v.2.1, v.2.2.1) ⟨hp, hε, hxo⟩).comp
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1)) hπ
  have hcA : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      ((cu w.1 w.2.1 i j w.2.2.1 : ℂˣ) : ℂ)) v :=
    (hc (v.1, v.2.1, v.2.2.1) ⟨hp, hε, hxo⟩).comp
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1)) hπ
  have hi0 := hJi v.1 hp v.2.1 hε v.2.2 hx
  have hj0 := hmC _ hmv
  have hcinv := hcA.inv (Units.ne_zero _)
  have hG : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      ((cu w.1 w.2.1 i j w.2.2.1 : ℂˣ) : ℂ)⁻¹ * w.2.2.2 +
        -(((cu w.1 w.2.1 i j w.2.2.1 : ℂˣ) : ℂ)⁻¹ *
          (an17OpticalMatrix (τ w.1 w.2.1) (Fm w.1 w.2.1) (cu w.1 w.2.1) i j w.2.2.1 0 1 /
            (an17Jet (Yd w.1 w.2.1) (X w.1 w.2.1) i w.2.2.1 0 *
              an17Jet (Yd w.1 w.2.1) (X w.1 w.2.1) j
                (storedPoint (Yd w.1 w.2.1) i j w.2.2.1) 0)))) v :=
    (hcinv.mul h222).add ((hcinv.mul (hOA.div (hJiA.mul hJjA) (mul_ne_zero hi0 hj0))).neg)
  refine hG.congr ?_
  filter_upwards [hJiA.continuousAt.eventually_ne hi0, hJjA.continuousAt.eventually_ne hj0]
    with w hw1 hw2
  exact (b5b2_affine_last _ _ _ _ _ i j q hq w.2.2 hw1 hw2).symm

/-! ### Part 5: Domain geometry, maximum modulus, target chart bound, and open neighborhoods -/

private theorem b5b2_an11_hproj {δ Rd r rg a δ₁ R₁ η m : ℝ} (i j : K5Chart) (q : Fin 6)
    (x : P9Pt × ℂ) (hx : x ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.affine i j q)) :
    (∀ r' : Fin 5, x.1 ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.contact i j r')) ∧
    x.1 ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.cauchy i 0) ∧
    x.1 ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.optical i j false 0 1) := by
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  have hd : dist x.1 y.1 < m := by
    rw [Prod.dist_eq] at hxy; exact lt_of_le_of_lt (le_max_left _ _) hxy
  exact ⟨fun _ => mem_thickening_iff.mpr ⟨y.1, hy.1, hd⟩,
    mem_thickening_iff.mpr ⟨y.1, hy.1.1, hd⟩,
    mem_thickening_iff.mpr ⟨y.1, hy.1, hd⟩⟩

private theorem b5b2_slice_differentiableOn {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {Ω : Set (A × B × C)} {f : A × B × C → ℂ} (hf : AnalyticOnNhd ℂ f Ω) (p : A) (ε : B)
    {O : Set C} (hO : ∀ z ∈ O, (p, ε, z) ∈ Ω) :
    DifferentiableOn ℂ (fun z => f (p, ε, z)) O := fun z hz =>
  ((hf _ (hO z hz)).comp (f := fun z : C => (p, ε, z))
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt.differentiableWithinAt

private theorem b5b2_apply_analyticAt {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → (ι → ℂ)} {x : E} (hf : AnalyticAt ℂ f x) (k : ι) :
    AnalyticAt ℂ (fun u => f u k) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).analyticAt (f x)).comp hf

private theorem b5b2_sum_analyticAt {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun u => ∑ i ∈ s, f i u) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) x)
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.fun_add h2

private theorem b5b2_max_modulus {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hUo : IsOpen U) (hUc : IsPreconnected U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hf0 : f z₀ ≠ 0) (hmax : ∀ w ∈ U, ‖f w‖ ≤ ‖f z₀‖) :
    ∀ w ∈ U, f w = f z₀ := by
  obtain ⟨p, r, hp⟩ := hf z₀ hz₀
  obtain ⟨R₁, hR₁, hballU⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  have hR₂ : ∃ R₂ : ℝ, 0 < R₂ ∧ ENNReal.ofReal R₂ < r := by
    by_cases htop : r = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < r.toReal := ENNReal.toReal_pos hp.r_pos.ne' htop
      refine ⟨r.toReal / 2, half_pos hpos, ?_⟩
      simpa [ENNReal.ofReal_toReal htop] using (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
  obtain ⟨R₂, hR₂0, hR₂r⟩ := hR₂
  let R : ℝ := min R₁ R₂
  have hR0 : 0 < R := lt_min hR₁ hR₂0
  have hR_le₁ : R ≤ R₁ := min_le_left _ _
  have hR_le₂ : ENNReal.ofReal R < r :=
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt hR₂r
  have hlocal : ∀ v : E, ‖v‖ < R → f (z₀ + v) = f z₀ := by
    intro v hv
    let c : ℕ → ℂ := fun k => p k (fun _ => v)
    have hsum : ∀ t : ℂ, ‖t‖ ≤ 1 → HasSum (fun k => c k * t ^ k) (f (z₀ + t • v)) := by
      intro t ht
      have htv : ‖t • v‖ < R := by
        rw [norm_smul]
        calc ‖t‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < R := hv
      have hmem : edist (t • v) (0 : E) < r := by
        rw [edist_dist, dist_zero_right]
        exact ((ENNReal.ofReal_lt_ofReal_iff hR0).mpr htv).trans hR_le₂
      refine (hp.hasSum hmem).congr_fun fun k => ?_
      have hsm := (p k).map_smul_univ (fun _ : Fin k => t) (fun _ : Fin k => v)
      exact (show p k (fun _ => t • v) = c k * t ^ k by
        simpa [c, Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_comm] using hsm).symm
    have hc0 : c 0 = f z₀ := by
      have h0 := hsum 0 (by simp)
      have heq : (fun k : ℕ => c k * (0 : ℂ) ^ k) = fun k => if k = 0 then c 0 else 0 := by
        funext k; cases k <;> simp
      rw [heq, zero_smul, add_zero] at h0
      exact (hasSum_ite_eq 0 (c 0)).unique h0
    have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖c k‖ ≤ B := by
      have htend : Tendsto c atTop (𝓝 0) := by
        simpa using (hsum 1 (by simp)).summable.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
      refine ⟨1 + ∑ j ∈ Finset.range N, ‖c j‖, by positivity, fun k => ?_⟩
      by_cases hk : k < N
      · linarith [Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_range.mpr hk)]
      · have hlt := hN k (not_lt.mp hk)
        rw [dist_zero_right] at hlt
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) => norm_nonneg (c j)]
    obtain ⟨B, hB0, hB_le⟩ := hB
    have hzero : ∀ k, 1 ≤ k → c k = 0 := by
      by_contra hnot
      push Not at hnot
      classical
      let n : ℕ := Nat.find hnot
      have hn : 1 ≤ n ∧ c n ≠ 0 := Nat.find_spec hnot
      have hn_lt : ∀ k, 1 ≤ k → k < n → c k = 0 := fun k hk1 hkn => by
        by_contra hne; exact Nat.find_min hnot hkn ⟨hk1, hne⟩
      have hc0ne : c 0 ≠ 0 := by rw [hc0]; exact hf0
      have hnc0 : 0 < ‖c 0‖ := norm_pos_iff.mpr hc0ne
      have hncn : 0 < ‖c n‖ := norm_pos_iff.mpr hn.2
      let w : ℂ := (c 0 / (‖c 0‖ : ℂ)) / (c n / (‖c n‖ : ℂ))
      have hw_norm : ‖w‖ = 1 := by
        dsimp [w]
        rw [norm_div, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hnc0.le, Real.norm_of_nonneg hncn.le,
          div_self hnc0.ne', div_self hncn.ne', div_one]
      let u : ℂ := Complex.exp (((Complex.arg w / (n : ℝ) : ℝ) : ℂ) * Complex.I)
      have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hun : u ^ n = w := by
        dsimp [u]; rw [← Complex.exp_nat_mul]
        have harg : (n : ℂ) * ((((Complex.arg w / (n : ℝ) : ℝ) : ℂ)) * Complex.I) =
            (Complex.arg w : ℂ) * Complex.I := by
          have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hnC]
        rw [harg]
        have hexp := Complex.norm_mul_exp_arg_mul_I w
        rw [hw_norm, Complex.ofReal_one, one_mul] at hexp; exact hexp
      have hcn_u : c n * u ^ n = ((‖c n‖ / ‖c 0‖ : ℝ) : ℂ) * c 0 := by
        rw [hun]; dsimp [w]
        have h1 : (‖c 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnc0.ne'
        have h2 : (‖c n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hncn.ne'
        push_cast; field_simp [hn.2, h1, h2]
      let s : ℝ := min (1 / 2) (‖c n‖ / (4 * (B + 1)))
      have hs0 : 0 < s := lt_min (by norm_num) (div_pos hncn (by linarith))
      have hs12 : s ≤ 1 / 2 := min_le_left _ _
      have hs_bd : s ≤ ‖c n‖ / (4 * (B + 1)) := min_le_right _ _
      let t : ℂ := (s : ℂ) * u
      have ht_norm : ‖t‖ = s := by
        dsimp [t]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hu_norm, mul_one]
      have hst := hsum t (by linarith)
      have hsplit : ∑ k ∈ Finset.range (n + 1), c k * t ^ k +
          ∑' k, c (k + (n + 1)) * t ^ (k + (n + 1)) = f (z₀ + t • v) := by
        rw [hst.summable.sum_add_tsum_nat_add (n + 1), hst.tsum_eq]
      have hhead : ∑ k ∈ Finset.range (n + 1), c k * t ^ k = c 0 + c n * t ^ n := by
        rw [Finset.sum_range_succ]
        have hmid : ∑ x ∈ Finset.range (n - 1), c (x + 1) * t ^ (x + 1) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [hn_lt (x + 1) (by omega) (by have := Finset.mem_range.mp hx; omega), zero_mul]
        have heq_range : ∑ x ∈ Finset.range n, c x * t ^ x =
            c 0 * t ^ 0 + ∑ x ∈ Finset.range (n - 1), c (x + 1) * t ^ (x + 1) := by
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; omega⟩
          rw [hm, Finset.sum_range_succ']; simp [add_comm]
        rw [heq_range, hmid, pow_zero, mul_one, add_zero]
      have hhead_norm : ‖c 0 + c n * t ^ n‖ = ‖c 0‖ + s ^ n * ‖c n‖ := by
        have h1 : c 0 + c n * t ^ n = ((1 + s ^ n * ‖c n‖ / ‖c 0‖ : ℝ) : ℂ) * c 0 := by
          dsimp [t]; rw [mul_pow, ← mul_assoc, mul_comm (c n), mul_assoc, hcn_u]; push_cast; ring
        rw [h1, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 + s ^ n * ‖c n‖ / ‖c 0‖)]
        field_simp [hnc0.ne']
      have htail_norm : ‖∑' k, c (k + (n + 1)) * t ^ (k + (n + 1))‖ ≤ 2 * B * s ^ (n + 1) := by
        have hgeom : Summable (fun k : ℕ => (B * s ^ (n + 1)) * s ^ k) :=
          (summable_geometric_of_lt_one hs0.le (by linarith)).mul_left _
        have hterm : ∀ k : ℕ, ‖c (k + (n + 1)) * t ^ (k + (n + 1))‖ ≤
            (B * s ^ (n + 1)) * s ^ k := fun k => by
          rw [norm_mul, norm_pow, ht_norm, pow_add, mul_comm (s ^ k)]
          linarith [mul_le_mul_of_nonneg_right (hB_le (k + (n + 1))) (by positivity : 0 ≤ s ^ (n + 1) * s ^ k)]
        have hnsumm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
        calc ‖∑' k, c (k + (n + 1)) * t ^ (k + (n + 1))‖
            ≤ ∑' k, ‖c (k + (n + 1)) * t ^ (k + (n + 1))‖ := norm_tsum_le_tsum_norm hnsumm
          _ ≤ ∑' k, (B * s ^ (n + 1)) * s ^ k := hnsumm.tsum_le_tsum hterm hgeom
          _ = (B * s ^ (n + 1)) * ∑' k, s ^ k := tsum_mul_left
          _ = (B * s ^ (n + 1)) * (1 - s)⁻¹ := by rw [tsum_geometric_of_lt_one hs0.le (by linarith)]
          _ ≤ (B * s ^ (n + 1)) * 2 := mul_le_mul_of_nonneg_left
                ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) (by positivity)
          _ = 2 * B * s ^ (n + 1) := by ring
      have hsmall : 2 * B * s ^ (n + 1) < s ^ n * ‖c n‖ := by
        have hsn : 0 < s ^ n := pow_pos hs0 n
        have h4 : 4 * (B + 1) * s ≤ ‖c n‖ := by
          rwa [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (B + 1)), mul_comm] at hs_bd
        rw [pow_succ]; nlinarith
      have hgt : ‖c 0‖ < ‖f (z₀ + t • v)‖ := by
        have htri := norm_sub_norm_le (c 0 + c n * t ^ n) (-(∑' k, c (k + (n + 1)) * t ^ (k + (n + 1))))
        rw [sub_neg_eq_add, norm_neg, hhead_norm, ← hhead, hsplit] at htri
        linarith
      have hmemU : z₀ + t • v ∈ U := hballU (mem_ball.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ht_norm]
        calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < R := hv
          _ ≤ R₁ := hR_le₁))
      have hle := hmax (z₀ + t • v) hmemU
      rw [← hc0] at hle; linarith
    have h1 := hsum 1 (by simp)
    have heq : (fun k : ℕ => c k * (1 : ℂ) ^ k) = fun k => if k = 0 then c 0 else 0 := by
      funext k; cases k with
      | zero => simp
      | succ m => simp [hzero (m + 1) (by omega)]
    rw [heq, one_smul] at h1
    exact ((hasSum_ite_eq 0 (c 0)).unique h1).symm.trans hc0
  have hev : f =ᶠ[𝓝 z₀] (fun _ => f z₀) := by
    filter_upwards [ball_mem_nhds z₀ hR0] with w hw
    simpa [add_sub_cancel] using hlocal (w - z₀) (by simpa [dist_eq_norm] using mem_ball.mp hw)
  exact hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hUc hz₀ hev

private theorem b5b2_annulus_joined {η R : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hR1 : 1 < R)
    {w : ℂ} (hw1 : η < ‖w‖) (hw2 : ‖w‖ < R) :
    JoinedIn {z : ℂ | η < ‖z‖ ∧ ‖z‖ < R} w (1 : ℂ) := by
  have hw0 : 0 < ‖w‖ := hη0.trans hw1
  let u : ℂ := (‖w‖⁻¹ : ℝ) • w
  have hu_norm : ‖u‖ = 1 := by
    show ‖(‖w‖⁻¹ : ℝ) • w‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw0.le), inv_mul_cancel₀ hw0.ne']
  have h1 : JoinedIn {z : ℂ | η < ‖z‖ ∧ ‖z‖ < R} w u := by
    refine ⟨⟨⟨fun t : unitInterval => ((1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹) • w, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact (((continuous_const.sub continuous_subtype_val).add
        (continuous_subtype_val.mul continuous_const)).smul continuous_const)
    · simp
    · simp [u]
    · intro t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hc0 : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹ := by positivity
      have hn : ‖((1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹) • w‖ = (1 - (t : ℝ)) * ‖w‖ + (t : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, add_mul, mul_assoc,
          inv_mul_cancel₀ hw0.ne', mul_one]
      show η < ‖((1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹) • w‖ ∧
        ‖((1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹) • w‖ < R
      rw [hn]
      by_cases ht_eq : (t : ℝ) = 0
      · rw [ht_eq]; simp [hw1, hw2]
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have hlo1 := mul_le_mul_of_nonneg_left hw1.le (by linarith : 0 ≤ 1 - (t : ℝ))
        have hlo2 := mul_lt_mul_of_pos_left hη1 htpos
        have hhi1 := mul_le_mul_of_nonneg_left hw2.le (by linarith : 0 ≤ 1 - (t : ℝ))
        have hhi2 := mul_lt_mul_of_pos_left hR1 htpos
        exact ⟨by linarith, by linarith⟩
  have h2 : JoinedIn {z : ℂ | η < ‖z‖ ∧ ‖z‖ < R} u (1 : ℂ) := by
    refine ⟨⟨⟨fun t : unitInterval =>
        Complex.exp ((((1 - (t : ℝ)) * Complex.arg u : ℝ) : ℂ) * Complex.I), ?_⟩, ?_, ?_⟩, ?_⟩
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.sub continuous_subtype_val).mul continuous_const)).mul continuous_const)
    · have hexp := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at hexp; simpa using hexp
    · simp
    · intro t
      show η < ‖Complex.exp ((((1 - (t : ℝ)) * Complex.arg u : ℝ) : ℂ) * Complex.I)‖ ∧
        ‖Complex.exp ((((1 - (t : ℝ)) * Complex.arg u : ℝ) : ℂ) * Complex.I)‖ < R
      rw [Complex.norm_exp_ofReal_mul_I]; exact ⟨hη1, hR1⟩
  exact h1.trans h2

private def b5b2_zStar : P9Pt := ![0, 0, 1, 0, 1]
private def b5b2_zStarNeg : P9Pt := ![0, 0, -1, 0, -1]

private theorem b5b2_zStar_mem_core {δ Rd η : ℝ} (hδ : 0 < δ) (hRd : 1 < Rd) (hη1 : η < 1)
    (i j : K5Chart) : b5b2_zStar ∈ launchOverlapCore δ Rd η i j := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, fun _ => ?_⟩ <;>
    simp [b5b2_zStar, hδ, hRd, hη1]

private theorem b5b2_zStarNeg_mem_core {δ Rd η : ℝ} (hδ : 0 < δ) (hRd : 1 < Rd) (hη1 : η < 1)
    (i j : K5Chart) : b5b2_zStarNeg ∈ launchOverlapCore δ Rd η i j := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, fun _ => ?_⟩ <;>
    simp [b5b2_zStarNeg, hδ, hRd, hη1]

private theorem b5b2_k5Transition_zStar (i j : K5Chart) :
    k5Transition i j b5b2_zStar = b5b2_zStar := by
  have hK : k5FlipKappa b5b2_zStar = b5b2_zStar := by
    funext q; fin_cases q <;> simp [k5FlipKappa, b5b2_zStar]
  have hP : k5FlipPi b5b2_zStar = b5b2_zStar := by
    funext q; fin_cases q <;> simp [k5FlipPi, b5b2_zStar]
  unfold k5Transition; split_ifs <;> simp [hK, hP]

private theorem b5b2_k5Transition_zStarNeg (i j : K5Chart) :
    k5Transition i j b5b2_zStarNeg = b5b2_zStarNeg := by
  have hK : k5FlipKappa b5b2_zStarNeg = b5b2_zStarNeg := by
    funext q; fin_cases q <;> simp [k5FlipKappa, b5b2_zStarNeg]
  have hP : k5FlipPi b5b2_zStarNeg = b5b2_zStarNeg := by
    funext q; fin_cases q <;> simp [k5FlipPi, b5b2_zStarNeg]
  unfold k5Transition; split_ifs <;> simp [hK, hP]

private theorem b5b2_thickOverlap_preconnected {δ Rd η m' : ℝ} (hδ : 0 < δ) (hRd : 1 < Rd)
    (hη0 : 0 < η) (hη1 : η < 1) (hm' : 0 < m') (i j : K5Chart) :
    IsPreconnected (thickening m' (launchOverlapCore δ Rd η i j)) := by
  have hcore_join : ∀ y ∈ launchOverlapCore δ Rd η i j,
      JoinedIn (launchOverlapCore δ Rd η i j) y b5b2_zStar := by
    intro y hy
    obtain ⟨⟨hy0, hy1, hy3, hy2, hy4⟩, h2η, h4η⟩ := hy
    have hbδ := (convex_ball (0 : ℂ) δ).isPathConnected ⟨0, mem_ball_self hδ⟩
    have hbR := (convex_ball (0 : ℂ) Rd).isPathConnected ⟨0, mem_ball_self (by linarith)⟩
    obtain ⟨γ0, hγ0⟩ := hbδ.joinedIn (y 0) (mem_ball_zero_iff.mpr hy0) 0 (mem_ball_self hδ)
    obtain ⟨γ1, hγ1⟩ := hbδ.joinedIn (y 1) (mem_ball_zero_iff.mpr hy1) 0 (mem_ball_self hδ)
    obtain ⟨γ3, hγ3⟩ := hbδ.joinedIn (y 3) (mem_ball_zero_iff.mpr hy3) 0 (mem_ball_self hδ)
    have h2 : ∃ γ : Path (y 2) (1 : ℂ), ∀ t, ‖γ t‖ < Rd ∧ (i.2 ≠ j.2 → η < ‖γ t‖) := by
      by_cases hij : i.2 ≠ j.2
      · obtain ⟨γ, hγ⟩ := b5b2_annulus_joined hη0 hη1 hRd (h2η hij) hy2
        exact ⟨γ, fun t => ⟨(hγ t).2, fun _ => (hγ t).1⟩⟩
      · obtain ⟨γ, hγ⟩ := hbR.joinedIn (y 2) (mem_ball_zero_iff.mpr hy2) 1
          (mem_ball_zero_iff.mpr (by simpa using hRd))
        exact ⟨γ, fun t => ⟨mem_ball_zero_iff.mp (hγ t), fun h => absurd h hij⟩⟩
    have h4 : ∃ γ : Path (y 4) (1 : ℂ), ∀ t, ‖γ t‖ < Rd ∧ (i.1 ≠ j.1 → η < ‖γ t‖) := by
      by_cases hij : i.1 ≠ j.1
      · obtain ⟨γ, hγ⟩ := b5b2_annulus_joined hη0 hη1 hRd (h4η hij) hy4
        exact ⟨γ, fun t => ⟨(hγ t).2, fun _ => (hγ t).1⟩⟩
      · obtain ⟨γ, hγ⟩ := hbR.joinedIn (y 4) (mem_ball_zero_iff.mpr hy4) 1
          (mem_ball_zero_iff.mpr (by simpa using hRd))
        exact ⟨γ, fun t => ⟨mem_ball_zero_iff.mp (hγ t), fun h => absurd h hij⟩⟩
    obtain ⟨γ2, hγ2⟩ := h2
    obtain ⟨γ4, hγ4⟩ := h4
    refine ⟨⟨⟨fun t => ![γ0 t, γ1 t, γ2 t, γ3 t, γ4 t], ?_⟩, ?_, ?_⟩, ?_⟩
    · refine continuous_pi fun q => ?_
      fin_cases q
      · exact γ0.continuous
      · exact γ1.continuous
      · exact γ2.continuous
      · exact γ3.continuous
      · exact γ4.continuous
    · funext q; fin_cases q <;> simp
    · funext q; fin_cases q <;> simp [b5b2_zStar]
    · intro t
      exact ⟨⟨mem_ball_zero_iff.mp (hγ0 t), mem_ball_zero_iff.mp (hγ1 t),
        mem_ball_zero_iff.mp (hγ3 t), (hγ2 t).1, (hγ4 t).1⟩, (hγ2 t).2, (hγ4 t).2⟩
  have hpc : IsPathConnected (thickening m' (launchOverlapCore δ Rd η i j)) := by
    refine ⟨b5b2_zStar, self_subset_thickening hm' _ (b5b2_zStar_mem_core hδ hRd hη1 i j), ?_⟩
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hz
    have hball := ((convex_ball y m').isPathConnected ⟨y, mem_ball_self hm'⟩).joinedIn z
      (mem_ball.mpr hzy) y (mem_ball_self hm')
    exact ((hball.mono (ball_subset_thickening hy m')).trans
      ((hcore_join y hy).mono (self_subset_thickening hm' _))).symm
  exact hpc.isConnected.isPreconnected

private theorem b5b2_target_canonChart (estH : T_4_2_hit_estimates)
    {P : GenerationPresentation} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    (hchoice : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    {δ Rd δ₁ R₁ η m' : ℝ} (hδ : 0 < δ) (hRd : 1 < Rd) (hη0 : 0 < η) (hη1 : η < 1)
    (hm' : 0 < m') (hδ₁ : 0 < δ₁) (hδ₁R : δ₁ ≤ R)
    (Y : StoredRayTuple ℂ) (i j : K5Chart)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hphys : ∀ z ∈ thickening m' (launchOverlapCore δ Rd η i j),
      storedMoser Y i false z ∈ launchPhysicalTube δ₁ R₁)
    (hEq : ∀ z ∈ thickening m' (launchOverlapCore δ Rd η i j),
      storedMoser Y j false (storedPoint Y i j z) =
        hitTransition F γ T R P.physicalChart i j (storedMoser Y i false z))
    (hAn : AnalyticOnNhd ℂ (fun z => storedMoser Y j false (storedPoint Y i j z))
      (thickening m' (launchOverlapCore δ Rd η i j)))
    (hf1 : storedMoser Y j false (storedPoint Y i j b5b2_zStar) = generationFlatToPhysical b5b2_zStar)
    (hf2 : storedMoser Y j false (storedPoint Y i j b5b2_zStarNeg) = generationFlatToPhysical b5b2_zStarNeg) :
    ∀ z ∈ thickening m' (launchOverlapCore δ Rd η i j),
      storedMoser Y j false (storedPoint Y i j z) ∈ canonChart (40 * δ₁) (P.physicalChart j) := by
  let U : Set P9Pt := thickening m' (launchOverlapCore δ Rd η i j)
  let f : P9Pt → P9Pt := fun z => storedMoser Y j false (storedPoint Y i j z)
  have hUo : IsOpen U := isOpen_thickening
  have hUc : IsPreconnected U := b5b2_thickOverlap_preconnected hδ hRd hη0 hη1 hm' i j
  have hz1_U : b5b2_zStar ∈ U := self_subset_thickening hm' _ (b5b2_zStar_mem_core hδ hRd hη1 i j)
  have hz2_U : b5b2_zStarNeg ∈ U := self_subset_thickening hm' _ (b5b2_zStarNeg_mem_core hδ hRd hη1 i j)
  have hne3 : f b5b2_zStar 3 ≠ f b5b2_zStarNeg 3 := by
    show storedMoser Y j false (storedPoint Y i j b5b2_zStar) 3 ≠
      storedMoser Y j false (storedPoint Y i j b5b2_zStarNeg) 3
    rw [hf1, hf2]; simp [generationFlatToPhysical, b5b2_zStar, b5b2_zStarNeg]; norm_num
  have hne4 : f b5b2_zStar 4 ≠ f b5b2_zStarNeg 4 := by
    show storedMoser Y j false (storedPoint Y i j b5b2_zStar) 4 ≠
      storedMoser Y j false (storedPoint Y i j b5b2_zStarNeg) 4
    rw [hf1, hf2]; simp [generationFlatToPhysical, b5b2_zStar, b5b2_zStarNeg]; norm_num
  let G : Set P9Pt := {z ∈ U | storedMoser Y i false z ∈
    hitOverlap F γ T R (P.physicalChart i) (P.physicalChart j)}
  have hdense : U ⊆ closure G := by
    intro z₀ hz₀
    by_contra hnot
    let V : Set P9Pt := U ∩ (closure G)ᶜ
    have hVo : IsOpen V := hUo.inter isClosed_closure.isOpen_compl
    have hconst : ∀ z ∈ V, f z = Classical.epsilon (fun _ : P9Pt => False) := by
      intro z hz
      have hnotin : storedMoser Y i false z ∉
          hitOverlap F γ T R (P.physicalChart i) (P.physicalChart j) :=
        fun hmem => hz.2 (subset_closure ⟨hz.1, hmem⟩)
      have hwc : storedMoser Y i false z ∈ canonChart R (P.physicalChart i) := by
        have h1 := hcanon (P.physicalChart i) (hphys z hz.1)
        exact ⟨h1.1.trans_le hδ₁R, h1.2.1, h1.2.2⟩
      have hno : ∀ w' : P9Pt, ¬ (w' ∈ canonChart R (P.physicalChart j) ∧ ∃ s τ : ℂ,
          canonHitAt F γ T (hitBase (P.physicalChart i) (storedMoser Y i false z))
            (canonDir F (P.physicalChart i) (storedMoser Y i false z))
            (P.physicalChart j) w' s τ) :=
        fun w' hw' => hnotin ⟨hwc, w', hw'⟩
      have hpred : (fun w' : P9Pt => w' ∈ canonChart R (P.physicalChart j) ∧ ∃ s τ : ℂ,
          canonHitAt F γ T (hitBase (P.physicalChart i) (storedMoser Y i false z))
            (canonDir F (P.physicalChart i) (storedMoser Y i false z))
            (P.physicalChart j) w' s τ) = (fun _ : P9Pt => False) :=
        funext fun w' => propext ⟨hno w', False.elim⟩
      show storedMoser Y j false (storedPoint Y i j z) = _
      rw [hEq z hz.1]; unfold hitTransition; rw [hpred]
    have hev : f =ᶠ[𝓝 z₀] (fun _ : P9Pt => Classical.epsilon (fun _ : P9Pt => False)) := by
      filter_upwards [hVo.mem_nhds ⟨hz₀, hnot⟩] with z hz; exact hconst z hz
    have heqAll := hAn.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hUc hz₀ hev
    exact hne3 (congrFun ((heqAll hz1_U).trans (heqAll hz2_U).symm) 3)
  have hG_bd : ∀ z ∈ G, ‖hitBase (P.physicalChart j) (f z)‖ ≤ 38 * δ₁ ∧
      ‖f z 3‖ ≤ 2 ∧ ‖f z 4‖ ≤ 2 := by
    intro z ⟨hzU, hhov⟩
    have hw₀ : storedMoser Y i false z ∈ canonChart δ₁ (P.physicalChart i) :=
      hcanon (P.physicalChart i) (hphys z hzU)
    have hw₀R : storedMoser Y i false z ∈ canonChart R (P.physicalChart i) :=
      ⟨hw₀.1.trans_le hδ₁R, hw₀.2.1, hw₀.2.2⟩
    obtain ⟨hw₁c, s, τ, hhit, -⟩ := hchoice i j (storedMoser Y i false z) hhov
    have hfeq : f z = hitTransition F γ T R P.physicalChart i j (storedMoser Y i false z) := hEq z hzU
    rw [← hfeq] at hw₁c hhit
    have hest := estH g F γ ρ₀ R K T hflow
    have hk3 := hest.1 (P.physicalChart i) (storedMoser Y i false z) hw₀R.1 hw₀R.2.1 hw₀R.2.2
    have h3 := hest.2.2 R T le_rfl le_rfl (P.physicalChart i) (P.physicalChart j) _ _ s τ hw₀R hw₁c hhit
    have hpos := hest.2.1 _ _ τ hw₀R.1 hk3.2.2 hhit.1
    have hcomp := norm_le_pi_norm
      (γ (hitBase (P.physicalChart i) (storedMoser Y i false z))
        (canonDir F (P.physicalChart i) (storedMoser Y i false z)) τ -
        hitBase (P.physicalChart i) (storedMoser Y i false z) -
        τ • canonDir F (P.physicalChart i) (storedMoser Y i false z))
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
    have hz0 : hitBase (P.physicalChart j) (f z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 := by simp [hitBase]
    have hval : (γ (hitBase (P.physicalChart i) (storedMoser Y i false z))
        (canonDir F (P.physicalChart i) (storedMoser Y i false z)) τ -
        hitBase (P.physicalChart i) (storedMoser Y i false z) -
        τ • canonDir F (P.physicalChart i) (storedMoser Y i false z))
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) =
        -(hitBase (P.physicalChart i) (storedMoser Y i false z)
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) +
          τ * canonDir F (P.physicalChart i) (storedMoser Y i false z)
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)) := by
      rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hhit.2.1, hz0]; ring
    rw [hval, norm_neg] at hcomp
    have hsub := norm_sub_le
      (hitBase (P.physicalChart i) (storedMoser Y i false z)
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) +
        τ * canonDir F (P.physicalChart i) (storedMoser Y i false z)
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2))
      (hitBase (P.physicalChart i) (storedMoser Y i false z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2))
    rw [add_sub_cancel_left, norm_mul] at hsub
    have hxq := norm_le_pi_norm (hitBase (P.physicalChart i) (storedMoser Y i false z))
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
    have hkq := mul_le_mul_of_nonneg_left h3.2.2.2.le (norm_nonneg τ)
    have hτ : ‖τ‖ ≤ 200 / 23 * δ₁ := by linarith [hw₀.1]
    have htri : ‖hitBase (P.physicalChart j) (f z)‖ ≤
        ‖hitBase (P.physicalChart i) (storedMoser Y i false z)‖ +
          ‖τ‖ * (‖canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ + 1 / 100) := by
      rw [← hhit.2.1]
      set x₀ := hitBase (P.physicalChart i) (storedMoser Y i false z)
      set k₀ := canonDir F (P.physicalChart i) (storedMoser Y i false z)
      have e : γ x₀ k₀ τ = (γ x₀ k₀ τ - x₀ - τ • k₀) + x₀ + τ • k₀ := by abel
      have hA := norm_add_le ((γ x₀ k₀ τ - x₀ - τ • k₀) + x₀) (τ • k₀)
      have hB := norm_add_le (γ x₀ k₀ τ - x₀ - τ • k₀) x₀
      rw [norm_smul] at hA; rw [e]; linarith
    have hmul : ‖τ‖ * (‖canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ + 1 / 100) ≤
        (200 / 23 * δ₁) * (104 / 25 + 1 / 100) :=
      mul_le_mul hτ (by linarith [hk3.1]) (by positivity) (by positivity)
    exact ⟨by linarith [hw₀.1], hw₁c.2.1.le, hw₁c.2.2.le⟩
  have hcont_base : ContinuousOn (fun z => ‖hitBase (P.physicalChart j) (f z)‖) U := by
    have hb : Continuous (hitBase (P.physicalChart j)) := by
      refine continuous_pi fun q => ?_
      unfold hitBase
      split_ifs <;> [exact continuous_const; exact continuous_apply 0;
        exact continuous_apply 1; exact continuous_apply 2]
    exact (hb.comp_continuousOn hAn.continuousOn).norm
  have hU_le : ∀ z ∈ U, ‖hitBase (P.physicalChart j) (f z)‖ ≤ 38 * δ₁ ∧
      ‖f z 3‖ ≤ 2 ∧ ‖f z 4‖ ≤ 2 := by
    have hcl : ∀ (g : P9Pt → ℝ) (C : ℝ), ContinuousOn g U → (∀ w ∈ G, g w ≤ C) →
        ∀ z ∈ U, g z ≤ C := by
      intro g C hg hGC z hz
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hnhds : {w | g z - ε < g w} ∈ 𝓝 z :=
        (hg.continuousAt (hUo.mem_nhds hz)).preimage_mem_nhds (Ioi_mem_nhds (by linarith))
      obtain ⟨w, hwg, hwG⟩ := mem_closure_iff_nhds.mp (hdense hz) _ hnhds
      linarith [show g z - ε < g w from hwg, hGC w hwG]
    intro z hz
    exact ⟨hcl _ _ hcont_base (fun w hw => (hG_bd w hw).1) z hz,
      hcl _ _ (((continuous_apply (3 : Fin 5)).comp_continuousOn hAn.continuousOn).norm)
        (fun w hw => (hG_bd w hw).2.1) z hz,
      hcl _ _ (((continuous_apply (4 : Fin 5)).comp_continuousOn hAn.continuousOn).norm)
        (fun w hw => (hG_bd w hw).2.2) z hz⟩
  intro z hz
  obtain ⟨hbz, h3le, h4le⟩ := hU_le z hz
  refine ⟨by linarith, lt_of_le_of_ne h3le fun heq3 => ?_, lt_of_le_of_ne h4le fun heq4 => ?_⟩
  · change ‖f z 3‖ = 2 at heq3
    have ha3 : AnalyticOnNhd ℂ (fun w => f w 3) U := fun w hw => b5b2_apply_analyticAt (hAn w hw) 3
    have hnz3 : f z 3 ≠ 0 := by intro h0; rw [h0, norm_zero] at heq3; norm_num at heq3
    have hcon3 := b5b2_max_modulus hUo hUc ha3 hz hnz3 (fun w hw => by rw [heq3]; exact (hU_le w hw).2.1)
    exact hne3 ((hcon3 b5b2_zStar hz1_U).trans (hcon3 b5b2_zStarNeg hz2_U).symm)
  · change ‖f z 4‖ = 2 at heq4
    have ha4 : AnalyticOnNhd ℂ (fun w => f w 4) U := fun w hw => b5b2_apply_analyticAt (hAn w hw) 4
    have hnz4 : f z 4 ≠ 0 := by intro h0; rw [h0, norm_zero] at heq4; norm_num at heq4
    have hcon4 := b5b2_max_modulus hUo hUc ha4 hz hnz4 (fun w hw => by rw [heq4]; exact (hU_le w hw).2.2)
    exact hne4 ((hcon4 b5b2_zStar hz1_U).trans (hcon4 b5b2_zStarNeg hz2_U).symm)

private theorem b5b2_dir_lower {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T)
    (i j : K5Chart) {w : P9Pt} (hx : ‖hitBase (P.physicalChart i) w‖ < R)
    (h3u : ‖w 3‖ < 65 / 64) (h4u : ‖w 4‖ < 65 / 64)
    (h3l : i.2 ≠ j.2 → 1 / 2 < ‖w 3‖) (h4l : i.1 ≠ j.1 → 1 / 2 < ‖w 4‖) :
    1 / 50 < ‖canonDir F (P.physicalChart i) w
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ := by
  let ν : Index := (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
  let d : Point := nullDir (P.physicalChart i) (hitDir w)
  have he := hP.2.2.2.1
  have hf1 : 1 / 2 < ‖p1Spinor (P.physicalChart i).1 (w 3) (p1Hat (P.physicalChart j).1)‖ := by
    by_cases hij : i.2 = j.2
    · rw [he i, he j, hij]; simp [p1Spinor]; norm_num
    · have hne : p1Hat (P.physicalChart j).1 ≠ p1Hat (P.physicalChart i).1 := by
        rw [he i, he j]; cases h1 : i.2 <;> cases h2 : j.2 <;> simp_all [p1Hat]
      simp [p1Spinor, hne]; linarith [h3l hij]
  have hf2 : 1 / 2 < ‖p1Spinor (P.physicalChart i).2 (w 4) (p1Hat (P.physicalChart j).2)‖ := by
    by_cases hij : i.1 = j.1
    · rw [he i, he j, hij]; simp [p1Spinor]; norm_num
    · have hne : p1Hat (P.physicalChart j).2 ≠ p1Hat (P.physicalChart i).2 := by
        rw [he i, he j]; cases h1 : i.1 <;> cases h2 : j.1 <;> simp_all [p1Hat]
      simp [p1Spinor, hne]; linarith [h4l hij]
  have hdν : 1 / 4 < ‖d ν‖ := by
    show 1 / 4 < ‖p1Spinor (P.physicalChart i).1 (w 3) (p1Hat (P.physicalChart j).1) *
      p1Spinor (P.physicalChart i).2 (w 4) (p1Hat (P.physicalChart j).2)‖
    rw [norm_mul]; nlinarith
  have hd_le : ∀ b : Index, ‖d b‖ ≤ 2 := by
    intro b
    have hs1 : ‖p1Spinor (P.physicalChart i).1 (w 3) b.1‖ ≤ 65 / 64 := by
      unfold p1Spinor
      split_ifs
      · rw [norm_one]; norm_num
      · exact h3u.le
    have hs2 : ‖p1Spinor (P.physicalChart i).2 (w 4) b.2‖ ≤ 65 / 64 := by
      unfold p1Spinor
      split_ifs
      · rw [norm_one]; norm_num
      · exact h4u.le
    show ‖p1Spinor (P.physicalChart i).1 (w 3) b.1 * p1Spinor (P.physicalChart i).2 (w 4) b.2‖ ≤ 2
    rw [norm_mul]
    calc _ ≤ (65 / 64) * (65 / 64) := mul_le_mul hs1 hs2 (norm_nonneg _) (by norm_num)
      _ ≤ 2 := by norm_num
  have hF := hflow.2.2.2.2.2.2.2.2.2.2.1 (hitBase (P.physicalChart i) w) hx
  have hdiff : ‖canonDir F (P.physicalChart i) w ν - d ν‖ ≤ 2 / 25 := by
    have hmul : canonDir F (P.physicalChart i) w ν - d ν =
        ∑ b : Index, (F (hitBase (P.physicalChart i) w) ν b -
          (1 : Matrix Index Index ℂ) ν b) * d b := by
      have h1 : d ν = ∑ b : Index, (1 : Matrix Index Index ℂ) ν b * d b :=
        (congrFun (Matrix.one_mulVec d) ν).symm
      show ∑ b : Index, F (hitBase (P.physicalChart i) w) ν b * d b - d ν = _
      rw [h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hmul]
    calc ‖∑ b : Index, (F (hitBase (P.physicalChart i) w) ν b -
            (1 : Matrix Index Index ℂ) ν b) * d b‖
        ≤ ∑ b : Index, ‖(F (hitBase (P.physicalChart i) w) ν b -
            (1 : Matrix Index Index ℂ) ν b) * d b‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Index, ((1 / 100 : ℝ) * 2) :=
          Finset.sum_le_sum fun b _ => by rw [norm_mul]; exact mul_le_mul (hF ν b).1 (hd_le b) (norm_nonneg _) (by norm_num)
      _ = (Fintype.card Index : ℝ) * ((1 / 100 : ℝ) * 2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 / 25 := by
        have hcard : Fintype.card Index = 4 := by decide
        rw [hcard]; norm_num
  have hsub := norm_sub_norm_le (d ν) (canonDir F (P.physicalChart i) w ν)
  rw [norm_sub_rev] at hsub
  linarith

private theorem b5b2_hitBase_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : Bool × Bool) {f : E → P9Pt} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun u => hitBase c (f u)) x := by
  refine AnalyticAt.pi fun p => ?_
  unfold hitBase
  split_ifs
  · exact analyticAt_const
  · exact b5b2_apply_analyticAt hf 0
  · exact b5b2_apply_analyticAt hf 1
  · exact b5b2_apply_analyticAt hf 2

private theorem b5b2_nullDir_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : Bool × Bool) {f : E → P9Pt} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun u => nullDir c (hitDir (f u))) x := by
  have h3 := b5b2_apply_analyticAt hf 3
  have h4 := b5b2_apply_analyticAt hf 4
  refine AnalyticAt.pi fun p => ?_
  show AnalyticAt ℂ (fun u => p1Spinor c.1 (f u 3) p.1 * p1Spinor c.2 (f u 4) p.2) x
  refine AnalyticAt.mul ?_ ?_
  · unfold p1Spinor
    split_ifs
    · exact analyticAt_const
    · exact h3
  · unfold p1Spinor
    split_ifs
    · exact analyticAt_const
    · exact h4

private theorem b5b2_physRay_analyticAt {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {U₀ U₁ : Set (GenerationParam k)} {η₁ η_5b ρ₀ R_hit T_hit : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    (hU₀U₁ : U₀ ⊆ U₁) (hη : η_5b ≤ η₁)
    (hHitFlow : IsOffshellHitFlow P a U₁ η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr)
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ) (i : K5Chart)
    {q : GenerationParam k × ℂ × P9Pt} (hq1 : q.1 ∈ U₀) (hq2 : q.2.1 ∈ ball (0 : ℂ) η_5b)
    (hM : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      storedMoser (Yd u.1 u.2.1) i false u.2.2) q)
    (hc : storedMoser (Yd q.1 q.2.1) i false q.2.2 ∈ canonChart R_hit (P.physicalChart i)) :
    AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      canonDir (fun x => F_hit ((u.1, u.2.1), x)) (P.physicalChart i)
        (storedMoser (Yd u.1 u.2.1) i false u.2.2)) q ∧
    ∀ t : ℂ, ‖t‖ < T_hit →
      AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20PhysRay P.physicalChart (fun x => F_hit ((v.1.1, v.1.2.1), x))
          (fun x w s => γ_hit ((v.1.1, v.1.2.1), x, w, s)) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2) (q, t) := by
  have hq1' : (q.1, q.2.1) ∈ U₁ ×ˢ ball (0 : ℂ) η₁ := ⟨hU₀U₁ hq1, ball_subset_ball hη hq2⟩
  have hflow := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 _ hq1').1
  have hbaseA := b5b2_hitBase_analyticAt (P.physicalChart i) hM
  have hdirA := b5b2_nullDir_analyticAt (P.physicalChart i) hM
  have h21 : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt => u.2.1) q :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have hFA : ∀ r s : Index, AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      F_hit ((u.1, u.2.1), hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)) r s) q :=
    fun r s => (hHitFlow.2.2.2.2.2.1 r s _ ⟨hq1', mem_ball_zero_iff.mpr hc.1⟩).comp
      (f := fun u : GenerationParam k × ℂ × P9Pt =>
        ((u.1, u.2.1), hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)))
      ((analyticAt_fst.prod h21).prod hbaseA)
  have hkA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      canonDir (fun x => F_hit ((u.1, u.2.1), x)) (P.physicalChart i)
        (storedMoser (Yd u.1 u.2.1) i false u.2.2)) q := by
    refine AnalyticAt.pi fun r => ?_
    show AnalyticAt ℂ (fun u => ∑ s : Index,
      F_hit ((u.1, u.2.1), hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)) r s *
        nullDir (P.physicalChart i) (hitDir (storedMoser (Yd u.1 u.2.1) i false u.2.2)) s) q
    exact b5b2_sum_analyticAt Finset.univ _ fun s _ => (hFA r s).mul (b5b2_apply_analyticAt hdirA s)
  refine ⟨hkA, fun t ht => ?_⟩
  have hkK : ‖canonDir (fun x => F_hit ((q.1, q.2.1), x)) (P.physicalChart i)
      (storedMoser (Yd q.1 q.2.1) i false q.2.2)‖ < 5 :=
    hflow.2.2.2.2.2.2.2.1 (P.physicalChart i) _ _ hc.1 hc.2.1 hc.2.2
  have hmem : ((q.1, q.2.1),
      (hitBase (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2),
       canonDir (fun x => F_hit ((q.1, q.2.1), x)) (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2),
       t)) ∈ (U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ flowDom R_hit 5 T_hit :=
    ⟨hq1', hc.1, hkK, ht⟩
  have hq21 : AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => v.1.2.1) (q, t) :=
    (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd).comp (f := Prod.fst) analyticAt_fst
  have hq1a : AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => v.1.1) (q, t) :=
    analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
  have hbase_v : AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      hitBase (P.physicalChart i) (storedMoser (Yd v.1.1 v.1.2.1) i false v.1.2.2)) (q, t) := by
    show AnalyticAt ℂ ((fun u : GenerationParam k × ℂ × P9Pt =>
      hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)) ∘ Prod.fst) (q, t)
    exact hbaseA.comp analyticAt_fst
  have hk_v : AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      canonDir (fun x => F_hit ((v.1.1, v.1.2.1), x)) (P.physicalChart i)
        (storedMoser (Yd v.1.1 v.1.2.1) i false v.1.2.2)) (q, t) := by
    show AnalyticAt ℂ ((fun u : GenerationParam k × ℂ × P9Pt =>
      canonDir (fun x => F_hit ((u.1, u.2.1), x)) (P.physicalChart i)
        (storedMoser (Yd u.1 u.2.1) i false u.2.2)) ∘ Prod.fst) (q, t)
    exact hkA.comp analyticAt_fst
  exact (hHitFlow.2.2.2.2.2.2.1 _ hmem).comp
    (f := fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      ((v.1.1, v.1.2.1),
       (hitBase (P.physicalChart i) (storedMoser (Yd v.1.1 v.1.2.1) i false v.1.2.2),
        canonDir (fun x => F_hit ((v.1.1, v.1.2.1), x)) (P.physicalChart i)
          (storedMoser (Yd v.1.1 v.1.2.1) i false v.1.2.2), v.2)))
    ((hq1a.prod hq21).prod (hbase_v.prod (hk_v.prod analyticAt_snd)))

private def b5b2_GoodC {k : ℕ} (P : GenerationPresentation) (U₀ : Set (GenerationParam k))
    (η_5b R_hit ρX ρE : ℝ)
    (F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
    (γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
    (E4 : (GenerationParam k × ℂ) × MPt → MPt)
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ) (i : K5Chart) :
    Set (GenerationParam k × ℂ × P9Pt) :=
  {q | q.1 ∈ U₀ ∧ q.2.1 ∈ ball (0 : ℂ) η_5b ∧
    AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      storedMoser (Yd u.1 u.2.1) i false u.2.2) q ∧
    AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      Yd u.1 u.2.1 (.moserMultiplier i false) u.2.2) q ∧
    Yd q.1 q.2.1 (.moserMultiplier i false) q.2.2 ≠ 0 ∧
    storedMoser (Yd q.1 q.2.1) i false q.2.2 ∈ canonChart R_hit (P.physicalChart i) ∧
    ∀ t ∈ closedBall (0 : ℂ) ρX,
      an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
        (fun x v s => γ_hit ((q.1, q.2.1), x, v, s)) (Yd q.1 q.2.1) i q.2.2 t ∈ ball (0 : MPt) ρE ∧
      E4 ((q.1, q.2.1),
        an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
          (fun x v s => γ_hit ((q.1, q.2.1), x, v, s)) (Yd q.1 q.2.1) i q.2.2 t) ∈ ball (0 : MPt) ρE}

private theorem b5b2_goodC_mem_interior {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {U₀ U₁ : Set (GenerationParam k)} {η₁ η_5b ρ₀ R_hit T_hit ρX ρE : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt}
    (hU₀o : IsOpen U₀) (hU₀U₁ : U₀ ⊆ U₁) (hη : η_5b ≤ η₁) (hρXT : ρX < T_hit)
    (hHitFlow : IsOffshellHitFlow P a U₁ η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr)
    (hE4A : AnalyticOnNhd ℂ E4 ((U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ ball (0 : MPt) ρE))
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ) (i : K5Chart)
    {q : GenerationParam k × ℂ × P9Pt}
    (hq : q ∈ b5b2_GoodC P U₀ η_5b R_hit ρX ρE F_hit γ_hit E4 Yd i) :
    q ∈ interior (b5b2_GoodC P U₀ η_5b R_hit ρX ρE F_hit γ_hit E4 Yd i) := by
  rw [mem_interior_iff_mem_nhds]
  let U_b : Set (GenerationParam k × ℂ × P9Pt) :=
    {u | u.1 ∈ U₀ ∧ u.2.1 ∈ ball (0 : ℂ) η_5b ∧
      AnalyticAt ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
        storedMoser (Yd v.1 v.2.1) i false v.2.2) u ∧
      AnalyticAt ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
        Yd v.1 v.2.1 (.moserMultiplier i false) v.2.2) u ∧
      Yd u.1 u.2.1 (.moserMultiplier i false) u.2.2 ≠ 0 ∧
      storedMoser (Yd u.1 u.2.1) i false u.2.2 ∈ canonChart R_hit (P.physicalChart i)}
  have hU_bo : IsOpen U_b := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨hu1, hu2, huM, huμ, huμne, huc⟩
    have hcc_open : IsOpen (canonChart R_hit (P.physicalChart i)) := by
      have hb : Continuous (hitBase (P.physicalChart i)) := by
        refine continuous_pi fun p => ?_
        unfold hitBase
        split_ifs <;> [exact continuous_const; exact continuous_apply 0;
          exact continuous_apply 1; exact continuous_apply 2]
      exact (isOpen_lt hb.norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))
    filter_upwards [(hU₀o.preimage continuous_fst).mem_nhds hu1,
      (isOpen_ball.preimage (continuous_fst.comp continuous_snd)).mem_nhds hu2,
      (isOpen_analyticAt ℂ _).mem_nhds huM,
      (isOpen_analyticAt ℂ _).mem_nhds huμ,
      huμ.continuousAt.eventually_ne huμne,
      huM.continuousAt.preimage_mem_nhds (hcc_open.mem_nhds huc)] with v hv1 hv2 hv3 hv4 hv5 hv6
    exact ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩
  let Wopen : Set ((GenerationParam k × ℂ × P9Pt) × ℂ) :=
    {v | v.1 ∈ U_b ∧ v.2 ∈ ball (0 : ℂ) T_hit ∧
      an20PhysRay P.physicalChart (fun x => F_hit ((v.1.1, v.1.2.1), x))
        (fun x w s => γ_hit ((v.1.1, v.1.2.1), x, w, s)) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2 ∈ ball (0 : MPt) ρE ∧
      E4 ((v.1.1, v.1.2.1),
        an20PhysRay P.physicalChart (fun x => F_hit ((v.1.1, v.1.2.1), x))
          (fun x w s => γ_hit ((v.1.1, v.1.2.1), x, w, s)) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2) ∈ ball (0 : MPt) ρE}
  have hWopen : IsOpen Wopen := by
    rw [isOpen_iff_mem_nhds]
    intro v ⟨hvU, hvt, hvγ, hvE⟩
    have hrayA := (b5b2_physRay_analyticAt hU₀U₁ hη hHitFlow Yd i hvU.1 hvU.2.1 hvU.2.2.1
      hvU.2.2.2.2.2).2 v.2 (mem_ball_zero_iff.mp hvt)
    have hargC : ContinuousAt (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (fun x => F_hit ((w.1.1, w.1.2.1), x))
            (fun x u s => γ_hit ((w.1.1, w.1.2.1), x, u, s)) (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2)) v :=
      (((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))).continuousAt).prodMk hrayA.continuousAt
    have hE4C : ContinuousAt (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        E4 ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (fun x => F_hit ((w.1.1, w.1.2.1), x))
            (fun x u s => γ_hit ((w.1.1, w.1.2.1), x, u, s)) (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2)) v :=
      (hE4A _ ⟨⟨hvU.1, hvU.2.1⟩, hvγ⟩).continuousAt.comp hargC
    filter_upwards [(hU_bo.preimage continuous_fst).mem_nhds hvU,
      (isOpen_ball.preimage continuous_snd).mem_nhds hvt,
      hrayA.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hvγ),
      hE4C.preimage_mem_nhds (isOpen_ball.mem_nhds hvE)] with w hw1 hw2 hw3 hw4
    exact ⟨hw1, hw2, hw3, hw4⟩
  have htube_sub : ({q} : Set _) ×ˢ closedBall (0 : ℂ) ρX ⊆ Wopen := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    have huq : u = q := hu; subst huq
    exact ⟨⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩,
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt hρXT),
      (hq.2.2.2.2.2.2 t ht).1, (hq.2.2.2.2.2.2 t ht).2⟩
  obtain ⟨U₁', V₁', hU₁o, -, hqU₁, hρV₁, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) ρX) hWopen htube_sub
  filter_upwards [(hU₁o.inter hU_bo).mem_nhds
      ⟨hqU₁ (mem_singleton q), ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩⟩]
    with u ⟨hu1, hu0⟩
  refine ⟨hu0.1, hu0.2.1, hu0.2.2.1, hu0.2.2.2.1, hu0.2.2.2.2.1, hu0.2.2.2.2.2, fun t ht => ?_⟩
  have hmemW := hUV (show (u, t) ∈ U₁' ×ˢ V₁' from ⟨hu1, hρV₁ ht⟩)
  exact ⟨hmemW.2.2.1, hmemW.2.2.2⟩

private theorem b5b2_mem_Omegac_of_40 (estH : T_4_2_hit_estimates)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {U₀ U₁ : Set (GenerationParam k)} {η₁ η_5b ρ₀ R_hit T_hit δ₁ ρE : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt}
    (hU₀o : IsOpen U₀) (hU₀U₁ : U₀ ⊆ U₁) (hη : η_5b ≤ η₁)
    (hHitFlow : IsOffshellHitFlow P a U₁ η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr)
    (hδ₁ : 0 < δ₁) (h40R : 40 * δ₁ < R_hit) (h600T : 600 * δ₁ < T_hit) (h5084E : 5084 * δ₁ < ρE)
    (hE4A : AnalyticOnNhd ℂ E4 ((U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ ball (0 : MPt) ρE))
    (hE4bd : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE, ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖)
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (i : K5Chart) {p : GenerationParam k} (hp : p ∈ U₀) {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) η_5b)
    {z : P9Pt}
    (hMA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      storedMoser (Yd u.1 u.2.1) i false u.2.2) (p, ε, z))
    (hμA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      Yd u.1 u.2.1 (.moserMultiplier i false) u.2.2) (p, ε, z))
    (hμ0 : Yd p ε (.moserMultiplier i false) z ≠ 0)
    (h40 : storedMoser (Yd p ε) i false z ∈ canonChart (40 * δ₁) (P.physicalChart i)) :
    (p, ε, z) ∈ interior (b5b2_GoodC P U₀ η_5b R_hit (600 * δ₁) ρE F_hit γ_hit E4 Yd i) := by
  have hflow := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hU₀U₁ hp, ball_subset_ball hη hε⟩).1
  have hest := estH (g_off p ε) (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
    ρ₀ R_hit 5 T_hit hflow
  have hccR : storedMoser (Yd p ε) i false z ∈ canonChart R_hit (P.physicalChart i) :=
    ⟨h40.1.trans h40R, h40.2.1, h40.2.2⟩
  have hk3 := hest.1 (P.physicalChart i) (storedMoser (Yd p ε) i false z) hccR.1 hccR.2.1 hccR.2.2
  refine b5b2_goodC_mem_interior hU₀o hU₀U₁ hη h600T hHitFlow hE4A Yd i
    ⟨hp, hε, hMA, hμA, hμ0, hccR, fun t ht => ?_⟩
  have ht_le : ‖t‖ ≤ 600 * δ₁ := mem_closedBall_zero_iff.mp ht
  have htT : ‖t‖ < T_hit := ht_le.trans_lt h600T
  have hpos := hest.2.1 _ _ t hccR.1 hk3.2.2 htT
  have hγ_norm : ‖an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
      (fun x v s => γ_hit ((p, ε), x, v, s)) (Yd p ε) i z t‖ < 2542 * δ₁ := by
    set x₀ := hitBase (P.physicalChart i) (storedMoser (Yd p ε) i false z)
    set k₀ := canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i) (storedMoser (Yd p ε) i false z)
    have e : γ_hit ((p, ε), x₀, k₀, t) = (γ_hit ((p, ε), x₀, k₀, t) - x₀ - t • k₀) + x₀ + t • k₀ := by abel
    have hA := norm_add_le ((γ_hit ((p, ε), x₀, k₀, t) - x₀ - t • k₀) + x₀) (t • k₀)
    have hB := norm_add_le (γ_hit ((p, ε), x₀, k₀, t) - x₀ - t • k₀) x₀
    rw [norm_smul] at hA
    have h1 : ‖γ_hit ((p, ε), x₀, k₀, t)‖ ≤ ‖t‖ / 100 + ‖x₀‖ + ‖t‖ * ‖k₀‖ := by rw [e]; linarith
    have h2 : ‖t‖ * ‖k₀‖ ≤ (600 * δ₁) * (104 / 25) :=
      mul_le_mul ht_le hk3.1 (norm_nonneg _) (by positivity)
    show ‖γ_hit ((p, ε), x₀, k₀, t)‖ < 2542 * δ₁
    linarith [h40.1]
  have hγ_ρE : an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
      (fun x v s => γ_hit ((p, ε), x, v, s)) (Yd p ε) i z t ∈ ball (0 : MPt) ρE :=
    mem_ball_zero_iff.mpr (by linarith)
  have hE_ρE : E4 ((p, ε), an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
      (fun x v s => γ_hit ((p, ε), x, v, s)) (Yd p ε) i z t) ∈ ball (0 : MPt) ρE := by
    rw [mem_ball_zero_iff]
    have hb := hE4bd p hp ε hε _ hγ_ρE
    linarith
  exact ⟨hγ_ρE, hE_ρE⟩

private def b5b2_GoodP {k : ℕ} (P : GenerationPresentation) (U₀ : Set (GenerationParam k))
    (η_5b R_hit δ Rd m ρ ρX ρE : ℝ)
    (F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
    (γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
    (E4 : (GenerationParam k × ℂ) × MPt → MPt)
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) :
    Set (GenerationParam k × ℂ × P9Pt) :=
  {q | q ∈ interior (b5b2_GoodC P U₀ η_5b R_hit ρX ρE F_hit γ_hit E4 Yd i) ∧
    q.2.2 ∈ thickening m (k5Tube δ Rd) ∧
    1 / 50 < ‖canonDir (fun x => F_hit ((q.1, q.2.1), x)) (P.physicalChart i)
      (storedMoser (Yd q.1 q.2.1) i false q.2.2)
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ ∧
    ‖hitBase (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ < ρ / 100 ∧
    AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      ((cu u.1 u.2.1 i j u.2.2 : ℂˣ) : ℂ)) q}

private theorem b5b2_goodP_mem_interior {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {U₀ U₁ : Set (GenerationParam k)} {η₁ η_5b ρ₀ R_hit T_hit δ Rd m ρ ρX ρE : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt}
    (hU₀U₁ : U₀ ⊆ U₁) (hη : η_5b ≤ η₁)
    (hHitFlow : IsOffshellHitFlow P a U₁ η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr)
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart)
    {q : GenerationParam k × ℂ × P9Pt}
    (hq : q ∈ b5b2_GoodP P U₀ η_5b R_hit δ Rd m ρ ρX ρE F_hit γ_hit E4 Yd cu i j) :
    q ∈ interior (b5b2_GoodP P U₀ η_5b R_hit δ Rd m ρ ρX ρE F_hit γ_hit E4 Yd cu i j) := by
  obtain ⟨hqΩ, hqz, hkb, hx0, hcuA⟩ := hq
  rw [mem_interior_iff_mem_nhds]
  have hqC := interior_subset hqΩ
  have hkA := (b5b2_physRay_analyticAt hU₀U₁ hη hHitFlow Yd i hqC.1 hqC.2.1 hqC.2.2.1
    hqC.2.2.2.2.2.1).1
  have hbaseA := b5b2_hitBase_analyticAt (P.physicalChart i) hqC.2.2.1
  filter_upwards [isOpen_interior.mem_nhds hqΩ,
    (isOpen_thickening.preimage (continuous_snd.comp continuous_snd)).mem_nhds hqz,
    ((b5b2_apply_analyticAt hkA (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)).continuousAt.norm).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hkb),
    ((b5b2_apply_analyticAt hbaseA (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)).continuousAt.norm).preimage_mem_nhds
      (isOpen_Iio.mem_nhds hx0),
    (isOpen_analyticAt ℂ _).mem_nhds hcuA] with u hu1 hu2 hu3 hu4 hu5
  exact ⟨hu1, hu2, hu3, hu4, hu5⟩

private theorem b5b2_k5Tube_isOpen (nR dR : ℝ) : IsOpen (k5Tube nR dR) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

/-! ### Part 6: Joint analyticity across all 14 components + 0-parameter slice -/

private theorem b5b2_opt_analytic_on_omega
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E}
    (au cu : E → ℂ) (Fmat : E → Matrix (Fin 2) (Fin 2) ℂ)
    (hau : AnalyticOnNhd ℂ au Ω) (haune : ∀ q ∈ Ω, au q ≠ 0)
    (hcu : AnalyticOnNhd ℂ cu Ω) (hcune : ∀ q ∈ Ω, cu q ≠ 0)
    (hF : ∀ r' c', AnalyticOnNhd ℂ (fun q => Fmat q r' c') Ω)
    (hFdet : ∀ q ∈ Ω, (!![(1 : ℂ), 0; 0, (au q)⁻¹] * Fmat q * !![(1 : ℂ), 0; 0, au q]).det = 1) :
    let Mopt : E → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
      !![(1 : ℂ), 0; 0, cu q] * (!![(1 : ℂ), 0; 0, (au q)⁻¹] * Fmat q * !![(1 : ℂ), 0; 0, au q])
    ∀ (inv : Bool) (a' b' : Fin 2), AnalyticOnNhd ℂ (fun q => if inv then (Mopt q)⁻¹ a' b' else Mopt q a' b') Ω := by
  intro Mopt inv a' b'
  have hau_inv : AnalyticOnNhd ℂ (fun q => (au q)⁻¹) Ω := fun q hq => (hau q hq).inv (haune q hq)
  have h1 : ∀ r' c', AnalyticOnNhd ℂ (fun q => (!![(1 : ℂ), 0; 0, (au q)⁻¹] * Fmat q) r' c') Ω :=
    b5b2_mul_entry (fun q => !![(1 : ℂ), 0; 0, (au q)⁻¹]) Fmat (b5b2_diag_entry _ hau_inv) hF
  have h2 : ∀ r' c', AnalyticOnNhd ℂ
      (fun q => (!![(1 : ℂ), 0; 0, (au q)⁻¹] * Fmat q * !![(1 : ℂ), 0; 0, au q]) r' c') Ω :=
    b5b2_mul_entry (fun q => !![(1 : ℂ), 0; 0, (au q)⁻¹] * Fmat q) (fun q => !![(1 : ℂ), 0; 0, au q])
      h1 (b5b2_diag_entry _ hau)
  have hM : ∀ r' c', AnalyticOnNhd ℂ (fun q => Mopt q r' c') Ω :=
    b5b2_mul_entry (fun q => !![(1 : ℂ), 0; 0, cu q])
      (fun q => !![(1 : ℂ), 0; 0, (au q)⁻¹] * Fmat q * !![(1 : ℂ), 0; 0, au q])
      (b5b2_diag_entry _ hcu) h2
  have hdet : ∀ q ∈ Ω, (Mopt q).det ≠ 0 := by
    intro q hq
    show (!![(1 : ℂ), 0; 0, cu q] *
      (!![(1 : ℂ), 0; 0, (au q)⁻¹] * Fmat q * !![(1 : ℂ), 0; 0, au q])).det ≠ 0
    rw [Matrix.det_mul, hFdet q hq, Matrix.det_fin_two_of]
    simpa using hcune q hq
  cases inv
  · simpa using hM a' b'
  · simpa using b5b2_inv_entry Mopt hM hdet a' b'

private theorem b5b2_stored_analytic_all
    (est : T_4_2_hit_estimates) (hClockFam : T_6_2_an18_clock_family)
    {k : ℕ} {P : GenerationPresentation} (present : IsGenerationPresentation P)
    {a : GenerationInput k} {U₀ U₁ : Set (GenerationParam k)}
    (hU₀o : IsOpen U₀) (hU₀U₁ : U₀ ⊆ U₁)
    {η₁ ρ₀ R_hit T_hit η_5b δ Rd r rg aff δ₁ R₁ η m ρ ρX r_ode ρE nR dR : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {Ω_m : Set (GenerationParam k × ℂ)}
    {M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt}
    {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    {F_0 : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (hHitFlow : IsOffshellHitFlow P a U₁ η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr)
    (hM_an : ∀ i, AnalyticOnNhd ℂ (M i) (Ω_m ×ˢ k5Tube nR dR))
    (hμ_an : ∀ i, AnalyticOnNhd ℂ (μ i) (Ω_m ×ˢ k5Tube nR dR))
    (hη_5b : 0 < η_5b) (hη_le : η_5b ≤ η₁) (hU₀m : U₀ ×ˢ ball (0 : ℂ) η_5b ⊆ Ω_m)
    (hδ : 0 < δ) (hRd : 1 < Rd) (hm : 0 < m) (hδ₁ : 0 < δ₁) (hR₁ : R₁ ≤ 65 / 64)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hρ_eq : ρ = 200 * δ₁) (hρX_eq : ρX = 600 * δ₁) (h300 : 300 * δ₁ ≤ r_ode)
    (hδ₁R : δ₁ ≤ R_hit) (h40R : 40 * δ₁ < R_hit) (h600T : 600 * δ₁ < T_hit) (h5084E : 5084 * δ₁ < ρE)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hF0_an : ∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
      F_0 i v a' b') (((U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) r_ode))
    (hE4A : AnalyticOnNhd ℂ E4 ((U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ ball (0 : MPt) ρE))
    (hdensA : AnalyticOnNhd ℂ dens ((U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ ball (0 : MPt) ρE))
    (hE4bd : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE,
      ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧ ‖dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2)
    (hmo : ∀ i inv q, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moser i inv q) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.moser i inv q))))
    (hmm : ∀ i inv, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moserMultiplier i inv) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.moserMultiplier i inv))))
    (hcon : ∀ i j q, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.contact i j q) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.contact i j q))))
    (hmul : ∀ i j inv, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.multiplier i j inv) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.multiplier i j inv))))
    (hgr : ∀ i, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × (MPt × K5Dir) => Y_base v.1 v.2.1 (.graph i) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.graph i))))
    (hgb : ∀ i, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
        Y_base v.1 v.2.1 (.graphBeforeEvaluation i) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.graphBeforeEvaluation i))))
    (hgd : ∀ i q, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
        Y_base v.1 v.2.1 (.graphDirectionInverse i q) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.graphDirectionInverse i q))))
    (hevA : ∀ inv q, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.evaluation inv q) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.evaluation inv q))))
    (hde : ∀ inv, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.density inv) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent (.density inv))))
    (hFu_det1 : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ w ∈ launchPhysicalTube δ₁ R₁,
      ∀ a_u : ℂ, a_u ≠ 0 → ∀ u : ℂ, ‖u‖ < ‖a_u‖ * ρX / 2 →
        (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i (((p, ε), w), u / a_u) * !![(1 : ℂ), 0; 0, a_u]).det = 1)
    (hK5nR : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ k5Tube nR dR,
      storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
      Y_base p ε (.moserMultiplier i false) z = μ i ((p, ε), z) ∧
      Y_base p ε (.moserMultiplier i false) z ≠ 0)
    (hThk : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
      storedMoser (Y_base p ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base p ε (.moserMultiplier i false) z ≠ 0)
    (hEvEq : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base p ε) false x = E4 ((p, ε), x) ∧
      Y_base p ε (.density false) x = dens ((p, ε), x))
    (hOv : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
      (i.2 ≠ j.2 → 1 / 2 < ‖M i ((p, ε), z) 3‖) ∧
      (i.1 ≠ j.1 → 1 / 2 < ‖M i ((p, ε), z) 4‖) ∧
      storedPoint (Y_base p ε) i j z ∈ k5Tube nR dR ∧
      Y_base p ε (.multiplier i j false) z ≠ 0 ∧
      storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j z) =
        hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          T_hit R_hit P.physicalChart i j (storedMoser (Y_base p ε) i false z))
    (hZStar : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i j,
      storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j b5b2_zStar) =
        generationFlatToPhysical b5b2_zStar ∧
      storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j b5b2_zStarNeg) =
        generationFlatToPhysical b5b2_zStarNeg) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
    let X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt := fun p ε =>
      an20Ray P.physicalChart (fun x => F_hit ((p, ε), x))
        (fun x v t => γ_hit ((p, ε), x, v, t)) (Y_base p ε) ρX
    let τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun p ε =>
      an49HypHitTime P.physicalChart (fun x => F_hit ((p, ε), x))
        (fun x v t => γ_hit ((p, ε), x, v, t)) ρ (Y_base p ε)
    let Fu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
      fun p ε i _ z u =>
        !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base p ε) i z)⁻¹] *
          F_0 i (((p, ε), M i ((p, ε), z)), u / an20ChartUnit (Y_base p ε) i z) *
          !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base p ε) i z]
    let cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ := fun p ε i j z =>
      if h : Y_base p ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h
    let Y : GenerationParam k → ℂ → StoredRayTuple ℂ := fun p ε =>
      an17Optics (Y_base p ε) (X p ε) (τ p ε) (Fu p ε) (cu p ε)
    (∀ s, StoredRayAnalyticOn U₀ 0 D Y s) ∧
    (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i j a' b',
      DifferentiableOn ℂ (fun z => storedOptical (Y p ε) i j false z a' b')
        (thickening m (launchOverlapCore δ Rd η i j))) := by
  intro D X τ Fu cu Y
  have hρ : 0 < ρ := by linarith
  have hρX0 : 0 < ρX := by linarith
  have hρρX : ρ ≤ ρX := by linarith
  have h0ball : closedBall (0 : ℂ) 0 ⊆ ball (0 : ℂ) η_5b := fun ε hε =>
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hε) hη_5b)
  let Ωc : K5Chart → Set (GenerationParam k × ℂ × P9Pt) :=
    fun i => interior (b5b2_GoodC P U₀ η_5b R_hit ρX ρE F_hit γ_hit E4 Y_base i)
  let Ω : K5Chart → K5Chart → Set (GenerationParam k × ℂ × P9Pt) :=
    fun i j => interior (b5b2_GoodP P U₀ η_5b R_hit δ Rd m ρ ρX ρE F_hit γ_hit E4 Y_base cu i j)
  have hΩsub : ∀ i j, Ω i j ⊆ Ωc i := fun i j _ h => (interior_subset h).1
  -- Φ, rate, and chart unit on Ωc i
  have hΦ : ∀ i, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      Y_base v.1.1 v.1.2.1 (.density false) (storedEval (Y_base v.1.1 v.1.2.1) false
        (an20PhysRay P.physicalChart (fun x => F_hit ((v.1.1, v.1.2.1), x))
          (fun x w s => γ_hit ((v.1.1, v.1.2.1), x, w, s)) (Y_base v.1.1 v.1.2.1) i v.1.2.2 v.2)))
      (Ωc i ×ˢ ball (0 : ℂ) ρX) := by
    intro i v ⟨hv1, hv2⟩
    have hqC := interior_subset hv1
    have ht_cl : v.2 ∈ closedBall (0 : ℂ) ρX := ball_subset_closedBall hv2
    have htT : ‖v.2‖ < T_hit := (mem_ball_zero_iff.mp hv2).trans (by linarith)
    have hrayA := (b5b2_physRay_analyticAt hU₀U₁ hη_le hHitFlow Y_base i hqC.1 hqC.2.1 hqC.2.2.1
      hqC.2.2.2.2.2.1).2 v.2 htT
    have hq1 : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ => w.1.1) v :=
      analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
    have hq21 : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ => w.1.2.1) v :=
      (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd).comp (f := Prod.fst) analyticAt_fst
    have hE4_at : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        E4 ((w.1.1, w.1.2.1), an20PhysRay P.physicalChart (fun x => F_hit ((w.1.1, w.1.2.1), x))
          (fun x u s => γ_hit ((w.1.1, w.1.2.1), x, u, s)) (Y_base w.1.1 w.1.2.1) i w.1.2.2 w.2)) v :=
      (hE4A _ ⟨⟨hqC.1, hqC.2.1⟩, (hqC.2.2.2.2.2.2 v.2 ht_cl).1⟩).comp
        (f := fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
          ((w.1.1, w.1.2.1), an20PhysRay P.physicalChart (fun x => F_hit ((w.1.1, w.1.2.1), x))
            (fun x u s => γ_hit ((w.1.1, w.1.2.1), x, u, s)) (Y_base w.1.1 w.1.2.1) i w.1.2.2 w.2))
        ((hq1.prod hq21).prod hrayA)
    have hdens_at : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        dens ((w.1.1, w.1.2.1), E4 ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (fun x => F_hit ((w.1.1, w.1.2.1), x))
            (fun x u s => γ_hit ((w.1.1, w.1.2.1), x, u, s)) (Y_base w.1.1 w.1.2.1) i w.1.2.2 w.2))) v :=
      (hdensA _ ⟨⟨hqC.1, hqC.2.1⟩, (hqC.2.2.2.2.2.2 v.2 ht_cl).2⟩).comp
        (f := fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
          ((w.1.1, w.1.2.1), E4 ((w.1.1, w.1.2.1),
            an20PhysRay P.physicalChart (fun x => F_hit ((w.1.1, w.1.2.1), x))
              (fun x u s => γ_hit ((w.1.1, w.1.2.1), x, u, s)) (Y_base w.1.1 w.1.2.1) i w.1.2.2 w.2)))
        ((hq1.prod hq21).prod hE4_at)
    refine hdens_at.congr ?_
    filter_upwards [((isOpen_interior.prod isOpen_ball).mem_nhds ⟨hv1, hv2⟩)] with w hw
    have hwC := interior_subset hw.1
    rw [(hEvEq w.1.1 hwC.1 w.1.2.1 hwC.2.1 _).1, (hEvEq w.1.1 hwC.1 w.1.2.1 hwC.2.1 _).2]
  have hh : ∀ i, DifferentiableOn ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      an20Rate (Y_base v.1.1 v.1.2.1)
        (an20PhysRay P.physicalChart (fun x => F_hit ((v.1.1, v.1.2.1), x))
          (fun x w s => γ_hit ((v.1.1, v.1.2.1), x, w, s)) (Y_base v.1.1 v.1.2.1) i v.1.2.2) v.2)
      (Ωc i ×ˢ ball (0 : ℂ) ρX) := fun i v hv =>
    ((hΦ i v hv).pow 2).differentiableAt.differentiableWithinAt
  have hhb : ∀ i, ∀ q ∈ Ωc i, ∀ t ∈ ball (0 : ℂ) ρX,
      ‖an20Rate (Y_base q.1 q.2.1)
          (an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
            (fun x w s => γ_hit ((q.1, q.2.1), x, w, s)) (Y_base q.1 q.2.1) i q.2.2) t - 1‖ ≤ 1 / 2 := by
    intro i q hq t ht
    have hqC := interior_subset hq
    unfold an20Rate
    rw [(hEvEq q.1 hqC.1 q.2.1 hqC.2.1 _).1, (hEvEq q.1 hqC.1 q.2.1 hqC.2.1 _).2]
    exact (hE4bd q.1 hqC.1 q.2.1 hqC.2.1 _ (hqC.2.2.2.2.2.2 t (ball_subset_closedBall ht)).2).2.le
  have hu : ∀ i, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      an20ChartUnit (Y_base q.1 q.2.1) i q.2.2) (Ωc i) := fun i q hq =>
    analyticAt_const.mul (interior_subset hq).2.2.2.1
  have hune : ∀ i, ∀ q ∈ Ωc i, an20ChartUnit (Y_base q.1 q.2.1) i q.2.2 ≠ 0 := fun i q hq =>
    mul_ne_zero (b5b2_sign_ne i) (interior_subset hq).2.2.2.2.1
  -- Cauchy jet analyticity and nonvanishing on Ωc i
  have hjet : ∀ i, (∀ b : Fin 2, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      an17Jet (Y_base q.1 q.2.1) (X q.1 q.2.1) i q.2.2 b) (Ωc i)) ∧
      (∀ q ∈ Ωc i, an17Jet (Y_base q.1 q.2.1) (X q.1 q.2.1) i q.2.2 0 ≠ 0) := fun i =>
    b5b2_rayJet_family_ne hClockFam isOpen_interior hρX0
      (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        Y_base v.1.1 v.1.2.1 (.density false) (storedEval (Y_base v.1.1 v.1.2.1) false
          (an20PhysRay P.physicalChart (fun x => F_hit ((v.1.1, v.1.2.1), x))
            (fun x w s => γ_hit ((v.1.1, v.1.2.1), x, w, s)) (Y_base v.1.1 v.1.2.1) i v.1.2.2 v.2)))
      (hΦ i) _ (hh i) (hhb i) (fun _ _ _ _ => rfl) _ (hu i) (hune i)
  -- Subsets U₀ ×ˢ (ball 0 η_5b ×ˢ ...) ⊆ Ωc i and Ω i j
  have hsubC : ∀ i, U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ thickening m (k5Tube δ Rd)) ⊆ Ωc i := by
    rintro i ⟨p, ε, z⟩ ⟨hp, hε, hz⟩
    have hMA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        storedMoser (Y_base u.1 u.2.1) i false u.2.2) (p, ε, z) :=
      AnalyticAt.pi fun s => hmo i false s (p, ε, z) ⟨hp, hε, hz⟩
    have hμA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        Y_base u.1 u.2.1 (.moserMultiplier i false) u.2.2) (p, ε, z) :=
      hmm i false (p, ε, z) ⟨hp, hε, hz⟩
    have hcc := hcanon (P.physicalChart i) (hThk p hp ε hε i z hz).2.1
    have h40 : storedMoser (Y_base p ε) i false z ∈ canonChart (40 * δ₁) (P.physicalChart i) :=
      ⟨by linarith [hcc.1], hcc.2.1, hcc.2.2⟩
    have hmem := b5b2_mem_Omegac_of_40 est hU₀o hU₀U₁ hη_le hHitFlow hδ₁ h40R h600T h5084E hE4A
      (fun p' hp' ε' hε' y hy => (hE4bd p' hp' ε' hε' y hy).1) Y_base i hp hε hMA hμA
      (hThk p hp ε hε i z hz).2.2 h40
    simpa only [← hρX_eq] using hmem
  have hsubOv : ∀ i j, U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ thickening m (launchOverlapCore δ Rd η i j)) ⊆ Ω i j := by
    rintro i j ⟨p, ε, z⟩ ⟨hp, hε, hz⟩
    have hzt : z ∈ thickening m (k5Tube δ Rd) := thickening_subset_of_subset m (fun _ hx => hx.1) hz
    have hΩc_mem : (p, ε, z) ∈ Ωc i := hsubC i ⟨hp, hε, hzt⟩
    have hflow := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hU₀U₁ hp, ball_subset_ball hη_le hε⟩).1
    have hthk := hThk p hp ε hε i z hzt
    have hptube := hthk.2.1
    have hcc := hcanon (P.physicalChart i) hptube
    have hov := hOv p hp ε hε i j z hz
    have hkb_pt : 1 / 50 < ‖canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i)
        (storedMoser (Y_base p ε) i false z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ := by
      refine b5b2_dir_lower present hflow i j (hcc.1.trans_le hδ₁R)
        (hptube.2.2.2.1.trans_le hR₁) (hptube.2.2.2.2.trans_le hR₁) ?_ ?_
      · rw [hthk.1]; exact hov.1
      · rw [hthk.1]; exact hov.2.1
    have hx0_pt : ‖hitBase (P.physicalChart i) (storedMoser (Y_base p ε) i false z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ < ρ / 100 := by
      have h1 := (norm_le_pi_norm (hitBase (P.physicalChart i) (storedMoser (Y_base p ε) i false z))
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)).trans_lt hcc.1
      linarith
    have hcuA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        ((cu u.1 u.2.1 i j u.2.2 : ℂˣ) : ℂ)) (p, ε, z) := by
      have hmA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
          Y_base u.1 u.2.1 (.multiplier i j false) u.2.2) (p, ε, z) :=
        hmul i j false (p, ε, z) ⟨hp, hε, hz⟩
      refine hmA.congr ?_
      filter_upwards [hmA.continuousAt.eventually_ne hov.2.2.2.1] with u hu
      simp only [cu, hu, ↓reduceDIte, Units.val_mk0]
    exact b5b2_goodP_mem_interior hU₀U₁ hη_le hHitFlow Y_base cu i j
      ⟨hΩc_mem, hzt, hkb_pt, hx0_pt, hcuA⟩
  -- Hyperplane hit time & root membership on Ω i j
  have hτ_fam : ∀ i j, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      τ q.1 q.2.1 i j q.2.2) (Ω i j) ∧
      ∀ q ∈ Ω i j, Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
        an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
          (fun x w t => γ_hit ((q.1, q.2.1), x, w, t)) (Y_base q.1 q.2.1) i q.2.2 s
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈ ball (0 : ℂ) ρ := by
    intro i j
    have hγ : AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20PhysRay P.physicalChart (fun x => F_hit ((v.1.1, v.1.2.1), x))
          (fun x w s => γ_hit ((v.1.1, v.1.2.1), x, w, s)) (Y_base v.1.1 v.1.2.1) i v.1.2.2 v.2
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)) (Ω i j ×ˢ ball (0 : ℂ) ρ) := by
      intro v ⟨hv1, hv2⟩
      have hqC := interior_subset (hΩsub i j hv1)
      have htT : ‖v.2‖ < T_hit := by have := mem_ball_zero_iff.mp hv2; linarith
      exact b5b2_apply_analyticAt
        ((b5b2_physRay_analyticAt hU₀U₁ hη_le hHitFlow Y_base i hqC.1 hqC.2.1 hqC.2.2.1
          hqC.2.2.2.2.2.1).2 v.2 htT) _
    have hk : AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        canonDir (fun x => F_hit ((q.1, q.2.1), x)) (P.physicalChart i)
          (storedMoser (Y_base q.1 q.2.1) i false q.2.2)
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)) (Ω i j) := by
      intro q hq
      have hqC := interior_subset (hΩsub i j hq)
      exact b5b2_apply_analyticAt
        (b5b2_physRay_analyticAt hU₀U₁ hη_le hHitFlow Y_base i hqC.1 hqC.2.1 hqC.2.2.1
          hqC.2.2.2.2.2.1).1 _
    have hder : ∀ q ∈ Ω i j, ∀ t ∈ ball (0 : ℂ) ρ,
        ‖deriv (fun s => an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
            (fun x w t' => γ_hit ((q.1, q.2.1), x, w, t')) (Y_base q.1 q.2.1) i q.2.2 s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)) t -
          canonDir (fun x => F_hit ((q.1, q.2.1), x)) (P.physicalChart i)
            (storedMoser (Y_base q.1 q.2.1) i false q.2.2)
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ ≤ 1 / 100 := by
      intro q hq t ht
      have hqC := interior_subset (hΩsub i j hq)
      have hflow := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 (q.1, q.2.1) ⟨hU₀U₁ hqC.1, ball_subset_ball hη_le hqC.2.1⟩).1
      have hc := hqC.2.2.2.2.2.1
      have hkK := hflow.2.2.2.2.2.2.2.1 (P.physicalChart i)
        (hitBase (P.physicalChart i) (storedMoser (Y_base q.1 q.2.1) i false q.2.2))
        (hitDir (storedMoser (Y_base q.1 q.2.1) i false q.2.2)) hc.1 hc.2.1 hc.2.2
      have htT : ‖t‖ < T_hit := by have := mem_ball_zero_iff.mp ht; linarith
      have hrayA := (b5b2_physRay_analyticAt hU₀U₁ hη_le hHitFlow Y_base i hqC.1 hqC.2.1 hqC.2.2.1 hc).2 t htT
      have hΓd : DifferentiableAt ℂ (an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
          (fun x w s => γ_hit ((q.1, q.2.1), x, w, s)) (Y_base q.1 q.2.1) i q.2.2) t :=
        (hrayA.comp (f := fun s : ℂ => (q, s)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      let ν : Index := (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
      have hproj : HasDerivAt (fun s => an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
            (fun x w t' => γ_hit ((q.1, q.2.1), x, w, t')) (Y_base q.1 q.2.1) i q.2.2 s ν)
          (deriv (an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
            (fun x w t' => γ_hit ((q.1, q.2.1), x, w, t')) (Y_base q.1 q.2.1) i q.2.2) t ν) t :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) ν).hasFDerivAt.comp_hasDerivAt
          t hΓd.hasDerivAt
      rw [hproj.deriv]
      exact (norm_le_pi_norm _ ν).trans (hflow.2.2.2.2.2.2.2.2.2.2.2.1 _ _ t hc.1 hkK htT).1
    have hx0 : ∀ q ∈ Ω i j, ‖an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
        (fun x w s => γ_hit ((q.1, q.2.1), x, w, s)) (Y_base q.1 q.2.1) i q.2.2 0
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ < ρ / 100 := by
      intro q hq
      have hqP := interior_subset hq
      have hqC := interior_subset hqP.1
      have hflow := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 (q.1, q.2.1) ⟨hU₀U₁ hqC.1, ball_subset_ball hη_le hqC.2.1⟩).1
      have hc := hqC.2.2.2.2.2.1
      have hkK := hflow.2.2.2.2.2.2.2.1 (P.physicalChart i)
        (hitBase (P.physicalChart i) (storedMoser (Y_base q.1 q.2.1) i false q.2.2))
        (hitDir (storedMoser (Y_base q.1 q.2.1) i false q.2.2)) hc.1 hc.2.1 hc.2.2
      have hinit : an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
          (fun x w s => γ_hit ((q.1, q.2.1), x, w, s)) (Y_base q.1 q.2.1) i q.2.2 0 =
          hitBase (P.physicalChart i) (storedMoser (Y_base q.1 q.2.1) i false q.2.2) :=
        (hflow.2.2.2.2.2.2.1.2 _ _ hc.1 hkK).1
      rw [hinit]
      exact hqP.2.2.2.1
    exact b5b2_hypHitTime_family hClockFam isOpen_interior hρ hρρX
      (fun q : GenerationParam k × ℂ × P9Pt => fun x w s => γ_hit ((q.1, q.2.1), x, w, s))
      (fun q => hitBase (P.physicalChart i) (storedMoser (Y_base q.1 q.2.1) i false q.2.2))
      (fun q => canonDir (fun x => F_hit ((q.1, q.2.1), x)) (P.physicalChart i)
        (storedMoser (Y_base q.1 q.2.1) i false q.2.2))
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
      hγ hk (fun _ hq => (interior_subset hq).2.2.1) hder hx0
      _ ((hh i).mono (prod_mono (hΩsub i j) subset_rfl))
      (fun q hq => hhb i q (hΩsub i j hq))
      _ ((hu i).mono (hΩsub i j))
  -- Optical matrix analyticity on Ω i j (via clean b5b2_opt_analytic_on_omega)
  have hopt_Ω : ∀ i j inv a' b', AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      Y q.1 q.2.1 (.optical i j inv a' b') q.2.2) (Ω i j) := by
    intro i j inv a' b'
    have hcu_an : AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        ((cu q.1 q.2.1 i j q.2.2 : ℂˣ) : ℂ)) (Ω i j) :=
      fun _ hq => (interior_subset hq).2.2.2.2
    have hτ_div : ∀ q ∈ Ω i j, ‖τ q.1 q.2.1 i j q.2.2 / an20ChartUnit (Y_base q.1 q.2.1) i q.2.2‖ < 300 * δ₁ := by
      intro q hq
      have hroot := (hτ_fam i j).2 q hq
      have hrootX : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
            (fun x w t => γ_hit ((q.1, q.2.1), x, w, t)) (Y_base q.1 q.2.1) i q.2.2 s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈ ball (0 : ℂ) ρX :=
        ball_subset_ball hρρX hroot
      obtain ⟨-, -, -, hc32, -⟩ := hClockFam.2 isOpen_interior hρX0 _ (hh i) (hhb i)
      let r_eps := Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (fun x => F_hit ((q.1, q.2.1), x))
            (fun x w t => γ_hit ((q.1, q.2.1), x, w, t)) (Y_base q.1 q.2.1) i q.2.2 s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0)
      have hbd : ‖an20Clock1 (an20Rate (Y_base q.1 q.2.1) (an20PhysRay P.physicalChart
            (fun x => F_hit ((q.1, q.2.1), x)) (fun x w t => γ_hit ((q.1, q.2.1), x, w, t))
            (Y_base q.1 q.2.1) i q.2.2)) r_eps‖ ≤ 3 / 2 * ‖r_eps‖ :=
        hc32 q (hΩsub i j hq) r_eps hrootX
      have hane := hune i q (hΩsub i j hq)
      show ‖an20ChartUnit (Y_base q.1 q.2.1) i q.2.2 *
          an20Clock1 (an20Rate (Y_base q.1 q.2.1) (an20PhysRay P.physicalChart
            (fun x => F_hit ((q.1, q.2.1), x)) (fun x w t => γ_hit ((q.1, q.2.1), x, w, t))
            (Y_base q.1 q.2.1) i q.2.2)) r_eps / an20ChartUnit (Y_base q.1 q.2.1) i q.2.2‖ < 300 * δ₁
      rw [mul_div_cancel_left₀ _ hane]
      have hlt : ‖r_eps‖ < ρ := mem_ball_zero_iff.mp hroot
      linarith [hρ_eq]
    have hF0_comp : ∀ r' c', AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        F_0 i (((q.1, q.2.1), M i ((q.1, q.2.1), q.2.2)),
          τ q.1 q.2.1 i j q.2.2 / an20ChartUnit (Y_base q.1 q.2.1) i q.2.2) r' c') (Ω i j) := by
      intro r' c' q hq
      have hqP := interior_subset hq
      have hqC := interior_subset hqP.1
      have hthk := hThk q.1 hqC.1 q.2.1 hqC.2.1 i q.2.2 hqP.2.1
      have h21 : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt => u.2.1) q :=
        analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
      have hMA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt => M i ((u.1, u.2.1), u.2.2)) q := by
        refine hqC.2.2.1.congr ?_
        filter_upwards [isOpen_interior.mem_nhds hq] with u hu
        have huP := interior_subset hu
        have huC := interior_subset huP.1
        exact (hThk u.1 huC.1 u.2.1 huC.2.1 i u.2.2 huP.2.1).1
      have hdivA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
          τ u.1 u.2.1 i j u.2.2 / an20ChartUnit (Y_base u.1 u.2.1) i u.2.2) q :=
        ((hτ_fam i j).1 q hq).div (hu i q (hΩsub i j hq)) (hune i q (hΩsub i j hq))
      have hmem : (((q.1, q.2.1), M i ((q.1, q.2.1), q.2.2)),
          τ q.1 q.2.1 i j q.2.2 / an20ChartUnit (Y_base q.1 q.2.1) i q.2.2) ∈
          ((U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) r_ode :=
        ⟨⟨⟨hqC.1, hqC.2.1⟩, by rw [← hthk.1]; exact hthk.2.1⟩,
          mem_ball_zero_iff.mpr ((hτ_div q hq).trans_le h300)⟩
      exact (hF0_an i r' c' _ hmem).comp
        (f := fun u : GenerationParam k × ℂ × P9Pt =>
          (((u.1, u.2.1), M i ((u.1, u.2.1), u.2.2)),
            τ u.1 u.2.1 i j u.2.2 / an20ChartUnit (Y_base u.1 u.2.1) i u.2.2))
        (((analyticAt_fst.prod h21).prod hMA).prod hdivA)
    have hFdet : ∀ q ∈ Ω i j,
        (!![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base q.1 q.2.1) i q.2.2)⁻¹] *
          F_0 i (((q.1, q.2.1), M i ((q.1, q.2.1), q.2.2)),
            τ q.1 q.2.1 i j q.2.2 / an20ChartUnit (Y_base q.1 q.2.1) i q.2.2) *
          !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base q.1 q.2.1) i q.2.2]).det = 1 := by
      intro q hq
      have hqP := interior_subset hq
      have hqC := interior_subset hqP.1
      have hthk := hThk q.1 hqC.1 q.2.1 hqC.2.1 i q.2.2 hqP.2.1
      have hane := hune i q (hΩsub i j hq)
      have hτ_bd : ‖τ q.1 q.2.1 i j q.2.2‖ < ‖an20ChartUnit (Y_base q.1 q.2.1) i q.2.2‖ * ρX / 2 := by
        have h1 := hτ_div q hq
        rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hane)] at h1
        have ha_pos : 0 < ‖an20ChartUnit (Y_base q.1 q.2.1) i q.2.2‖ := norm_pos_iff.mpr hane
        nlinarith [hρX_eq]
      exact hFu_det1 q.1 hqC.1 q.2.1 hqC.2.1 i (M i ((q.1, q.2.1), q.2.2))
        (by rw [← hthk.1]; exact hthk.2.1) (an20ChartUnit (Y_base q.1 q.2.1) i q.2.2) hane
        (τ q.1 q.2.1 i j q.2.2) hτ_bd
    have hres := b5b2_opt_analytic_on_omega
      (fun q : GenerationParam k × ℂ × P9Pt => an20ChartUnit (Y_base q.1 q.2.1) i q.2.2)
      (fun q : GenerationParam k × ℂ × P9Pt => ((cu q.1 q.2.1 i j q.2.2 : ℂˣ) : ℂ))
      (fun q : GenerationParam k × ℂ × P9Pt =>
        F_0 i (((q.1, q.2.1), M i ((q.1, q.2.1), q.2.2)),
          τ q.1 q.2.1 i j q.2.2 / an20ChartUnit (Y_base q.1 q.2.1) i q.2.2))
      ((hu i).mono (hΩsub i j)) (fun q hq => hune i q (hΩsub i j hq))
      hcu_an (fun q _ => Units.ne_zero _) hF0_comp hFdet inv a' b'
    intro q hq
    refine (hres q hq).congr (Filter.Eventually.of_forall fun u => ?_)
    cases inv <;> rfl
  -- Assemble all 14 StoredRayAnalyticOn cases + open-ball optical differentiability
  have hcau_zero : ∀ i b, StoredRayAnalyticOn U₀ 0 D Y (.cauchy i b) := fun i b =>
    ((hjet i).1 b).mono (fun v hv => hsubC i ⟨hv.1, h0ball hv.2.1, hv.2.2⟩)
  have hopt_zero : ∀ i j inv a' b', StoredRayAnalyticOn U₀ 0 D Y (.optical i j inv a' b') :=
    fun i j inv a' b' => (hopt_Ω i j inv a' b').mono (fun v hv => hsubOv i j ⟨hv.1, h0ball hv.2.1, hv.2.2⟩)
  have hmA : ∀ i j q, ∀ p ∈ U₀, ∀ ε ∈ closedBall (0 : ℂ) 0, ∀ x : P9Pt × ℂ,
      x ∈ D.parent (.affine i j q) → (p, ε, storedPoint (Y_base p ε) i j x.1) ∈ Ωc j := by
    intro i j q p hp ε hε x hx
    have hεb : ε ∈ ball (0 : ℂ) η_5b := h0ball hε
    have hx1 : x.1 ∈ thickening m (launchOverlapCore δ Rd η i j) := (b5b2_an11_hproj i j q x hx).1 0
    have hsp_tube : storedPoint (Y_base p ε) i j x.1 ∈ k5Tube nR dR := (hOv p hp ε hεb i j x.1 hx1).2.2.1
    have hopen_big : IsOpen (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ k5Tube nR dR)) :=
      hU₀o.prod (isOpen_ball.prod (b5b2_k5Tube_isOpen nR dR))
    have hmem_big : (p, ε, storedPoint (Y_base p ε) i j x.1) ∈ U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ k5Tube nR dR) :=
      ⟨hp, hεb, hsp_tube⟩
    have h21 : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt => u.2.1) (p, ε, storedPoint (Y_base p ε) i j x.1) :=
      analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
    have h22 : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt => u.2.2) (p, ε, storedPoint (Y_base p ε) i j x.1) :=
      analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
    have hMA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        storedMoser (Y_base u.1 u.2.1) j false u.2.2) (p, ε, storedPoint (Y_base p ε) i j x.1) := by
      have hMj : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt => M j ((u.1, u.2.1), u.2.2))
          (p, ε, storedPoint (Y_base p ε) i j x.1) :=
        (hM_an j _ ⟨hU₀m ⟨hp, hεb⟩, hsp_tube⟩).comp
          (f := fun u : GenerationParam k × ℂ × P9Pt => ((u.1, u.2.1), u.2.2)) ((analyticAt_fst.prod h21).prod h22)
      refine hMj.congr ?_
      filter_upwards [hopen_big.mem_nhds hmem_big] with u hu
      exact (hK5nR u.1 hu.1 u.2.1 hu.2.1 j u.2.2 hu.2.2).1.symm
    have hμA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        Y_base u.1 u.2.1 (.moserMultiplier j false) u.2.2) (p, ε, storedPoint (Y_base p ε) i j x.1) := by
      have hμj : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt => μ j ((u.1, u.2.1), u.2.2))
          (p, ε, storedPoint (Y_base p ε) i j x.1) :=
        (hμ_an j _ ⟨hU₀m ⟨hp, hεb⟩, hsp_tube⟩).comp
          (f := fun u : GenerationParam k × ℂ × P9Pt => ((u.1, u.2.1), u.2.2)) ((analyticAt_fst.prod h21).prod h22)
      refine hμj.congr ?_
      filter_upwards [hopen_big.mem_nhds hmem_big] with u hu
      exact (hK5nR u.1 hu.1 u.2.1 hu.2.1 j u.2.2 hu.2.2).2.1.symm
    have hμ0 : Y_base p ε (.moserMultiplier j false) (storedPoint (Y_base p ε) i j x.1) ≠ 0 :=
      (hK5nR p hp ε hεb j _ hsp_tube).2.2
    have hflow := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hU₀U₁ hp, ball_subset_ball hη_le hεb⟩).1
    have hchoice := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hU₀U₁ hp, ball_subset_ball hη_le hεb⟩).2.2
    have hAn_slice : AnalyticOnNhd ℂ
        (fun z => storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j z))
        (thickening m (launchOverlapCore δ Rd η i j)) := by
      intro z hz
      have hspA : AnalyticAt ℂ (storedPoint (Y_base p ε) i j) z :=
        AnalyticAt.pi fun s => (hcon i j s (p, ε, z) ⟨hp, hεb, hz⟩).comp
          (f := fun w : P9Pt => (p, ε, w)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      have hsp_z : storedPoint (Y_base p ε) i j z ∈ k5Tube nR dR := (hOv p hp ε hεb i j z hz).2.2.1
      have hMj_z : AnalyticAt ℂ (storedMoser (Y_base p ε) j false) (storedPoint (Y_base p ε) i j z) := by
        have h1 : AnalyticAt ℂ (fun w : P9Pt => M j ((p, ε), w)) (storedPoint (Y_base p ε) i j z) :=
          (hM_an j _ ⟨hU₀m ⟨hp, hεb⟩, hsp_z⟩).comp (f := fun w : P9Pt => ((p, ε), w))
            (analyticAt_const.prod analyticAt_id)
        refine h1.congr ?_
        filter_upwards [(b5b2_k5Tube_isOpen nR dR).mem_nhds hsp_z] with w hw
        exact (hK5nR p hp ε hεb j w hw).1.symm
      exact hMj_z.comp hspA
    have h40 : storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j x.1) ∈
        canonChart (40 * δ₁) (P.physicalChart j) :=
      b5b2_target_canonChart est hflow hchoice hδ hRd hη0 hη1 hm hδ₁ hδ₁R (Y_base p ε) i j hcanon
        (fun z hz => (hThk p hp ε hεb i z (thickening_subset_of_subset m (fun _ h => h.1) hz)).2.1)
        (fun z hz => (hOv p hp ε hεb i j z hz).2.2.2.2)
        hAn_slice (hZStar p hp ε hεb i j).1 (hZStar p hp ε hεb i j).2 x.1 hx1
    have hmem := b5b2_mem_Omegac_of_40 est hU₀o hU₀U₁ hη_le hHitFlow hδ₁ h40R h600T h5084E hE4A
      (fun p' hp' ε' hε' y hy => (hE4bd p' hp' ε' hε' y hy).1) Y_base j hp hεb hMA hμA hμ0 h40
    simpa only [← hρX_eq] using hmem
  refine ⟨fun s => ?_, fun p hp ε hε i j a' b' =>
    b5b2_slice_differentiableOn (hopt_Ω i j false a' b') p ε (fun z hz => hsubOv i j ⟨hp, hε, hz⟩)⟩
  cases s with
  | moser i inv q => exact (hmo i inv q).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | moserMultiplier i inv => exact (hmm i inv).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | contact i j q => exact (hcon i j q).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | multiplier i j inv => exact (hmul i j inv).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | graph i => exact (hgr i).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | graphBeforeEvaluation i => exact (hgb i).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | graphDirectionInverse i q => exact (hgd i q).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | evaluation inv q => exact (hevA inv q).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | density inv => exact (hde inv).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | cauchy i b => exact hcau_zero i b
  | hit i j q => exact (hcon i j q).mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl))
  | hitTime i j => exact ((hτ_fam i j).1).mono (fun v hv => hsubOv i j ⟨hv.1, h0ball hv.2.1, hv.2.2⟩)
  | optical i j inv a' b' => exact hopt_zero i j inv a' b'
  | affine i j q =>
    exact b5b2_affine_storedAnalytic_zero Y_base X τ Fu cu i j q (b5b2_an11_hproj i j q)
      (fun r' => (hcon i j r').mono (prod_mono subset_rfl (prod_mono h0ball subset_rfl)))
      (hcau_zero i 0) (hopt_zero i j false 0 1)
      (fun v hv => (interior_subset (hsubOv i j ⟨hv.1, h0ball hv.2.1, hv.2.2⟩)).2.2.2.2)
      (fun p hp ε hε x hx => (hjet i).2 (p, ε, x.1) (hsubC i ⟨hp, h0ball hε, (b5b2_an11_hproj i j q x hx).2.1⟩))
      (Ωc j) (hmA i j q) ((hjet j).1 0) (hjet j).2

private theorem b5b2_slice_comp {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U₀ : Set (GenerationParam k)} {S : Set E} {f : GenerationParam k → ℂ → E → ℂ}
    (hf : componentAnalyticOn U₀ 0 S f) {p : GenerationParam k} (hp : p ∈ U₀) :
    componentAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 S (fun _ => f p) := by
  intro v hv
  have hmap : AnalyticAt ℂ (fun w : GenerationParam 0 × ℂ × E => (p, w.2.1, w.2.2)) v :=
    analyticAt_const.prod ((analyticAt_fst.comp (f := Prod.snd) analyticAt_snd).prod
      (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd))
  exact (hf (p, v.2.1, v.2.2) ⟨hp, hv.2.1, hv.2.2⟩).comp
    (f := fun w : GenerationParam 0 × ℂ × E => (p, w.2.1, w.2.2)) hmap

private theorem b5b2_storedAnalytic_slice {k : ℕ} {U₀ : Set (GenerationParam k)}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (hY : ∀ s, StoredRayAnalyticOn U₀ 0 D Y s) {p : GenerationParam k} (hp : p ∈ U₀) :
    ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y p) s := by
  intro s
  cases s with
  | moser i inv q => have h := hY (.moser i inv q); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | moserMultiplier i inv => have h := hY (.moserMultiplier i inv); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | contact i j q => have h := hY (.contact i j q); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | multiplier i j inv => have h := hY (.multiplier i j inv); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | graph i => have h := hY (.graph i); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | graphBeforeEvaluation i => have h := hY (.graphBeforeEvaluation i); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | graphDirectionInverse i q => have h := hY (.graphDirectionInverse i q); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | evaluation inv q => have h := hY (.evaluation inv q); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | density inv => have h := hY (.density inv); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | cauchy i q => have h := hY (.cauchy i q); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | hit i j q => have h := hY (.hit i j q); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | hitTime i j => have h := hY (.hitTime i j); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | optical i j inv a b => have h := hY (.optical i j inv a b); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp
  | affine i j q => have h := hY (.affine i j q); dsimp only [StoredRayAnalyticOn] at h ⊢; exact b5b2_slice_comp h hp

/-! ### Part 7: Main assembly (`S_5_9_offshell_optics_geom_v1_v1`) -/

/-- Proof of `T_5_9_offshell_optics_geom_v1` (Block I-B Card B5b2). -/
theorem S_5_9_offshell_optics_geom_v1_v1
    (freshOpt : T_5_9_offshell_fresh_optics_v1)
    (reparam : T_4_2_flow_reparam)
    (compose : T_4_2_hit_compose)
    (est : T_4_2_hit_estimates)
    (unique : T_4_2_hit_unique)
    (eqPot : T_5_3_optical_fundamental_eq_on_same_potential)
    (projCov : T_5_3_projective_covariance)
    (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1) :
    T_5_9_offshell_optics_geom_v1 := by
  intro k P present a ha U₀ U_mid U₁ hU₀ hret hclMid hKcl hU_mid hclU₁ hKclMid
    η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr hHitFlow hgA hg0
    Ω_m nR dR M μ hΩ_mSub hMoser rPt_cap rDir_cap hrPt_cap hrDir_cap
  have hU₀U₁ : U₀ ⊆ U₁ := subset_closure.trans (hclMid.trans (subset_closure.trans hclU₁))
  obtain ⟨η_5b, δ, Rd, r, rg, aff, δ₁, R₁, η, m, ρ, ρX, ρ_jac, r_ode, ρE,
    I, E4, dens, Y_j, Z_j, F_0, Y_base,
    hη_5b, hη_le, hU₀m, hδ, hδn, hRd1, hRddR, hRd54, hRdCap,
    hr, hrrg, hrE, hrPt, hrmE, haff, hm, hδ₁, hR₁1, hR₁65, hη0, hη1, hηm,
    hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2, hρ_eq, hρX_eq, hρX_jac, h300,
    hδ₁R, h18R, h40R, h600T, h5076T, h5084E, hcanonR, hcanonδ,
    hBuf, hSkyCore, hMjac_an, hF0_an, hE4A, hdensA, hE4inv,
    hmo, hmm, hcon, hmul, hgr, hgb, hgd, hevA, hde,
    hPhysAll, hK5nR, hThk, hEvEq, hOv, hPtAll⟩ :=
    freshOpt P present a ha U₀ U_mid U₁ hU₀ hret hclMid hKcl hU_mid hclU₁ hKclMid
      η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr hHitFlow hgA hg0
      Ω_m nR dR M μ hΩ_mSub hMoser rPt_cap rDir_cap hrPt_cap hrDir_cap
  have hFu_det1 : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ w ∈ launchPhysicalTube δ₁ R₁,
      ∀ a_u : ℂ, a_u ≠ 0 → ∀ u : ℂ, ‖u‖ < ‖a_u‖ * ρX / 2 →
        (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i (((p, ε), w), u / a_u) * !![(1 : ℂ), 0; 0, a_u]).det = 1 := by
    intro p hp ε hε i w hw a_u ha_u u hu
    have hr_pos : 0 < ‖a_u‖ * ρX / 2 := by
      have := norm_pos_iff.mpr ha_u; nlinarith
    have hF := (hPhysAll i ((p, ε), w) ⟨⟨hp, hε⟩, hw⟩).2 a_u ha_u (‖a_u‖ * ρX / 2) hr_pos le_rfl
    exact b5b2_fundamental_det hF (convex_ball _ _).isPreconnected (mem_ball_zero_iff.mpr hu)
  have hZStar : ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i j,
      storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j b5b2_zStar) =
        generationFlatToPhysical b5b2_zStar ∧
      storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j b5b2_zStarNeg) =
        generationFlatToPhysical b5b2_zStarNeg := by
    intro p hp ε hε i j
    have hpt := hPtAll p hp ε hε
    have hCen := hpt.2.2.2.2.2.2.2.1
    have hms1 : ModelSkyIn (an11Domains δ Rd r rg aff δ₁ R₁ η m) b5b2_zStar :=
      ⟨⟨rfl, rfl, rfl⟩, by simp [b5b2_zStar, an11Domains, hRd1], by simp [b5b2_zStar, an11Domains, hRd1]⟩
    have hms2 : ModelSkyIn (an11Domains δ Rd r rg aff δ₁ R₁ η m) b5b2_zStarNeg :=
      ⟨⟨rfl, rfl, rfl⟩, by simp [b5b2_zStarNeg, an11Domains, hRd1], by simp [b5b2_zStarNeg, an11Domains, hRd1]⟩
    have hov1 : ModelSkyOverlap (an11Domains δ Rd r rg aff δ₁ R₁ η m) i j b5b2_zStar :=
      ⟨hms1, ⟨fun _ => by simp [b5b2_zStar], fun _ => by simp [b5b2_zStar]⟩, by rw [b5b2_k5Transition_zStar]; exact hms1⟩
    have hov2 : ModelSkyOverlap (an11Domains δ Rd r rg aff δ₁ R₁ η m) i j b5b2_zStarNeg :=
      ⟨hms2, ⟨fun _ => by simp [b5b2_zStarNeg], fun _ => by simp [b5b2_zStarNeg]⟩, by rw [b5b2_k5Transition_zStarNeg]; exact hms2⟩
    have ⟨hz1O, hφ1⟩ := hCen.2.2.2.2.2.2 i j b5b2_zStar hov1
    have ⟨hz2O, hφ2⟩ := hCen.2.2.2.2.2.2 i j b5b2_zStarNeg hov2
    have hsp1 : storedPoint (Y_base p ε) i j b5b2_zStar = b5b2_zStar :=
      (hpt.2.2.1 i j b5b2_zStar hz1O).1.symm.trans (hφ1.trans (b5b2_k5Transition_zStar i j))
    have hsp2 : storedPoint (Y_base p ε) i j b5b2_zStarNeg = b5b2_zStarNeg :=
      (hpt.2.2.1 i j b5b2_zStarNeg hz2O).1.symm.trans (hφ2.trans (b5b2_k5Transition_zStarNeg i j))
    have hz1U : b5b2_zStar ∈ (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart j :=
      (b5b2_zStar_mem_core hδ hRd1 hη1 i j).1
    have hz2U : b5b2_zStarNeg ∈ (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart j :=
      (b5b2_zStarNeg_mem_core hδ hRd1 hη1 i j).1
    exact ⟨by rw [hsp1]; exact (hCen.2.2.2.2.2.1 j b5b2_zStar hz1U hms1).1,
      by rw [hsp2]; exact (hCen.2.2.2.2.2.1 j b5b2_zStarNeg hz2U hms2).1⟩
  obtain ⟨hAllAn, hOptDiffAll⟩ := b5b2_stored_analytic_all est hClockFam present hU₀ hU₀U₁
    hHitFlow hMoser.2.2.2.2.1 hMoser.2.2.2.2.2.1 hη_5b hη_le hU₀m hδ hRd1 hm hδ₁ hR₁65 hη0 hη1
    hρ_eq hρX_eq h300 hδ₁R h40R h600T h5084E hcanonδ hF0_an hE4A hdensA
    (fun p hp ε hε y hy => ⟨(hE4inv p hp ε hε y hy).2.2.1, (hE4inv p hp ε hε y hy).2.2.2⟩)
    hmo hmm hcon hmul hgr hgb hgd hevA hde hFu_det1 hK5nR
    (fun p hp ε hε i z hz => ⟨(hThk p hp ε hε i z hz).1, (hThk p hp ε hε i z hz).2.1, (hThk p hp ε hε i z hz).2.2.1⟩)
    (fun p hp ε hε x => ⟨(hEvEq p hp ε hε x).2.1, (hEvEq p hp ε hε x).2.2.1⟩)
    (fun p hp ε hε i j z hz => ⟨(hOv p hp ε hε i j z hz).1, (hOv p hp ε hε i j z hz).2.1,
      (hOv p hp ε hε i j z hz).2.2.1, (hOv p hp ε hε i j z hz).2.2.2.1, (hOv p hp ε hε i j z hz).2.2.2.2.2⟩)
    hZStar
  refine ⟨η_5b, δ, Rd, r, rg, aff, δ₁, R₁, η, m, ρ, ρX, ρ_jac, r_ode, ρE,
    I, E4, dens, Y_j, Z_j, F_0, Y_base,
    hη_5b, hη_le, hU₀m, hδ, hδn, hRd1, hRddR, hRd54, hRdCap,
    hr, hrrg, hrE, hrPt, hrmE, haff, hm, hδ₁, hR₁1, hR₁65, hη0, hη1, hηm,
    hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2, hρ_eq, hρX_eq, hρX_jac, h300,
    hδ₁R, h18R, h40R, h600T, h5076T, h5084E, hcanonR, hcanonδ,
    hBuf, hSkyCore, hAllAn, fun p hp => b5b2_storedAnalytic_slice hAllAn hp,
    hMjac_an, hF0_an, hE4A, hdensA, hE4inv, hPhysAll, hThk, hEvEq,
    fun p hp ε hε i j z hz => ⟨(hOv p hp ε hε i j z hz).1, (hOv p hp ε hε i j z hz).2.1,
      (hOv p hp ε hε i j z hz).2.2.2.1, (hOv p hp ε hε i j z hz).2.2.2.2.1, (hOv p hp ε hε i j z hz).2.2.2.2.2⟩, ?_⟩
  intro p hp ε hε
  have hpt := hPtAll p hp ε hε
  have hflow := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hU₀U₁ hp, ball_subset_ball hη_le hε⟩).1
  have hchoice := (hHitFlow.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hU₀U₁ hp, ball_subset_ball hη_le hε⟩).2.2
  have hGeom := b5b2_stored_ray_geometry_pointwise reparam compose est unique eqPot projCov hClock1
    hflow hchoice hδ₁ hm hρ_eq hρX_eq hρX_jac hρ_jacT hδ₁R hcanonδ (Y_base p ε)
    (an20Ray P.physicalChart (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) (Y_base p ε) ρX)
    (an49HypHitTime P.physicalChart (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) ρ (Y_base p ε))
    (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base p ε) i z)⁻¹] *
      F_0 i (((p, ε), M i ((p, ε), z)), u / an20ChartUnit (Y_base p ε) i z) *
      !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base p ε) i z])
    (fun i j z => if h : Y_base p ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)
    rfl (fun _ _ _ => rfl)
    (fun i w t a' b' => ((Y_j i (((p, ε), w), t))⁻¹ * Z_j i (((p, ε), w), t)) a' b')
    (fun i w hw t ht => by
      have hpj := (hPhysAll i ((p, ε), w) ⟨⟨hp, hε⟩, hw⟩).1 t ht
      have hM_an_t : AnalyticAt ℂ (fun (s : ℂ) (a' b' : Fin 2) =>
          ((Y_j i (((p, ε), w), s))⁻¹ * Z_j i (((p, ε), w), s)) a' b') t :=
        analyticAt_pi_iff.mpr fun a' => analyticAt_pi_iff.mpr fun b' =>
          (hMjac_an i a' b' (((p, ε), w), t) ⟨⟨⟨hp, hε⟩, hw⟩, ht⟩).comp
            (f := fun s : ℂ => (((p, ε), w), s)) (analyticAt_const.prod analyticAt_id)
      exact ⟨hM_an_t, hpj.2.2.2.2.2.2.1, hpj.2.2.2.2.2.2.2.2⟩)
    (fun i z hz => by
      have hthk := hThk p hp ε hε i z (self_subset_thickening hm _ hz)
      have ha_ne : an20ChartUnit (Y_base p ε) i z ≠ 0 := mul_ne_zero (b5b2_sign_ne i) hthk.2.2.1
      have hReq : an20Rate (Y_base p ε) (an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
            (fun x v s => γ_hit ((p, ε), x, v, s)) (Y_base p ε) i z) =
          fun t => dens ((p, ε), E4 ((p, ε), γ_hit ((p, ε), hitBase (P.physicalChart i) (storedMoser (Y_base p ε) i false z),
            canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i) (storedMoser (Y_base p ε) i false z), t))) ^ 2 := by
        funext t
        unfold an20Rate
        have h1 := (hEvEq p hp ε hε (an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
          (fun x v s => γ_hit ((p, ε), x, v, s)) (Y_base p ε) i z t)).2.1
        have h2 := (hEvEq p hp ε hε (E4 ((p, ε), an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
          (fun x v s => γ_hit ((p, ε), x, v, s)) (Y_base p ε) i z t))).2.2.1
        rw [h1, h2]; rfl
      have hF := (hPhysAll i ((p, ε), storedMoser (Y_base p ε) i false z) ⟨⟨hp, hε⟩, hthk.2.1⟩).2
        (an20ChartUnit (Y_base p ε) i z) ha_ne (4 * ‖an20ChartUnit (Y_base p ε) i z‖ * δ₁)
        (by have := norm_pos_iff.mpr ha_ne; positivity)
        (by have := norm_nonneg (an20ChartUnit (Y_base p ε) i z); nlinarith)
      rw [← hthk.1]
      refine ⟨?_, fun _ _ => rfl⟩
      have hEq : (fun u => (Y_j i (((p, ε), storedMoser (Y_base p ε) i false z),
            an20ClockInv1 (an20Rate (Y_base p ε) (an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
              (fun x v s => γ_hit ((p, ε), x, v, s)) (Y_base p ε) i z)) ρX
              (u / an20ChartUnit (Y_base p ε) i z)))⁻¹ *
            Z_j i (((p, ε), storedMoser (Y_base p ε) i false z),
              an20ClockInv1 (an20Rate (Y_base p ε) (an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
                (fun x v s => γ_hit ((p, ε), x, v, s)) (Y_base p ε) i z)) ρX
                (u / an20ChartUnit (Y_base p ε) i z))) =
          fun u => (Y_j i (((p, ε), storedMoser (Y_base p ε) i false z),
            an32Time (fun t => dens ((p, ε), E4 ((p, ε), γ_hit ((p, ε),
              hitBase (P.physicalChart i) (storedMoser (Y_base p ε) i false z),
              canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i)
                (storedMoser (Y_base p ε) i false z), t)))) ρX (an20ChartUnit (Y_base p ε) i z) u))⁻¹ *
            Z_j i (((p, ε), storedMoser (Y_base p ε) i false z),
              an32Time (fun t => dens ((p, ε), E4 ((p, ε), γ_hit ((p, ε),
                hitBase (P.physicalChart i) (storedMoser (Y_base p ε) i false z),
                canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i)
                  (storedMoser (Y_base p ε) i false z), t)))) ρX (an20ChartUnit (Y_base p ε) i z) u) := by
        funext u; unfold an32Time; rw [hReq]
      simpa only [hEq] using hF)
    (fun i z hz => by
      have hthk := hThk p hp ε hε i z (self_subset_thickening hm _ hz)
      have hΦeq : an20Rate (Y_base p ε) (an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
          (fun x v s => γ_hit ((p, ε), x, v, s)) (Y_base p ε) i z) =
          fun t => dens ((p, ε), E4 ((p, ε), γ_hit ((p, ε), hitBase (P.physicalChart i) (storedMoser (Y_base p ε) i false z),
            canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i) (storedMoser (Y_base p ε) i false z), t))) ^ 2 :=
        funext fun t => by unfold an20Rate; rw [(hEvEq p hp ε hε _).2.1, (hEvEq p hp ε hε _).2.2.1]; rfl
      rw [hΦeq]
      exact ⟨fun t ht => (((hPhysAll i ((p, ε), storedMoser (Y_base p ε) i false z) ⟨⟨hp, hε⟩, hthk.2.1⟩).1 t
          (ball_subset_ball hρX_jac ht)).2.2.2.1.pow 2).differentiableAt.differentiableWithinAt,
        fun t ht => ((hPhysAll i ((p, ε), storedMoser (Y_base p ε) i false z) ⟨⟨hp, hε⟩, hthk.2.1⟩).1 t
          (ball_subset_ball hρX_jac ht)).2.2.2.2.1⟩)
    (fun i z hz => ⟨(hThk p hp ε hε i z hz).2.1, (hThk p hp ε hε i z hz).2.2.1, (hThk p hp ε hε i z hz).2.2.2⟩)
    (fun i j z hz => ⟨(hOv p hp ε hε i j z hz).2.2.2.1, (hOv p hp ε hε i j z hz).2.2.2.2.1,
      (hOv p hp ε hε i j z hz).2.2.2.2.2⟩)
    hpt.1 hpt.2.1 hpt.2.2.1
    (fun i j a' b' => (hOptDiffAll p hp ε hε i j a' b').mono
      ((hpt.2.1 i j).trans (self_subset_thickening hm _)))
    (an49MixSky (an11Domains δ Rd r rg aff δ₁ R₁ η m).pointRadius
      (launchPulledSky (an17Optics (Y_base p ε)
        (an20Ray P.physicalChart (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) (Y_base p ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) ρ (Y_base p ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base p ε) i z)⁻¹] *
          F_0 i (((p, ε), M i ((p, ε), z)), u / an20ChartUnit (Y_base p ε) i z) *
          !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base p ε) i z])
        (fun i j z => if h : Y_base p ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h))
        (skyFamily (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart))
      (an49PulledSkyRep (an17Optics (Y_base p ε)
        (an20Ray P.physicalChart (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) (Y_base p ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) ρ (Y_base p ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base p ε) i z)⁻¹] *
          F_0 i (((p, ε), M i ((p, ε), z)), u / an20ChartUnit (Y_base p ε) i z) *
          !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base p ε) i z])
        (fun i j z => if h : Y_base p ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h))
        (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
        (fun i j => hitOverlap (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j))
        (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart)
        (skyFamily (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart)))
  exact ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.1, hGeom,
    hpt.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.1,
    hpt.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
