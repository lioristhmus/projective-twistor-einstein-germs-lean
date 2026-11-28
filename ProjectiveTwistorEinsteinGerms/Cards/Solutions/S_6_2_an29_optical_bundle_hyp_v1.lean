module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an29_optical_bundle_hyp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_compose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_fundamental_eq_on_same_potential
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Proof solution for `T_6_2_an29_optical_bundle_hyp` (Section 6.2)

Self-contained proof of `an43_A5A6_hyp` inlining `AN18OpticalCocycle`, `AN18OpticalBundle`,
`AN27HitTimeZero`, `AN27HitCocycle`, `AN27RayGerm`, `AN27PotentialReparam`,
`AN27OpticalBundleConcrete`, `AN27CauchySection`, `AN29HypTransfer`, and `AN43OpticsHyp` as
`private` helpers over Tier 1A `D_6_2_an49_ray_optics_defs_v1`, receiving `T_6_2_an20_clock1`,
`T_4_2_hit_estimates`, `T_4_2_hit_unique`, `T_4_2_hit_compose`, `T_4_2_flow_reparam`, and
`T_5_3_optical_fundamental_eq_on_same_potential` via `uses`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-! ### Private helpers from `AN18OpticalCocycle` & `AN18OpticalBundle` -/

private def ob_diag (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, c]

private theorem ob_diag_mul (a b : ℂ) : ob_diag a * ob_diag b = ob_diag (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ob_diag, Matrix.mul_apply, Fin.sum_univ_two]

private theorem ob_diag_one : ob_diag 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ob_diag]

private theorem ob_diag_det (c : ℂ) : (ob_diag c).det = c := by
  simp [ob_diag, Matrix.det_fin_two_of]

private theorem ob_fundamental_det {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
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

private theorem ob_affine_deriv {G : ℂ → ℂ} {G' : ℂ} {τ c t : ℂ}
    (h : HasDerivAt G G' (τ + c * t)) : HasDerivAt (fun s => G (τ + c * s)) (G' * c) t := by
  have ha : HasDerivAt (fun s : ℂ => τ + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add τ
  exact h.comp t ha

private theorem ob_fundamental_reparam
    (huniq : T_5_3_optical_fundamental_eq_on_same_potential)
    {Ui V : Set ℂ} {κi κj : ℂ → ℂ} {Fi Fj : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {τ c : ℂ}
    (hc : c ≠ 0) (hFi : IsOpticalFundamentalOn Ui κi Fi) (hUi : IsPreconnected Ui)
    (hτ : τ ∈ Ui) (hFj : IsOpticalFundamentalOn V κj Fj) (hV : IsPreconnected V)
    (hmap : ∀ u ∈ V, τ + c * u ∈ Ui)
    (hκ : ∀ u ∈ V, κj u = c ^ 2 * κi (τ + c * u)) :
    ∀ u ∈ V, Fj u * (ob_diag c * Fi τ) = ob_diag c * Fi (τ + c * u) := by
  have hdetF : IsUnit (Fi τ).det := by
    rw [ob_fundamental_det hFi hUi hτ]; exact isUnit_one
  have hdetD : IsUnit (ob_diag c).det := by
    rw [ob_diag_det]; exact Ne.isUnit hc
  set K : Matrix (Fin 2) (Fin 2) ℂ := (Fi τ)⁻¹ * (ob_diag c)⁻¹ with hK
  have hKinv : K * (ob_diag c * Fi τ) = 1 := by
    rw [hK, Matrix.mul_assoc, ← Matrix.mul_assoc (ob_diag c)⁻¹,
      Matrix.nonsing_inv_mul _ hdetD, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdetF]
  set H : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s => ob_diag c * Fi (τ + c * s) * K with hH
  have e00 : ob_diag c 0 0 = 1 := rfl
  have e01 : ob_diag c 0 1 = 0 := rfl
  have e10 : ob_diag c 1 0 = 0 := rfl
  have e11 : ob_diag c 1 1 = c := rfl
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
    · show ob_diag c * Fi (τ + c * 0) * K = 1
      rw [mul_zero, add_zero, Matrix.mul_assoc, hK, ← Matrix.mul_assoc (Fi τ),
        Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdetD]
    · intro t ht k
      have hm := hmap t ht
      have d00 := ob_affine_deriv (hdi (τ + c * t) hm 0).1
      have d01 := ob_affine_deriv (hdi (τ + c * t) hm 1).1
      have d10 := ob_affine_deriv (hdi (τ + c * t) hm 0).2
      have d11 := ob_affine_deriv (hdi (τ + c * t) hm 1).2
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
  show ob_diag c * Fi (τ + c * u) * K * (ob_diag c * Fi τ) = _
  rw [Matrix.mul_assoc, hKinv, Matrix.mul_one]

private theorem ob_convex_inter2 {Ui Uj : Set ℂ} (hUi : Convex ℝ Ui) (hUj : Convex ℝ Uj)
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

private theorem ob_optical_cocycle (huniq : T_5_3_optical_fundamental_eq_on_same_potential)
    {Ui Uj : Set ℂ} {κi κj : ℂ → ℂ} {Fi Fj : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {τij τjl τil cij cjl cil : ℂ}
    (hc : cij ≠ 0) (hFi : IsOpticalFundamentalOn Ui κi Fi) (hUi : Convex ℝ Ui)
    (hFj : IsOpticalFundamentalOn Uj κj Fj) (hUj : Convex ℝ Uj)
    (hτij : τij ∈ Ui) (hτjl : τjl ∈ Uj) (hτil : τil = τij + cij * τjl) (hτilU : τil ∈ Ui)
    (hcil : cil = cij * cjl)
    (hκ : ∀ u ∈ Uj, τij + cij * u ∈ Ui → κj u = cij ^ 2 * κi (τij + cij * u)) :
    ob_diag cjl * Fj τjl * (ob_diag cij * Fi τij) = ob_diag cil * Fi τil := by
  set V : Set ℂ := Uj ∩ {u | τij + cij * u ∈ Ui}
  have hVo : IsOpen V := by
    refine hFj.1.inter (hFi.1.preimage ?_)
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hV0 : (0 : ℂ) ∈ V := ⟨hFj.2.1, by simpa using hτij⟩
  have hVc : Convex ℝ V := ob_convex_inter2 hUi hUj τij cij
  have hFV : IsOpticalFundamentalOn V κj Fj :=
    ⟨hVo, hV0, hFj.2.2.1, fun t ht => hFj.2.2.2 t ht.1⟩
  have hτV : τjl ∈ V := ⟨hτjl, by show τij + cij * τjl ∈ Ui; rw [← hτil]; exact hτilU⟩
  have key := ob_fundamental_reparam huniq hc hFi hUi.isPreconnected hτij hFV
    hVc.isPreconnected (fun u hu => hu.2) (fun u hu => hκ u hu.1 hu.2) τjl hτV
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, ob_diag_mul, ← hτil, hcil, mul_comm cjl cij]

private theorem ob_opticalBundle (huniq : T_5_3_optical_fundamental_eq_on_same_potential)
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
      DifferentiableOn ℂ (fun z => (ob_diag (c i j z) * F i z (τ i j z)) a b) (O i j)) :
    IsHoloBundle U O φ 2 (fun i j z => ob_diag (c i j z) * F i z (τ i j z)) ∧
    ∀ i j, ∀ z ∈ O i j, (ob_diag (c i j z) * F i z (τ i j z))⁻¹ =
      ob_diag (c j i (φ i j z)) * F j (φ i j z) (τ j i (φ i j z)) := by
  have hsub : ∀ i j, O i j ⊆ U i := fun i j => (hA.2.1 i j).2
  have hcoc : ∀ i j l, ∀ z ∈ O i j, φ i j z ∈ O j l →
      ob_diag (c j l (φ i j z)) * F j (φ i j z) (τ j l (φ i j z)) *
        (ob_diag (c i j z) * F i z (τ i j z)) = ob_diag (c i l z) * F i z (τ i l z) := by
    intro i j l z hz hφ
    have hzi : z ∈ U i := hsub i j hz
    have hφj : φ i j z ∈ U j := hsub j l hφ
    have hzl : z ∈ O i l := (hA.2.2.2.2.2.2.1 i j l z hz hφ).1
    exact ob_optical_cocycle huniq (hc i j z hz) (hF i z hzi).1 (hF i z hzi).2
      (hF j (φ i j z) hφj).1 (hF j (φ i j z) hφj).2 (hτ i j z hz) (hτ j l (φ i j z) hφ)
      (hτc i j l z hz hφ) (hτ i l z hzl) (hcc i j l z hz hφ) (hκ i j z hz)
  have hid : ∀ i, ∀ z ∈ U i, ob_diag (c i i z) * F i z (τ i i z) = 1 := by
    intro i z hz
    rw [(hdiag i z hz).1, (hdiag i z hz).2, ob_diag_one, (hF i z hz).1.2.2.1, Matrix.one_mul]
  refine ⟨⟨hd, hid, hcoc⟩, ?_⟩
  intro i j z hz
  have hφ : φ i j z ∈ O j i := hA.2.2.2.2.1 i j hz
  apply Matrix.inv_eq_left_inv
  rw [hcoc i j i z hz hφ]
  exact hid i z (hsub i j hz)

private theorem ob_potential_reparam {yi dyi yj dyj κi κj : ℂ → ℂ} {τ c u : ℂ}
    (hyj : yj =ᶠ[𝓝 u] fun s => yi (τ + c * s))
    (hi1 : ∀ᶠ v in 𝓝 (τ + c * u), HasDerivAt yi (dyi v) v)
    (hi2 : HasDerivAt dyi (-(κi (τ + c * u) * yi (τ + c * u))) (τ + c * u))
    (hj1 : ∀ᶠ s in 𝓝 u, HasDerivAt yj (dyj s) s)
    (hj2 : HasDerivAt dyj (-(κj u * yj u)) u) (hy : yj u ≠ 0) :
    κj u = c ^ 2 * κi (τ + c * u) := by
  have hcont : Continuous fun s : ℂ => τ + c * s := by fun_prop
  have htend : Tendsto (fun s : ℂ => τ + c * s) (𝓝 u) (𝓝 (τ + c * u)) := hcont.tendsto u
  have haff : ∀ s : ℂ, HasDerivAt (fun s : ℂ => τ + c * s) c s := by
    intro s
    simpa using ((hasDerivAt_id s).const_mul c).const_add τ
  have hdy : dyj =ᶠ[𝓝 u] fun s => dyi (τ + c * s) * c := by
    have h1 := htend.eventually hi1
    have h2 := hyj.eventuallyEq_nhds
    filter_upwards [h1, h2, hj1] with s hs1 hs2 hs3
    have hs1' : HasDerivAt yi (dyi (τ + c * s)) (τ + c * s) := hs1
    have hcomp : HasDerivAt (fun s => yi (τ + c * s)) (dyi (τ + c * s) * c) s :=
      hs1'.comp s (haff s)
    exact hs3.unique (hcomp.congr_of_eventuallyEq hs2)
  have hcomp2 : HasDerivAt (fun s => dyi (τ + c * s))
      (-(κi (τ + c * u) * yi (τ + c * u)) * c) u := hi2.comp u (haff u)
  have h2' : HasDerivAt dyj (-(κi (τ + c * u) * yi (τ + c * u)) * c * c) u :=
    (hcomp2.mul_const c).congr_of_eventuallyEq hdy
  have heq := hj2.unique h2'
  have hyu : yj u = yi (τ + c * u) := hyj.eq_of_nhds
  rw [← hyu] at heq
  have key : (κj u - c ^ 2 * κi (τ + c * u)) * yj u = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hy

/-! ### Private helpers from `AN27*`, `AN29HypTransfer`, `AN43OpticsHyp` -/

private def ob_physHitTime (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Tm : ℝ) (Y : StoredRayTuple ℂ) (i j : K5Chart)
    (z : P9Pt) : ℂ :=
  Classical.epsilon fun τ : ℂ => ∃ s : ℂ,
    canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s τ

private def ob_hitTime (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Tm : ℝ) (Y : StoredRayTuple ℂ) (i j : K5Chart)
    (z : P9Pt) : ℂ :=
  an20ChartUnit Y i z *
    an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) (ob_physHitTime e F γ Tm Y i j z)

private theorem ob_physHitTime_eq (unique : T_4_2_hit_unique) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    (e : K5Chart ≃ Bool × Bool) (Y : StoredRayTuple ℂ) (i j : K5Chart) (z : P9Pt)
    (hw : storedMoser Y i false z ∈ canonChart r (e i))
    (hw' : storedMoser Y j false (storedPoint Y i j z) ∈ canonChart r (e j)) {s τ : ℂ}
    (hit : canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s τ) :
    ob_physHitTime e F γ Tm Y i j z = τ := by
  have hex : ∃ τ : ℂ, ∃ s : ℂ, canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s τ := ⟨τ, s, hit⟩
  obtain ⟨s₀, hs₀⟩ := Classical.epsilon_spec hex
  exact (unique g F γ ρ₀ R K T r Tm hflow hr hTm (e i) (e j) _ _ _ s₀ s _ τ hw hw' hw'
    hs₀ hit).2.2

private theorem ob_physHitTime_compose (unique : T_4_2_hit_unique) (compose : T_4_2_hit_compose)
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
    ob_physHitTime e F γ Tm Y i j z = τ₁ ∧
    ob_physHitTime e F γ Tm Y j l (storedPoint Y i j z) = τ₂ ∧
    ob_physHitTime e F γ Tm Y i l z = τ₁ + s₁⁻¹ * τ₂ := by
  have hw2' : storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z)) ∈
      canonChart r (e l) := by
    rw [hφ]; exact hw2
  have h12 := compose g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm (e i) (e j) (e l) _ _ _ s₁ s₂ τ₁ τ₂
    hw hw1 hw2' h1 h2
  rw [hφ] at h12
  exact ⟨h12, ob_physHitTime_eq unique hflow hr hTm e Y i j z hw hw1 h1,
    ob_physHitTime_eq unique hflow hr hTm e Y j l (storedPoint Y i j z) hw1 hw2' h2,
    ob_physHitTime_eq unique hflow hr hTm e Y i l z hw hw2 h12⟩

private theorem ob_ray_reparam (reparam : T_4_2_flow_reparam) {g : MetricField}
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

private theorem ob_clock_reparam (hClock1 : T_6_2_an20_clock1)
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
  have hVc := ob_convex_inter2 (convex_ball (0 : ℂ) ρ) (convex_ball (0 : ℂ) ρ) τ c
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

private theorem ob_hitTime_cocycle (hClock1 : T_6_2_an20_clock1)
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
    ob_hitTime e F γ Tm Y i l z =
      ob_hitTime e F γ Tm Y i j z + c * ob_hitTime e F γ Tm Y j l (storedPoint Y i j z) := by
  obtain ⟨h12, hA, hB, hC⟩ :=
    ob_physHitTime_compose unique compose hflow hr0 hr h3 hTm e Y i j l z hw hw1 hw2 hφ h1 h2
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
    have hray := ob_ray_reparam reparam hflow hr hTm hw hw1 hs h1 htT htT'
    show Y (.density false) (storedEval Y false
        (γ (hitBase (e j) (storedMoser Y j false (storedPoint Y i j z)))
          (canonDir F (e j) (storedMoser Y j false (storedPoint Y i j z))) t)) ^ 2 =
      Y (.density false) (storedEval Y false
        (γ (hitBase (e i) (storedMoser Y i false z)) (canonDir F (e i) (storedMoser Y i false z))
          (τ₁ + s₁⁻¹ * t))) ^ 2
    rw [hray]
  have key := ob_clock_reparam hClock1 hρ hfi hbi hfj hbj hτ₁ hrate hτ₂ hτ₃
  have hcm : c * (s₁ * an20ChartUnit Y j (storedPoint Y i j z)) = an20ChartUnit Y i z := by
    rw [hc]; exact div_mul_cancel₀ _ (mul_ne_zero hs haj)
  have hca : c * an20ChartUnit Y j (storedPoint Y i j z) = an20ChartUnit Y i z * s₁⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hs]; linear_combination hcm
  unfold ob_hitTime
  rw [hA, hB, hC]
  linear_combination (-an20ChartUnit Y i z) * key +
    (-an20Clock1 (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) τ₂) * hca

private theorem ob_selfHit {g : MetricField} {Fr : Point → Matrix Index Index ℂ}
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

private theorem ob_hitTime_self (unique : T_4_2_hit_unique) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    (hTm0 : 0 < Tm) (e : K5Chart ≃ Bool × Bool) (Y : StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt)
    (hw : storedMoser Y i false z ∈ canonChart r (e i))
    (hself : storedMoser Y i false (storedPoint Y i i z) = storedMoser Y i false z) :
    ob_hitTime e F γ Tm Y i i z = 0 := by
  have hw' : storedMoser Y i false (storedPoint Y i i z) ∈ canonChart r (e i) := by
    rw [hself]; exact hw
  have h1 := ob_selfHit hflow hr hTm0 hw
  have h1' : canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e i)
      (storedMoser Y i false (storedPoint Y i i z)) 1 0 := by
    rw [hself]; exact h1
  have h0 := ob_physHitTime_eq unique hflow hr hTm e Y i i z hw hw' h1'
  unfold ob_hitTime
  rw [h0]
  simp [an20Clock1]

private theorem ob_ray_germ (hClock1 : T_6_2_an20_clock1)
    (est : T_4_2_hit_estimates) (unique : T_4_2_hit_unique) (reparam : T_4_2_flow_reparam)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr0 : 0 < r)
    (hr : r ≤ R) (hTm : Tm ≤ T) (h4 : 4 * r ≤ T) (e : K5Chart ≃ Bool × Bool)
    (Y : StoredRayTuple ℂ) (i j : K5Chart) (z : P9Pt)
    (hw : storedMoser Y i false z ∈ canonChart r (e i))
    (hw1 : storedMoser Y j false (storedPoint Y i j z) ∈ canonChart r (e j)) {s₁ τ₁ : ℂ}
    (h1 : canonHitAt F γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir F (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s₁ τ₁)
    (hfi : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y i z)) (ball (0 : ℂ) (4 * r)))
    (hbi : ∀ t ∈ ball (0 : ℂ) (4 * r), ‖an20Rate Y (an20PhysRay e F γ Y i z) t - 1‖ ≤ 1 / 2)
    (hfj : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z)))
      (ball (0 : ℂ) (4 * r)))
    (hbj : ∀ t ∈ ball (0 : ℂ) (4 * r),
      ‖an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z)) t - 1‖ ≤ 1 / 2)
    (hai : an20ChartUnit Y i z ≠ 0)
    {c : ℂ} (hc : c = an20ChartUnit Y i z / (s₁ * an20ChartUnit Y j (storedPoint Y i j z))) :
    an20Ray e F γ Y (4 * r) j (storedPoint Y i j z) =ᶠ[𝓝 0]
      fun σ => an20Ray e F γ Y (4 * r) i z (ob_hitTime e F γ Tm Y i j z + c * σ) := by
  have hA := ob_physHitTime_eq unique hflow hr hTm e Y i j z hw hw1 h1
  have b1 := (est g F γ ρ₀ R K T hflow).2.2 r Tm hr hTm _ _ _ _ _ _ hw hw1 h1
  have hs : s₁ ≠ 0 := by
    intro h0; have hb := b1.2.1; rw [h0, norm_zero] at hb; norm_num at hb
  have hρ : (0 : ℝ) < 4 * r := by linarith
  have hC1 : T_6_2_an20_clock1 := hClock1
  unfold T_6_2_an20_clock1 at hC1
  obtain ⟨_, _, _, _, _, hiinv'⟩ := hC1 hρ hfi hbi
  obtain ⟨hj0, _, _, hjan, hjinv, hjinv'⟩ := hC1 hρ hfj hbj
  have hhalf : (0 : ℂ) ∈ ball (0 : ℂ) (4 * r / 2) := mem_ball_self (by linarith)
  have hTj0 : an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z)))
      (4 * r) 0 = 0 := by
    have h := (hjinv' 0 (mem_ball_self (by linarith))).2
    rwa [hj0] at h
  have hq : Tendsto (fun σ : ℂ => σ / an20ChartUnit Y j (storedPoint Y i j z)) (𝓝 0) (𝓝 0) := by
    have h := (continuous_id.div_const (an20ChartUnit Y j (storedPoint Y i j z))).tendsto (0 : ℂ)
    simpa using h
  have ht : Tendsto (fun σ : ℂ => an20ClockInv1
      (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) (4 * r)
      (σ / an20ChartUnit Y j (storedPoint Y i j z))) (𝓝 0) (𝓝 0) := by
    have h := (hjan 0 hhalf).continuousAt.tendsto.comp hq
    rwa [hTj0] at h
  have ht2 : Tendsto (fun σ : ℂ => τ₁ + s₁⁻¹ * an20ClockInv1
      (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) (4 * r)
      (σ / an20ChartUnit Y j (storedPoint Y i j z))) (𝓝 0) (𝓝 τ₁) := by
    have h := (ht.const_mul s₁⁻¹).const_add τ₁
    rwa [mul_zero, add_zero] at h
  have hτ₁ : τ₁ ∈ ball (0 : ℂ) (4 * r / 3) := by rw [mem_ball_zero_iff]; linarith [b1.1]
  have hτ₁' : τ₁ ∈ ball (0 : ℂ) (4 * r) := by rw [mem_ball_zero_iff]; linarith [b1.1]
  have E1 := hq.eventually (isOpen_ball.mem_nhds hhalf)
  have E3 := ht2.eventually (isOpen_ball.mem_nhds hτ₁)
  filter_upwards [E1, E3] with σ hσ1 hσ3
  obtain ⟨htb, hut⟩ := hjinv _ hσ1
  have ht3b : τ₁ + s₁⁻¹ * an20ClockInv1
      (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) (4 * r)
      (σ / an20ChartUnit Y j (storedPoint Y i j z)) ∈ ball (0 : ℂ) (4 * r) := by
    have h := mem_ball_zero_iff.mp hσ3; rw [mem_ball_zero_iff]; linarith
  have hrep : ∀ t ∈ ball (0 : ℂ) (4 * r), τ₁ + s₁⁻¹ * t ∈ ball (0 : ℂ) (4 * r) →
      an20PhysRay e F γ Y j (storedPoint Y i j z) t = an20PhysRay e F γ Y i z (τ₁ + s₁⁻¹ * t) :=
    fun t ht ht' => ob_ray_reparam reparam hflow hr hTm hw hw1 hs h1
      (lt_of_lt_of_le (mem_ball_zero_iff.mp ht) h4) (lt_of_lt_of_le (mem_ball_zero_iff.mp ht') h4)
  have hrate := fun t (ht : t ∈ ball (0 : ℂ) (4 * r))
      (ht' : τ₁ + s₁⁻¹ * t ∈ ball (0 : ℂ) (4 * r)) =>
    congrArg (fun x => Y (.density false) (storedEval Y false x) ^ 2) (hrep t ht ht')
  have key := ob_clock_reparam hClock1 hρ hfi hbi hfj hbj hτ₁' hrate htb ht3b
  rw [hut] at key
  have hca : c = an20ChartUnit Y i z *
      (s₁⁻¹ * (an20ChartUnit Y j (storedPoint Y i j z))⁻¹) := by
    rw [hc, div_eq_mul_inv, mul_inv]
  have harg : (an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) τ₁ +
      c * σ) / an20ChartUnit Y i z = an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z))
        (τ₁ + s₁⁻¹ * an20ClockInv1
          (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) (4 * r)
          (σ / an20ChartUnit Y j (storedPoint Y i j z))) := by
    have e1 : an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) τ₁ +
        c * σ = an20ChartUnit Y i z * (an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) τ₁ +
          s₁⁻¹ * (σ / an20ChartUnit Y j (storedPoint Y i j z))) := by
      rw [hca]; ring
    rw [e1, mul_div_cancel_left₀ _ hai]
    linear_combination key
  show storedEval Y false (an20PhysRay e F γ Y j (storedPoint Y i j z)
      (an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y j (storedPoint Y i j z))) (4 * r)
        (σ / an20ChartUnit Y j (storedPoint Y i j z)))) =
    storedEval Y false (an20PhysRay e F γ Y i z
      (an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y i z)) (4 * r)
        ((an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z))
          (ob_physHitTime e F γ Tm Y i j z) + c * σ) / an20ChartUnit Y i z)))
  rw [hA, harg, (hiinv' _ hσ3).2]
  exact congrArg (storedEval Y false) (hrep _ htb ht3b)

private theorem ob_jet_components {F : Matrix (Fin 2) (Fin 2) ℂ} {y : ℂ → ℂ} {s : ℂ}
    (h : opticalCauchyJet y s = F.mulVec (opticalCauchyJet y 0)) :
    y s = F 0 0 * y 0 + F 0 1 * deriv y 0 ∧ deriv y s = F 1 0 * y 0 + F 1 1 * deriv y 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [opticalCauchyJet, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨h0, h1⟩

private theorem ob_density_ode {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {y : ℂ → ℂ} (hF : IsOpticalFundamentalOn U κ F)
    (hjet : ∀ u ∈ U, opticalCauchyJet y u = (F u).mulVec (opticalCauchyJet y 0)) :
    ∀ t ∈ U, HasDerivAt y (deriv y t) t ∧ HasDerivAt (deriv y) (-(κ t * y t)) t := by
  intro t ht
  obtain ⟨hUo, _, _, hd⟩ := hF
  have hy : y =ᶠ[𝓝 t] fun s => F s 0 0 * y 0 + F s 0 1 * deriv y 0 := by
    filter_upwards [hUo.mem_nhds ht] with s hs; exact (ob_jet_components (hjet s hs)).1
  have hdy : deriv y =ᶠ[𝓝 t] fun s => F s 1 0 * y 0 + F s 1 1 * deriv y 0 := by
    filter_upwards [hUo.mem_nhds ht] with s hs; exact (ob_jet_components (hjet s hs)).2
  have hyt := (ob_jet_components (hjet t ht)).1
  have hdyt := (ob_jet_components (hjet t ht)).2
  have d1 : HasDerivAt (fun s => F s 0 0 * y 0 + F s 0 1 * deriv y 0)
      (F t 1 0 * y 0 + F t 1 1 * deriv y 0) t :=
    ((hd t ht 0).1.mul_const (y 0)).add ((hd t ht 1).1.mul_const (deriv y 0))
  have d2 : HasDerivAt (fun s => F s 1 0 * y 0 + F s 1 1 * deriv y 0)
      (-(κ t * F t 0 0) * y 0 + -(κ t * F t 0 1) * deriv y 0) t :=
    ((hd t ht 0).2.mul_const (y 0)).add ((hd t ht 1).2.mul_const (deriv y 0))
  refine ⟨?_, ?_⟩
  · rw [hdyt]; exact d1.congr_of_eventuallyEq hy
  · have e : -(κ t * y t) = -(κ t * F t 0 0) * y 0 + -(κ t * F t 0 1) * deriv y 0 := by
      rw [hyt]; ring
    rw [e]; exact d2.congr_of_eventuallyEq hdy

private theorem ob_potential_reparam_on {Ui Uj : Set ℂ} {κi κj : ℂ → ℂ}
    {Fi Fj : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {yi yj : ℂ → ℂ} {τ c : ℂ}
    (hFi : IsOpticalFundamentalOn Ui κi Fi) (hFj : IsOpticalFundamentalOn Uj κj Fj)
    (hUi : Convex ℝ Ui) (hUj : Convex ℝ Uj)
    (hji : ∀ u ∈ Ui, opticalCauchyJet yi u = (Fi u).mulVec (opticalCauchyJet yi 0))
    (hjj : ∀ u ∈ Uj, opticalCauchyJet yj u = (Fj u).mulVec (opticalCauchyJet yj 0))
    (hai : ∀ u ∈ Ui, AnalyticAt ℂ yi u) (haj : ∀ u ∈ Uj, AnalyticAt ℂ yj u)
    (hnz : ∀ u ∈ Uj, yj u ≠ 0) (hτ : τ ∈ Ui)
    (hgerm : yj =ᶠ[𝓝 0] fun s => yi (τ + c * s)) :
    ∀ u ∈ Uj, τ + c * u ∈ Ui → κj u = c ^ 2 * κi (τ + c * u) := by
  intro u hu hu'
  have hVo : IsOpen (Uj ∩ {u | τ + c * u ∈ Ui}) := by
    refine hFj.1.inter (hFi.1.preimage ?_)
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hVc := ob_convex_inter2 hUi hUj τ c
  have h0 : (0 : ℂ) ∈ Uj ∩ {u | τ + c * u ∈ Ui} := by
    refine ⟨hFj.2.1, ?_⟩
    show τ + c * 0 ∈ Ui; rw [mul_zero, add_zero]; exact hτ
  have hA1 : AnalyticOnNhd ℂ yj (Uj ∩ {u | τ + c * u ∈ Ui}) := fun v hv => haj v hv.1
  have hA2 : AnalyticOnNhd ℂ (fun s => yi (τ + c * s)) (Uj ∩ {u | τ + c * u ∈ Ui}) := by
    intro v hv
    have hin : AnalyticAt ℂ (fun s : ℂ => τ + c * s) v :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := yi) (f := fun s : ℂ => τ + c * s) (hai _ hv.2) hin
  have heq := hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hVc.isPreconnected h0 hgerm
  have hev : yj =ᶠ[𝓝 u] fun s => yi (τ + c * s) := by
    filter_upwards [hVo.mem_nhds (⟨hu, hu'⟩ : u ∈ Uj ∩ {u | τ + c * u ∈ Ui})] with s hs
    exact heq hs
  have odei := ob_density_ode hFi hji
  have odej := ob_density_ode hFj hjj
  have hi1 : ∀ᶠ v in 𝓝 (τ + c * u), HasDerivAt yi (deriv yi v) v := by
    filter_upwards [hFi.1.mem_nhds hu'] with v hv; exact (odei v hv).1
  have hj1 : ∀ᶠ s in 𝓝 u, HasDerivAt yj (deriv yj s) s := by
    filter_upwards [hFj.1.mem_nhds hu] with s hs; exact (odej s hs).1
  exact ob_potential_reparam hev hi1 (odei _ hu').2 hj1 (odej u hu).2 (hnz u hu)

private theorem ob_cauchy_transition_of_jet {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {σ y : ℂ → ℂ}
    {τ c : ℂ} (hR : opticalCauchyJet σ τ = (F τ).mulVec (opticalCauchyJet σ 0))
    (hσd : DifferentiableAt ℂ σ τ) (hy : y =ᶠ[𝓝 0] fun s => σ (τ + c * s)) :
    opticalCauchyJet y 0 = (ob_diag c * F τ).mulVec (opticalCauchyJet σ 0) := by
  have haff : HasDerivAt (fun s : ℂ => τ + c * s) c 0 := by
    have h := ((hasDerivAt_id' (0 : ℂ)).const_mul c).const_add τ
    rw [mul_one] at h; exact h
  have hσ' : HasDerivAt σ (deriv σ τ) (τ + c * 0) := by
    rw [mul_zero, add_zero]; exact hσd.hasDerivAt
  have hcomp : HasDerivAt (fun s => σ (τ + c * s)) (deriv σ τ * c) 0 :=
    HasDerivAt.comp (h₂ := σ) (h := fun s : ℂ => τ + c * s) 0 hσ' haff
  have hd : deriv y 0 = deriv σ τ * c := by rw [hy.deriv_eq]; exact hcomp.deriv
  have h0 : y 0 = σ τ := by
    have h := hy.eq_of_nhds; simp only [mul_zero, add_zero] at h; exact h
  rw [← Matrix.mulVec_mulVec, ← hR]
  funext q
  fin_cases q
  · simp [ob_diag, opticalCauchyJet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  · simp [ob_diag, opticalCauchyJet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd, mul_comm]

private theorem ob_hypHitTime_eq_on (est : T_4_2_hit_estimates) {g : MetricField}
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
    ∀ i j, ∀ z ∈ O i j, an49HypHitTime e Fr γ ρ Y i j z = ob_hitTime e Fr γ Tm Y i j z := by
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
  have h2c : an20PhysRay e Fr γ Y i z (ob_physHitTime e Fr γ Tm Y i j z)
      (p1Hat (e j).1, p1Hat (e j).2) = 0 := by
    show γ (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (ob_physHitTime e Fr γ Tm Y i j z)
        (p1Hat (e j).1, p1Hat (e j).2) = 0
    dsimp only [ob_physHitTime]
    rw [h2b]
    simp [hitBase]
  have heq : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay e Fr γ Y i z s (p1Hat (e j).1, p1Hat (e j).2) = 0) =
      ob_physHitTime e Fr γ Tm Y i j z :=
    hinj _ _ (lt_of_lt_of_le (mem_ball_zero_iff.mp he1) hρT) (lt_of_lt_of_le h2a hTm)
      (he2.trans h2c.symm)
  unfold an49HypHitTime ob_hitTime
  rw [heq]

/-- Proof of `T_6_2_an29_optical_bundle_hyp` (`an43_A5A6_hyp`) from `T_6_2_an20_clock1`,
`T_4_2_hit_estimates`, `T_4_2_hit_unique`, `T_4_2_hit_compose`, `T_4_2_flow_reparam`, and
`T_5_3_optical_fundamental_eq_on_same_potential`. -/
theorem S_6_2_an29_optical_bundle_hyp_v1
    (hClock1 : T_6_2_an20_clock1)
    (est : T_4_2_hit_estimates)
    (unique : T_4_2_hit_unique)
    (compose : T_4_2_hit_compose)
    (reparam : T_4_2_flow_reparam)
    (huniq : T_5_3_optical_fundamental_eq_on_same_potential) :
    T_6_2_an29_optical_bundle_hyp := by
  intro g Fr γ ρ₀ R K T hflow r Tm ρ ρX hr0 hr h3 hTm h4 hρT hρr hρX e Y U O φ hA hφS hMemb
    hHit hrate hunit c hc Rd κ Fu hF hτR hjet hanal hnz hdiff hd
  subst hρX
  have hTm0 : 0 < Tm := by linarith
  have hτ := ob_hypHitTime_eq_on est hflow hr hTm hρT hρr e Y hA hφS hMemb hHit
  have hτR' : ∀ i j, ∀ z ∈ O i j, ob_hitTime e Fr γ Tm Y i j z ∈ Rd i z := by
    intro i j z hz
    rw [← hτ i j z hz]
    exact hτR i j z hz
  have hzU : ∀ i j, ∀ z ∈ O i j, z ∈ U i := fun i j z hz => (hA.2.1 i j).2 hz
  have hspU : ∀ i j, ∀ z ∈ O i j, storedPoint Y i j z ∈ U j := by
    intro i j z hz
    rw [← hφS i j z hz]
    exact (hA.2.1 j i).2 (hA.2.2.2.2.1 i j hz)
  have hs_ne : ∀ i j, ∀ z ∈ O i j, ∀ s τ : ℂ,
      canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s τ → s ≠ 0 := by
    intro i j z hz s τ h h0
    have hb := ((est g Fr γ ρ₀ R K T hflow).2.2 r Tm hr hTm _ _ _ _ _ _
      (hMemb i z (hzU i j z hz)) (hMemb j _ (hspU i j z hz)) h).2.1
    rw [h0, norm_zero] at hb
    norm_num at hb
  have hsp3 : ∀ i j l, ∀ z ∈ O i j, φ i j z ∈ O j l →
      z ∈ O i l ∧ storedPoint Y i j z ∈ O j l ∧
      storedPoint Y j l (storedPoint Y i j z) = storedPoint Y i l z := by
    intro i j l z hz hφ
    obtain ⟨hil, hco⟩ := hA.2.2.2.2.2.2.1 i j l z hz hφ
    have e1 := hφS i j z hz
    rw [e1] at hφ hco
    rw [← hφS j l _ hφ, hco, hφS i l z hil]
    exact ⟨hil, hφ, rfl⟩
  have hd' : ∀ i j a b, DifferentiableOn ℂ
      (fun z => (ob_diag (c i j z) * Fu i z (ob_hitTime e Fr γ Tm Y i j z)) a b) (O i j) := by
    intro i j a b
    refine (hd i j a b).congr ?_
    intro z hz
    show (ob_diag (c i j z) * Fu i z (ob_hitTime e Fr γ Tm Y i j z)) a b =
      (ob_diag (c i j z) * Fu i z (an49HypHitTime e Fr γ ρ Y i j z)) a b
    rw [hτ i j z hz]
  obtain ⟨⟨_, h2, h3'⟩, hrev⟩ :=
    ob_opticalBundle huniq hA Rd κ Fu (fun i j z => ob_hitTime e Fr γ Tm Y i j z) c hF hτR'
      (fun i j z hz => by
        obtain ⟨s, τ, h⟩ := hHit i j z hz
        rw [hc i j z hz s τ h]
        exact div_ne_zero (hunit i z (hzU i j z hz))
          (mul_ne_zero (hs_ne i j z hz s τ h) (hunit j _ (hspU i j z hz))))
      (fun i z hz => by
        have hzO : z ∈ O i i := by rw [(hA.2.2.1 i).1]; exact hz
        have hsp : storedPoint Y i i z = z := (hφS i i z hzO).symm.trans ((hA.2.2.1 i).2 z hz)
        have hw := hMemb i z hz
        refine ⟨ob_hitTime_self unique hflow hr hTm hTm0 e Y i z hw (by rw [hsp]), ?_⟩
        obtain ⟨s, τ, h⟩ := hHit i i z hzO
        have hcv := hc i i z hzO s τ h
        rw [hsp] at h hcv
        have h1 := ob_selfHit hflow hr hTm0 hw
        have hs1 : s = 1 :=
          (unique g Fr γ ρ₀ R K T r Tm hflow hr hTm (e i) (e i) _ _ _ s 1 τ 0 hw hw hw h h1).2.1
        rw [hcv, hs1, one_mul, div_self (hunit i z hz)])
      (fun i j l z hz hφ => by
        obtain ⟨hil, hspO, hco⟩ := hsp3 i j l z hz hφ
        obtain ⟨s₁, τ₁, h1⟩ := hHit i j z hz
        obtain ⟨s₂, τ₂, h2⟩ := hHit j l _ hspO
        have hφM : storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z)) =
            storedMoser Y l false (storedPoint Y i l z) := by rw [hco]
        have hri := hrate i z (hzU i j z hz)
        have hrj := hrate j _ (hspU i j z hz)
        show ob_hitTime e Fr γ Tm Y i l z =
          ob_hitTime e Fr γ Tm Y i j z + c i j z * ob_hitTime e Fr γ Tm Y j l (φ i j z)
        rw [hφS i j z hz]
        exact ob_hitTime_cocycle hClock1 est unique compose reparam hflow hr0 hr h3 hTm h4 e Y
          i j l z (hMemb i z (hzU i j z hz)) (hMemb j _ (hspU i j z hz))
          (hMemb l _ (hspU i l z hil)) hφM h1 h2 hri.1 hri.2 hrj.1 hrj.2
          (hunit j _ (hspU i j z hz)) (hc i j z hz s₁ τ₁ h1))
      (fun i j l z hz hφ => by
        obtain ⟨hil, hspO, hco⟩ := hsp3 i j l z hz hφ
        obtain ⟨s₁, τ₁, h1⟩ := hHit i j z hz
        obtain ⟨s₂, τ₂, h2⟩ := hHit j l _ hspO
        have hφM : storedMoser Y l false (storedPoint Y j l (storedPoint Y i j z)) =
            storedMoser Y l false (storedPoint Y i l z) := by rw [hco]
        have h12 := (ob_physHitTime_compose unique compose hflow hr0 hr h3 hTm e Y i j l z
          (hMemb i z (hzU i j z hz)) (hMemb j _ (hspU i j z hz)) (hMemb l _ (hspU i l z hil))
          hφM h1 h2).1
        have hs₁ := hs_ne i j z hz s₁ τ₁ h1
        have hs₂ := hs_ne j l _ hspO s₂ τ₂ h2
        have haj := hunit j _ (hspU i j z hz)
        have hal := hunit l _ (hspU i l z hil)
        have c1 := hc i j z hz s₁ τ₁ h1
        have c2 := hc j l _ hspO s₂ τ₂ h2
        have c3 := hc i l z hil (s₁ * s₂) _ h12
        rw [hco] at c2
        rw [hφS i j z hz, c1, c2, c3]
        field_simp)
      (fun i j z hz => by
        rw [hφS i j z hz]
        obtain ⟨s₁, τ₁, h1⟩ := hHit i j z hz
        have hzi := hzU i j z hz
        have hzj := hspU i j z hz
        have hri := hrate i z hzi
        have hrj := hrate j _ hzj
        have hgerm := ob_ray_germ hClock1 est unique reparam hflow hr0 hr hTm h4 e Y i j z
          (hMemb i z hzi) (hMemb j _ hzj) h1 hri.1 hri.2 hrj.1 hrj.2 (hunit i z hzi)
          (hc i j z hz s₁ τ₁ h1)
        have hgerm' : (fun s => Y (.density false) (an20Ray e Fr γ Y (4 * r) j (storedPoint Y i j z) s))
            =ᶠ[𝓝 0] fun s => (fun s => Y (.density false) (an20Ray e Fr γ Y (4 * r) i z s))
              (ob_hitTime e Fr γ Tm Y i j z + c i j z * s) := by
          filter_upwards [hgerm] with s hs; rw [hs]
        exact ob_potential_reparam_on (hF i z hzi).1 (hF j _ hzj).1 (hF i z hzi).2 (hF j _ hzj).2
          (hjet i z hzi) (hjet j _ hzj) (hanal i z hzi) (hanal j _ hzj) (hnz j _ hzj)
          (hτR' i j z hz) hgerm')
      hd'
  refine ⟨⟨⟨hd, ?_, ?_⟩, ?_⟩, hdiff, ?_⟩
  · intro i x hx
    have hxO : x ∈ O i i := by rw [(hA.2.2.1 i).1]; exact hx
    show ob_diag (c i i x) * Fu i x (an49HypHitTime e Fr γ ρ Y i i x) = 1
    rw [hτ i i x hxO]
    exact h2 i x hx
  · intro i j l x hx hφx
    have hxl : x ∈ O i l := (hA.2.2.2.2.2.2.1 i j l x hx hφx).1
    show ob_diag (c j l (φ i j x)) * Fu j (φ i j x) (an49HypHitTime e Fr γ ρ Y j l (φ i j x)) *
        (ob_diag (c i j x) * Fu i x (an49HypHitTime e Fr γ ρ Y i j x)) =
      ob_diag (c i l x) * Fu i x (an49HypHitTime e Fr γ ρ Y i l x)
    rw [hτ j l _ hφx, hτ i j x hx, hτ i l x hxl]
    exact h3' i j l x hx hφx
  · intro i j z hz
    have hφz : φ i j z ∈ O j i := hA.2.2.2.2.1 i j hz
    show (ob_diag (c i j z) * Fu i z (an49HypHitTime e Fr γ ρ Y i j z))⁻¹ =
      ob_diag (c j i (φ i j z)) * Fu j (φ i j z) (an49HypHitTime e Fr γ ρ Y j i (φ i j z))
    rw [hτ i j z hz, hτ j i _ hφz]
    exact hrev i j z hz
  · intro i j z hz hzi _
    have hzj := hspU i j z hz
    show opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y (4 * r) j (φ i j z) s)) 0 =
      (ob_diag (c i j z) * Fu i z (an49HypHitTime e Fr γ ρ Y i j z)).mulVec
        (opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y (4 * r) i z s)) 0)
    rw [hφS i j z hz, hτ i j z hz]
    obtain ⟨s₁, τ₁, h1⟩ := hHit i j z hz
    have hri := hrate i z hzi
    have hrj := hrate j _ hzj
    have hgerm := ob_ray_germ hClock1 est unique reparam hflow hr0 hr hTm h4 e Y i j z
      (hMemb i z hzi) (hMemb j _ hzj) h1 hri.1 hri.2 hrj.1 hrj.2 (hunit i z hzi)
      (hc i j z hz s₁ τ₁ h1)
    have hgerm' : (fun s => Y (.density false) (an20Ray e Fr γ Y (4 * r) j (storedPoint Y i j z) s))
        =ᶠ[𝓝 0] fun s => (fun s => Y (.density false) (an20Ray e Fr γ Y (4 * r) i z s))
          (ob_hitTime e Fr γ Tm Y i j z + c i j z * s) := by
      filter_upwards [hgerm] with s hs; rw [hs]
    exact ob_cauchy_transition_of_jet (hjet i z hzi _ (hτR' i j z hz))
      (hanal i z hzi _ (hτR' i j z hz)).differentiableAt hgerm'

end ProjectiveTwistorEinsteinGerms.Cards
