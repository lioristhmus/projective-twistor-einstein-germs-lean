module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an26_physical_tsg_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an23_physical_tsg
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_sky_screen_evaluation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_nondeg
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_sky_through_actual_flight
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_compose
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Proof of `T_6_2_an26_physical_tsg_ray` (Section 6.2, block AN26)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private theorem s_an23_reverse_flight (reparam : T_4_2_flow_reparam) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {y k₁ x₁ k₁' x₀ k₀ : Point} {s₁ s₂ τ₁ τ₂ : ℂ}
    (hy : ‖y‖ < R) (hk₁ : ‖k₁‖ < K) (hx₁ : ‖x₁‖ < R) (hk₁' : ‖k₁'‖ < K)
    (hx₀ : ‖x₀‖ < R) (hk₀ : ‖k₀‖ < K) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hτ₁ : ‖τ₁‖ < T) (hτ₂ : ‖τ₂‖ < T) (hτ : ‖τ₁ + s₁⁻¹ * τ₂‖ < T)
    (hu₀ : ‖-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)‖ < T)
    (h1 : γ y k₁ τ₁ = x₁) (h1' : deriv (γ y k₁) τ₁ = s₁ • k₁')
    (h2 : γ x₁ k₁' τ₂ = x₀) (h2' : deriv (γ x₁ k₁') τ₂ = s₂ • k₀) :
    γ x₀ k₀ (-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)) = y := by
  have hmet : ∀ y : Point, ‖y‖ < ρ₀ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0 :=
    fun y hy => ⟨(hflow.2.2.2.2.1 y hy).1, (hflow.2.2.2.2.1 y hy).2.2⟩
  have hgeo := hflow.2.2.2.2.2.2.1
  have hbd := hflow.2.2.2.2.2.2.2.2.1
  have hT0 : 0 < T := by linarith [hflow.1, hflow.2.1]
  have hs : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  have hk : s₁⁻¹ • deriv (γ y k₁) τ₁ = k₁' := by
    rw [h1', smul_smul, inv_mul_cancel₀ hs₁, one_smul]
  have A := reparam g γ ρ₀ R K T hmet hgeo hbd y k₁ τ₁ s₁⁻¹ hy hk₁ hτ₁
    (by rw [h1]; exact hx₁) (by rw [hk]; exact hk₁') τ₂ hτ₂ hτ
  rw [hk, h1, h2, h2'] at A
  obtain ⟨hA1, hA2⟩ := A
  have hD : deriv (γ y k₁) (τ₁ + s₁⁻¹ * τ₂) = (s₁ * s₂) • k₀ := by
    have h := congrArg (fun v : Point => s₁ • v) hA2
    simp only [smul_smul, mul_inv_cancel₀ hs₁, one_smul] at h
    exact h.symm
  have hk0 : (s₁ * s₂)⁻¹ • deriv (γ y k₁) (τ₁ + s₁⁻¹ * τ₂) = k₀ := by
    rw [hD, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h0 : τ₁ + s₁⁻¹ * τ₂ + (s₁ * s₂)⁻¹ * (-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)) = 0 := by
    rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hs, neg_one_mul, add_neg_cancel]
  have B := reparam g γ ρ₀ R K T hmet hgeo hbd y k₁ (τ₁ + s₁⁻¹ * τ₂) (s₁ * s₂)⁻¹ hy hk₁ hτ
    (by rw [← hA1]; exact hx₀) (by rw [hk0]; exact hk₀) (-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)) hu₀
    (by rw [h0, norm_zero]; exact hT0)
  rw [hk0, ← hA1, h0] at B
  obtain ⟨hy0, hyd, -⟩ := hgeo.2 y k₁ hy hk₁
  rw [hy0, hyd] at B
  exact B.1

private theorem s_an26_reverse_time (reparam : T_4_2_flow_reparam) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    (hest : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      ‖γ x k t - x - t • k‖ ≤ ‖t‖ / 100)
    {y k₁ x₁ k₁' x₀ k₀ : Point} {s₁ s₂ τ₁ τ₂ : ℂ}
    (hy : ‖y‖ < R) (hk₁ : ‖k₁‖ < K) (hx₁ : ‖x₁‖ < R) (hk₁' : ‖k₁'‖ < K)
    (hx₀ : ‖x₀‖ < R) (hk₀ : ‖k₀‖ < K) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hτ₁ : ‖τ₁‖ < T) (hτ₂ : ‖τ₂‖ < T) (hτ : ‖τ₁ + s₁⁻¹ * τ₂‖ < T)
    (p : Index) (hx₀p : x₀ p = 0) (hk₀p : 21 / 25 ≤ ‖k₀ p‖)
    (hsmall : 25 / 21 * (‖y‖ + ‖τ₁ + s₁⁻¹ * τ₂‖ / 50) < T)
    (h1 : γ y k₁ τ₁ = x₁) (h1' : deriv (γ y k₁) τ₁ = s₁ • k₁')
    (h2 : γ x₁ k₁' τ₂ = x₀) (h2' : deriv (γ x₁ k₁') τ₂ = s₂ • k₀) :
    ∃ τ : ℂ, ‖τ‖ < T ∧ γ x₀ k₀ τ = y := by
  have hmet : ∀ y : Point, ‖y‖ < ρ₀ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0 :=
    fun y hy => ⟨(hflow.2.2.2.2.1 y hy).1, (hflow.2.2.2.2.1 y hy).2.2⟩
  have hgeo := hflow.2.2.2.2.2.2.1
  have hbd := hflow.2.2.2.2.2.2.2.2.1
  have hk : s₁⁻¹ • deriv (γ y k₁) τ₁ = k₁' := by
    rw [h1', smul_smul, inv_mul_cancel₀ hs₁, one_smul]
  have A := reparam g γ ρ₀ R K T hmet hgeo hbd y k₁ τ₁ s₁⁻¹ hy hk₁ hτ₁
    (by rw [h1]; exact hx₁) (by rw [hk]; exact hk₁') τ₂ hτ₂ hτ
  rw [hk, h1, h2, h2'] at A
  obtain ⟨hA1, hA2⟩ := A
  have hD : deriv (γ y k₁) (τ₁ + s₁⁻¹ * τ₂) = (s₁ * s₂) • k₀ := by
    have h := congrArg (fun v : Point => s₁ • v) hA2
    simp only [smul_smul, mul_inv_cancel₀ hs₁, one_smul] at h
    exact h.symm
  have E1 := hest y k₁ (τ₁ + s₁⁻¹ * τ₂) hy hk₁ hτ
  rw [← hA1] at E1
  have E1p : ‖y p + (τ₁ + s₁⁻¹ * τ₂) * k₁ p‖ ≤ ‖τ₁ + s₁⁻¹ * τ₂‖ / 100 := by
    have h := (norm_le_pi_norm (x₀ - y - (τ₁ + s₁⁻¹ * τ₂) • k₁) p).trans E1
    have e : (x₀ - y - (τ₁ + s₁⁻¹ * τ₂) • k₁) p = -(y p + (τ₁ + s₁⁻¹ * τ₂) * k₁ p) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx₀p]
      ring
    rw [e, norm_neg] at h
    exact h
  have E2 := (hflow.2.2.2.2.2.2.2.2.2.2.2.1 y k₁ _ hy hk₁ hτ).1
  rw [hD] at E2
  have E2p : ‖(s₁ * s₂) * k₀ p - k₁ p‖ ≤ 1 / 100 := by
    have h := (norm_le_pi_norm ((s₁ * s₂) • k₀ - k₁) p).trans E2
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  have hyp : ‖y p‖ ≤ ‖y‖ := norm_le_pi_norm y p
  have hMb : ‖s₁ * s₂‖ * ‖k₀ p‖ ≤ ‖k₁ p‖ + 1 / 100 := by
    have h := norm_le_norm_add_norm_sub' ((s₁ * s₂) * k₀ p) (k₁ p)
    rw [norm_mul] at h
    linarith
  have hAa : ‖τ₁ + s₁⁻¹ * τ₂‖ * ‖k₁ p‖ ≤ ‖y‖ + ‖τ₁ + s₁⁻¹ * τ₂‖ / 100 := by
    have h := norm_le_norm_add_norm_sub' ((τ₁ + s₁⁻¹ * τ₂) * k₁ p) (y p + (τ₁ + s₁⁻¹ * τ₂) * k₁ p)
    rw [norm_mul] at h
    have e : y p + (τ₁ + s₁⁻¹ * τ₂) * k₁ p - (τ₁ + s₁⁻¹ * τ₂) * k₁ p = y p := by ring
    rw [norm_sub_rev, e] at h
    linarith
  have hA : 0 ≤ ‖τ₁ + s₁⁻¹ * τ₂‖ := norm_nonneg _
  have hM : 0 ≤ ‖s₁ * s₂‖ := norm_nonneg _
  have k1 : ‖s₁ * s₂‖ * ‖τ₁ + s₁⁻¹ * τ₂‖ * (21 / 25) ≤
      ‖s₁ * s₂‖ * ‖τ₁ + s₁⁻¹ * τ₂‖ * ‖k₀ p‖ :=
    mul_le_mul_of_nonneg_left hk₀p (mul_nonneg hM hA)
  have k2 : ‖τ₁ + s₁⁻¹ * τ₂‖ * (‖s₁ * s₂‖ * ‖k₀ p‖) ≤
      ‖τ₁ + s₁⁻¹ * τ₂‖ * (‖k₁ p‖ + 1 / 100) :=
    mul_le_mul_of_nonneg_left hMb hA
  have hu₀ : ‖-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)‖ < T := by
    rw [norm_mul (-(s₁ * s₂)), norm_neg]
    nlinarith [k1, k2, hAa, hsmall]
  exact ⟨_, hu₀, s_an23_reverse_flight reparam hflow hy hk₁ hx₁ hk₁' hx₀ hk₀ hs₁ hs₂ hτ₁ hτ₂ hτ
    hu₀ h1 h1' h2 h2'⟩

private theorem s_an26_p1Normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem s_an26_sky_incidence (reparam : T_4_2_flow_reparam) (est : T_4_2_hit_estimates)
    (sbe : T_4_2_sky_branch_estimates) (sbr : T_4_2_sky_branch) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hTm : 3 * r ≤ Tm) (hTmT : Tm ≤ T) {ι : Type} (e : ι ≃ Bool × Bool)
    (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (htrans : IsHitTransition F γ Tm r e φ₀)
    (i : ι) (x : Point) (hx : ‖x‖ < r / 5) (a b : Bool) (ζ : ℂ × ℂ)
    (hin : AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e x a b ζ) i) :
    ∃ τ : ℂ, ‖τ‖ < T ∧
      γ (hitBase (e i) (atlasCoord φ₀ (skyFamily F γ Tm r e x a b ζ) i))
        (canonDir F (e i) (atlasCoord φ₀ (skyFamily F γ Tm r e x a b ζ) i)) τ = x := by
  have hz1 : ‖(skyCoord a b ζ).1‖ < 5 / 4 :=
    lt_of_le_of_lt (s_an26_p1Normal_le a ζ.1) (by norm_num)
  have hz2 : ‖(skyCoord a b ζ).2‖ < 5 / 4 :=
    lt_of_le_of_lt (s_an26_p1Normal_le b ζ.2) (by norm_num)
  have hbr := ((sbr g F γ ρ₀ R K T r Tm hflow hr hrR hTm hTmT).1 x (skyChart a b ζ)
    (skyCoord a b ζ) hx hz1 hz2).1
  obtain ⟨-, hk₁K, -, hbe⟩ := sbe g F γ ρ₀ R K T r Tm hflow hr hrR hTm hTmT x
    (skyChart a b ζ) (skyCoord a b ζ) hx hz1 hz2
  obtain ⟨hτ₁b, -, hs₁lo, -, -⟩ := hbe _ _ _ hbr
  obtain ⟨hw₁, hs₁, hτ₁, h1, h1'⟩ := hbr
  have hin' : (skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).1 ∈
      hitOverlap F γ Tm r (e (e.symm (skyChart a b ζ))) (e i) := hin
  obtain ⟨hφc, s₂, τ₂, hit2, -⟩ := htrans (e.symm (skyChart a b ζ)) i _ hin'
  rw [Equiv.apply_symm_apply] at hit2
  obtain ⟨hτ₂, h2, h2'⟩ := hit2
  obtain ⟨hest1, hest2, hest3⟩ := est g F γ ρ₀ R K T hflow
  have hw₁c : (skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).1 ∈
      canonChart r (skyChart a b ζ) := hw₁
  obtain ⟨-, hs₂lo, -, -⟩ := hest3 r Tm hrR hTmT (skyChart a b ζ) (e i) _ _ s₂ τ₂ hw₁c hφc
    ⟨hτ₂, h2, h2'⟩
  have hτ₂b := (hest3 r Tm hrR hTmT (skyChart a b ζ) (e i) _ _ s₂ τ₂ hw₁c hφc
    ⟨hτ₂, h2, h2'⟩).1
  have hk₁' := (hest1 (skyChart a b ζ) _ (hw₁c.1.trans_le hrR) hw₁c.2.1 hw₁c.2.2).2.2
  obtain ⟨-, hk₀p1, hk₀⟩ := hest1 (e i) _ (hφc.1.trans_le hrR) hφc.2.1 hφc.2.2
  have hs₂ : s₂ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs₂lo
    norm_num at hs₂lo
  have hk₀p : 21 / 25 ≤ ‖canonDir F (e i) (φ₀ (e.symm (skyChart a b ζ)) i
      (skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).1) (p1Hat (e i).1, p1Hat (e i).2)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (canonDir F (e i) (φ₀ (e.symm (skyChart a b ζ)) i
      (skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).1) (p1Hat (e i).1, p1Hat (e i).2))
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hx₀p : hitBase (e i) (φ₀ (e.symm (skyChart a b ζ)) i
      (skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).1)
      (p1Hat (e i).1, p1Hat (e i).2) = 0 := by
    simp [hitBase]
  have hs1pos : 0 < ‖(skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).2.1‖ := by
    linarith
  have hq : ‖τ₂‖ / ‖(skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).2.1‖ ≤
      25 / 17 * r := by
    rw [div_le_iff₀ hs1pos]
    nlinarith [mul_le_mul_of_nonneg_left hs₁lo hr.le]
  have hτ' : ‖(skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).2.2 +
      (skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).2.1⁻¹ * τ₂‖ < 2 * r := by
    have hn := norm_add_le (skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).2.2
      ((skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).2.1⁻¹ * τ₂)
    rw [norm_mul, norm_inv] at hn
    have hq' : ‖(skyBranch F γ Tm r x (skyChart a b ζ) (skyCoord a b ζ)).2.1‖⁻¹ * ‖τ₂‖ ≤
        25 / 17 * r := by
      rw [inv_mul_eq_div]
      exact hq
    linarith
  exact s_an26_reverse_time reparam hflow hest2 (by linarith) hk₁K (hw₁c.1.trans_le hrR) hk₁'
    (hφc.1.trans_le hrR) hk₀ hs₁ hs₂ (hτ₁.trans_le hTmT) (hτ₂.trans_le hTmT) (by linarith)
    (p1Hat (e i).1, p1Hat (e i).2) hx₀p hk₀p (by linarith) h1 h1' h2 h2'

private theorem s_an26_hinc (reparam : T_4_2_flow_reparam) (est : T_4_2_hit_estimates)
    (sbe : T_4_2_sky_branch_estimates) (sbr : T_4_2_sky_branch) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hTm : 3 * r ≤ Tm) (hTmT : Tm ≤ T) {ι : Type} (e : ι ≃ Bool × Bool)
    (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (htrans : IsHitTransition F γ Tm r e φ₀)
    (i : ι) (a b : Bool) (Γ : ℂ → Point) (lab : ℂ → ℂ × ℂ) (D : Set ℂ)
    (hxr : ∀ u ∈ D, ‖Γ u‖ < r / 5)
    (hnear : ∀ u ∈ D, ∀ᶠ ζ in 𝓝 (lab u), AtlasInChart
      (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e (Γ u) a b ζ) i) :
    ∀ u ∈ D, ∀ᶠ ζ in 𝓝 (lab u), ∃ τ : ℂ, ‖τ‖ < T ∧
      γ (hitBase (e i) (atlasCoord φ₀ (skyFamily F γ Tm r e (Γ u) a b ζ) i))
        (canonDir F (e i) (atlasCoord φ₀ (skyFamily F γ Tm r e (Γ u) a b ζ) i)) τ = Γ u :=
  fun u hu => (hnear u hu).mono fun ζ hζ =>
    s_an26_sky_incidence reparam est sbe sbr hflow hr hrR hTm hTmT e φ₀ htrans i (Γ u)
      (hxr u hu) a b ζ hζ

private theorem s_an26_hk00 (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) :
    21 / 25 ≤ ‖canonDir F c w (p1Hat c.1, p1Hat c.2)‖ ∧
      canonDir F c w (p1Hat c.1, p1Hat c.2) ≠ 0 := by
  have h1 := ((est g F γ ρ₀ R K T hflow).1 c w hw.1 hw.2.1 hw.2.2).2.1
  have h := norm_sub_norm_le (1 : ℂ) (canonDir F c w (p1Hat c.1, p1Hat c.2))
  rw [norm_sub_rev, norm_one] at h
  have h21 : 21 / 25 ≤ ‖canonDir F c w (p1Hat c.1, p1Hat c.2)‖ := by linarith
  refine ⟨h21, fun h0 => ?_⟩
  rw [h0, norm_zero] at h21
  norm_num at h21

private theorem s_an26_hp (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) (u : ℂ) (hu : ‖u‖ < T) :
    deriv (γ (hitBase c w) (canonDir F c w)) u (p1Hat c.1, p1Hat c.2) ≠ 0 := by
  have hk := (s_an26_hk00 est hflow c hw).1
  have hkK := ((est g F γ ρ₀ R K T hflow).1 c w hw.1 hw.2.1 hw.2.2).2.2
  have hd := (hflow.2.2.2.2.2.2.2.2.2.2.2.1 _ _ u hw.1 hkK hu).1
  intro h0
  have h := (norm_le_pi_norm (deriv (γ (hitBase c w) (canonDir F c w)) u - canonDir F c w)
    (p1Hat c.1, p1Hat c.2)).trans hd
  rw [Pi.sub_apply, h0, zero_sub, norm_neg] at h
  linarith

private theorem s_an26_hitBase_analytic' (c : Bool × Bool) (w : Fin 5 → ℂ) :
    AnalyticAt ℂ (hitBase c) w := by
  rw [analyticAt_pi_iff]
  intro p
  have hl : ∀ i : Fin 5, AnalyticAt ℂ (fun w : Fin 5 → ℂ => w i) w :=
    fun i => analyticAt_pi_iff.mp analyticAt_id i
  show AnalyticAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact analyticAt_const
  · exact hl 0
  · exact hl 1
  · exact hl 2

private theorem s_an26_canonChart_isOpen' (R : ℝ) (c : Bool × Bool) : IsOpen (canonChart R c) := by
  have hb : Continuous (hitBase c) :=
    continuous_iff_continuousAt.2 fun w => (s_an26_hitBase_analytic' c w).continuousAt
  have h3 : Continuous (fun w : Fin 5 → ℂ => w 3) := continuous_apply 3
  have h4 : Continuous (fun w : Fin 5 → ℂ => w 4) := continuous_apply 4
  exact (isOpen_lt (continuous_norm.comp hb) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp h3) continuous_const).inter
      (isOpen_lt (continuous_norm.comp h4) continuous_const))

private theorem s_an26_hinj (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w₀ : Fin 5 → ℂ}
    (hw : w₀ ∈ canonChart R c) :
    ∀ᶠ w' in 𝓝 w₀, ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T →
      γ (hitBase c w') (canonDir F c w') t (p1Hat c.1, p1Hat c.2) =
        γ (hitBase c w') (canonDir F c w') t' (p1Hat c.1, p1Hat c.2) → t = t' := by
  filter_upwards [(s_an26_canonChart_isOpen' R c).mem_nhds hw] with w' hw'
  have hk := (s_an26_hk00 est hflow c hw').1
  have hkK := ((est g F γ ρ₀ R K T hflow).1 c w' hw'.1 hw'.2.1 hw'.2.2).2.2
  exact hflow.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ hw'.1 hkK (by linarith)

private theorem s_an26_frame_det {g : MetricField} {R : ℝ} {F : Point → Matrix Index Index ℂ}
    (hrad : IsRadialFrameOn g R F) {x : Point} (hx : ‖x‖ < R) : (F x).det ≠ 0 := by
  intro h0
  have hm := congrArg Matrix.det (hrad.2 x (mem_ball_zero_iff.mpr hx)).2.1
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hm
  have h1 := congrArg Matrix.det metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one, ← hm, mul_zero] at h1
  exact zero_ne_one h1

private theorem s_an23_physicalSky_diff_contact (eval : T_5_3_sky_screen_evaluation)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hflow : IsHitFlowData g F γ ρ R K T) (hr : 0 < r) (hrR : r ≤ R) (hTm : 3 * r ≤ Tm)
    (hTmT : Tm ≤ T) (htrans : IsHitTransition F γ Tm r e φ)
    (x : MPt) (hx : ‖x‖ < r / 5) (a b : Bool) (z : ℂ × ℂ) (i : ι)
    (hin : AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e x a b z) i) :
    DifferentiableAt ℂ (fun y => atlasCoord φ (skyFamily F γ Tm r e x a b y) i) z ∧
    ∀ t : ℂ × ℂ, hilbertForm g F e i (atlasCoord φ (skyFamily F γ Tm r e x a b z) i)
      (fderiv ℂ (fun y => atlasCoord φ (skyFamily F γ Tm r e x a b y) i) z t) = 0 := by
  have h := eval g F γ ρ R K T r Tm ι e φ hflow hr hrR hTm hTmT
    htrans x hx a b z i hin
  let q2 : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y =>
    atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) i
  have hs : Function.Surjective (fderiv ℂ q2 (x, z)) := h.1
  have hd2 : DifferentiableAt ℂ q2 (x, z) := by
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at hs
    obtain ⟨v, hv⟩ := hs (Pi.single 0 1)
    have h0 := congrFun hv 0
    simp at h0
  have hpair : HasFDerivAt (fun y : ℂ × ℂ => (x, y))
      ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ))) z :=
    (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
  have hq : HasFDerivAt (fun y => atlasCoord φ (skyFamily F γ Tm r e x a b y) i)
      ((fderiv ℂ q2 (x, z)).comp
        ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ)))) z :=
    HasFDerivAt.comp (g := q2) z hd2.hasFDerivAt hpair
  refine ⟨hq.differentiableAt, fun t => ?_⟩
  rw [hq.fderiv]
  have hα := (h.2 (0 : MPt) t).1
  have hval : ((fderiv ℂ q2 (x, z)).comp
      ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ)))) t =
      fderiv ℂ q2 (x, z) (0, t) := by
    simp
  rw [hval]
  exact hα.2 (by simp [metricPair])

private theorem s_an26_canonDir_analytic {g : MetricField} {R : ℝ}
    {F : Point → Matrix Index Index ℂ} (hrad : IsRadialFrameOn g R F) (c : Bool × Bool)
    {w : Fin 5 → ℂ} (hw : ‖hitBase c w‖ < R) : AnalyticAt ℂ (canonDir F c) w := by
  rw [analyticAt_pi_iff]
  intro p
  have hF : ∀ a b : Index, AnalyticAt ℂ (fun w : Fin 5 → ℂ => F (hitBase c w) a b) w :=
    fun a b => AnalyticAt.comp (g := fun y => F y a b) (f := hitBase c)
      ((hrad.2 _ (mem_ball_zero_iff.mpr hw)).1 a b) (s_an26_hitBase_analytic' c w)
  have h3 : AnalyticAt ℂ (fun w : Fin 5 → ℂ => w 3) w := analyticAt_pi_iff.mp analyticAt_id 3
  have h4 : AnalyticAt ℂ (fun w : Fin 5 → ℂ => w 4) w := analyticAt_pi_iff.mp analyticAt_id 4
  have hN : ∀ q : Index, AnalyticAt ℂ (fun w : Fin 5 → ℂ => nullDir c (hitDir w) q) w := by
    intro q
    show AnalyticAt ℂ (fun w : Fin 5 → ℂ =>
      (if q.1 = p1Hat c.1 then (1 : ℂ) else w 3) * (if q.2 = p1Hat c.2 then (1 : ℂ) else w 4)) w
    split_ifs
    · exact analyticAt_const.mul analyticAt_const
    · exact analyticAt_const.mul h4
    · exact h3.mul analyticAt_const
    · exact h3.mul h4
  show AnalyticAt ℂ (fun w : Fin 5 → ℂ =>
    ∑ b : Index, F (hitBase c w) p b * nullDir c (hitDir w) b) w
  exact Finset.analyticAt_fun_sum Finset.univ (fun b _ => (hF p b).mul (hN b))

private theorem s_an26_physical_tangentSkyGraph (htsg : T_6_2_an23_physical_tsg)
    (eval : T_5_3_sky_screen_evaluation) (reparam : T_4_2_flow_reparam)
    (est : T_4_2_hit_estimates) (sbe : T_4_2_sky_branch_estimates) (sbr : T_4_2_sky_branch)
    (hnd : T_4_2_hilbert_nondeg)
    {ι : Type} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ R K T)
    {r Tm : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hTm : 3 * r ≤ Tm) (hTmT : Tm ≤ T)
    (e : ι ≃ Bool × Bool) (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (htrans : IsHitTransition F γ Tm r e φ₀)
    (i : ι) (w₀ : Fin 5 → ℂ) (hw : w₀ ∈ canonChart R (e i))
    (H : ℂ → Matrix Index Index ℂ)
    (hH : ∀ t : ℂ, ‖t‖ < T →
      (H t).col (0, 0) = deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t) * H t =
        Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) ∧
      ∀ a : Index, HasDerivAt (fun s => (H s).col a)
        (-christoffelAction g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t)
          (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t) ((H t).col a)) t)
    (T' : ℝ) (hT' : 0 < T') (hT'T : T' ≤ T) (Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hpair : IsNormalizedScreenJacobiPair T'
      (fun t => opticalScreenCurvature g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t)
        (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t) (fun l => (H t).col (1, l)))
      Y V Z W)
    (D : Set ℂ) (hD : IsOpen D) (hDT : ∀ u ∈ D, ‖u‖ < T')
    (a b : Bool) (lab : ℂ → ℂ × ℂ)
    (hlab : DifferentiableOn ℂ lab D)
    (hY : ∀ u ∈ D, (Y u).det ≠ 0)
    (hM : DifferentiableOn ℂ (fun u => (Y u)⁻¹ * Z u) D)
    (hM' : ∀ u ∈ D, (matDeriv 1 (fun s => (Y s)⁻¹ * Z s) u).det ≠ 0)
    (hpt : ∀ u ∈ D, AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
        (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b (lab u)) i ∧
      atlasCoord φ₀ (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b
        (lab u)) i = w₀)
    (hxr : ∀ u ∈ D, ‖γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u‖ < r / 5)
    (hnear : ∀ u ∈ D, ∀ᶠ ζ in 𝓝 (lab u), AtlasInChart
      (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b ζ) i) :
    ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
      IsTangentSkyGraph (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ₀ (hilbertForm g F e)
        (skyFamily F γ Tm r e) i w₀ a b (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) lab ef fr D
        (fun u => (Y u)⁻¹ * Z u) := by
  have hrad := hflow.2.2.2.2.2.1
  have hbR : ‖hitBase (e i) w₀‖ < R := hw.1
  have hkK : ‖canonDir F (e i) w₀‖ < K :=
    ((est g F γ ρ R K T hflow).1 (e i) w₀ hw.1 hw.2.1 hw.2.2).2.2
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin 5 → ℂ, hilbertForm g F e i w₀ ξ ≠ 0 := by
    by_contra h
    apply (hnd g F γ ρ R K T R ι e hflow le_rfl i w₀ hw).1
    refine ContinuousLinearMap.ext fun v => ?_
    simpa using not_not.mp (not_exists.mp h v)
  have hΓ : DifferentiableOn ℂ (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) D := by
    intro u hu
    have hu' : ‖u‖ < T := lt_of_lt_of_le (hDT u hu) hT'T
    have hX : AnalyticAt ℂ (fun v : Point × Point × ℂ => γ v.1 v.2.1 v.2.2)
        (hitBase (e i) w₀, canonDir F (e i) w₀, u) :=
      hflow.2.2.2.2.2.2.2.2.2.1 _ ⟨hbR, hkK, hu'⟩
    have hin : AnalyticAt ℂ (fun t : ℂ => (hitBase (e i) w₀, canonDir F (e i) w₀, t)) u :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    exact (AnalyticAt.comp (g := fun v : Point × Point × ℂ => γ v.1 v.2.1 v.2.2)
      (f := fun t : ℂ => (hitBase (e i) w₀, canonDir F (e i) w₀, t)) hX
      hin).differentiableAt.differentiableWithinAt
  have hkne : ∀ u ∈ D, (F (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u)).mulVec
      (nullDir (a, b) (lab u)) ≠ 0 := by
    intro u hu h0
    have hdet := s_an26_frame_det hrad
      (show ‖γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u‖ < R by linarith [hxr u hu])
    have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
    have h1 := congrFun hv (p1Hat a, p1Hat b)
    simp [nullDir, p1Spinor] at h1
  have hα : ∀ u ∈ D, ∀ t, hilbertForm g F e i w₀
      (fderiv ℂ (fun w' => atlasCoord φ₀
          (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b w') i)
        (lab u) t) = 0 := by
    intro u hu t
    have h := (s_an23_physicalSky_diff_contact eval g F γ ρ R K T r Tm ι e φ₀ hflow hr hrR hTm hTmT
      htrans _ (hxr u hu) a b (lab u) i (hpt u hu).1).2 t
    rw [(hpt u hu).2] at h
    exact h
  have hqd : ∀ u ∈ D, DifferentiableAt ℂ (fun ζ => atlasCoord φ₀
      (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b ζ) i) (lab u) :=
    fun u hu => (s_an23_physicalSky_diff_contact eval g F γ ρ R K T r Tm ι e φ₀ hflow hr hrR hTm
      hTmT htrans _ (hxr u hu) a b (lab u) i (hpt u hu).1).1
  exact htsg hflow hr hrR hTm hTmT e φ₀ htrans
    i w₀ hw (s_an26_canonDir_analytic hrad (e i) hw.1) (s_an26_hk00 est hflow (e i) hw).2
    (s_an26_frame_det hrad hw.1) H hH T' hT' hT'T Y V Z W hpair D hD hDT a b lab hΓ hlab hY hM
    hM' hpt hxr hkne hα ξ hξ (p1Hat (e i).1, p1Hat (e i).2)
    (fun u hu => s_an26_hp est hflow (e i) hw u (lt_of_lt_of_le (hDT u hu) hT'T))
    (s_an26_hinj est hflow (e i) hw) hqd
    (s_an26_hinc reparam est sbe sbr hflow hr hrR hTm hTmT e φ₀ htrans i a b
      (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) lab D hxr hnear)

private theorem s_an26_pair_frame (A G : Matrix Index Index ℂ) (u : Point) :
    metricPair (A.transpose * G * A) u u = metricPair G (A.mulVec u) (A.mulVec u) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private theorem s_an26_null_decomp (nr : T_4_2_null_readout) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {t : ℂ} (ht : ‖t‖ < T)
    (hx : ‖γ (hitBase c w) (canonDir F c w) t‖ < R) (ha : an28Amp F γ c w t ≠ 0) :
    deriv (γ (hitBase c w) (canonDir F c w)) t =
      an28Amp F γ c w t • (F (γ (hitBase c w) (canonDir F c w) t)).mulVec
        (nullDir c (an49Lab F γ c w t)) := by
  have hrad := hflow.2.2.2.2.2.1
  have hb : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K := hflow.2.2.2.2.2.2.2.1 c _ (hitDir w) hb hw.2.1 hw.2.2
  have hFx := (hrad.2 _ (mem_ball_zero_iff.mpr hx)).2.1
  have hdet := s_an26_frame_det hrad hx
  have hU : IsUnit (F (γ (hitBase c w) (canonDir F c w) t)).det := isUnit_iff_ne_zero.mpr hdet
  have hFv : (F (γ (hitBase c w) (canonDir F c w) t)).mulVec (an28Vel F γ c w t) =
      deriv (γ (hitBase c w) (canonDir F c w)) t := by
    rw [an28Vel, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hk0 : metricPair (g (hitBase c w)) (canonDir F c w) (canonDir F c w) = 0 := by
    have h := s_an26_pair_frame (F (hitBase c w)) (g (hitBase c w)) (nullDir c (hitDir w))
    rw [(hrad.2 _ (mem_ball_zero_iff.mpr hb)).2.1, nr.1 c (hitDir w)] at h
    exact h.symm
  have hnull : metricPair metric (an28Vel F γ c w t) (an28Vel F γ c w t) = 0 := by
    rw [← hFx, s_an26_pair_frame, hFv,
      (hflow.2.2.2.2.2.2.2.2.2.2.2.1 _ _ t hb hk ht).2]
    exact hk0
  have hdec := nr.2 c (an28Vel F γ c w t) hnull ha
  have h := congrArg (F (γ (hitBase c w) (canonDir F c w) t)).mulVec hdec
  rw [Matrix.mulVec_smul] at h
  rw [← hFv]
  exact h

private theorem s_an26_hpt (nr : T_4_2_null_readout) (pst : T_4_2_physical_sky_through_actual_flight)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ R K T) {ι : Type} (e : ι ≃ Bool × Bool)
    (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (htrans : IsHitTransition F γ T R e φ₀)
    (i : ι) {w : Fin 5 → ℂ} (hw : w ∈ canonChart R (e i)) {t : ℂ} (ht : ‖t‖ < T)
    (hx5 : ‖γ (hitBase (e i) w) (canonDir F (e i) w) t‖ < R / 5)
    (ha : an28Amp F γ (e i) w t ≠ 0)
    (hq1 : ‖(an49Lab F γ (e i) w t).1‖ < 5 / 4) (hq2 : ‖(an49Lab F γ (e i) w t).2‖ < 5 / 4)
    (hat : ‖-an28Amp F γ (e i) w t * t‖ < T) :
    AtlasInChart (fun i j => hitOverlap F γ T R (e i) (e j))
        (skyFamily F γ T R e (γ (hitBase (e i) w) (canonDir F (e i) w) t) (e i).1 (e i).2
          (an49Lab F γ (e i) w t)) i ∧
      atlasCoord φ₀ (skyFamily F γ T R e (γ (hitBase (e i) w) (canonDir F (e i) w) t)
        (e i).1 (e i).2 (an49Lab F γ (e i) w t)) i = w := by
  have hR : 0 < R := hflow.1
  have hd := s_an26_null_decomp nr hflow (e i) hw ht (by linarith) ha
  exact pst g F γ ρ R K T hflow ι e i φ₀ htrans w hw t (an28Amp F γ (e i) w t)
    (an49Lab F γ (e i) w t) ht ha hx5 hq1 hq2 hat hd

private theorem s_an26_hnear_of_in (sbr : T_4_2_sky_branch) (loc : T_4_2_sky_local)
    (ohol : T_4_2_hit_open_holo) (comp : T_4_2_hit_compose) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hTm : 3 * r ≤ Tm) (hTmT : Tm ≤ T) {ι : Type} (e : ι ≃ Bool × Bool)
    (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (htrans : IsHitTransition F γ Tm r e φ₀)
    (i : ι) (x : Point) (hx : ‖x‖ < r / 5) (a b : Bool) (z : ℂ × ℂ)
    (hin : AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e x a b z) i) :
    ∀ᶠ ζ in 𝓝 z, AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e x a b ζ) i := by
  obtain ⟨hco, hev⟩ := loc g F γ ρ₀ R K T r Tm ι e φ₀ hflow hr hrR hTm hTmT htrans x a b z hx
  have ht : Tendsto (fun ζ : ℂ × ℂ => ((x : MPt), ζ)) (𝓝 z) (𝓝 ((x : MPt), z)) :=
    (continuous_const.prodMk continuous_id).tendsto z
  have hz1 : ContinuousAt (fun ζ : ℂ × ℂ =>
      if (skyChart a b z).1 = a then ζ.1 else ζ.1⁻¹) z := by
    split_ifs with h
    · exact continuousAt_fst
    · have hne : z.1 ≠ 0 := by
        intro h0
        apply h
        simp [skyChart, p1Normal, h0]
      exact continuousAt_fst.inv₀ hne
  have hz2 : ContinuousAt (fun ζ : ℂ × ℂ =>
      if (skyChart a b z).2 = b then ζ.2 else ζ.2⁻¹) z := by
    split_ifs with h
    · exact continuousAt_snd
    · have hne : z.2 ≠ 0 := by
        intro h0
        apply h
        simp [skyChart, p1Normal, h0]
      exact continuousAt_snd.inv₀ hne
  have hzc := hz1.prodMk hz2
  have hSo : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hmem : ((x : Point), ((if (skyChart a b z).1 = a then z.1 else z.1⁻¹),
      (if (skyChart a b z).2 = b then z.2 else z.2⁻¹))) ∈
      {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} := by
    refine ⟨hx, ?_, ?_⟩
    · rw [congrArg Prod.fst hco]
      exact lt_of_le_of_lt (s_an26_p1Normal_le a z.1) (by norm_num)
    · rw [congrArg Prod.snd hco]
      exact lt_of_le_of_lt (s_an26_p1Normal_le b z.2) (by norm_num)
  have hB : ContinuousAt (fun q : Point × (ℂ × ℂ) =>
      skyBranch F γ Tm r q.1 (skyChart a b z) q.2) ((x : Point),
        ((if (skyChart a b z).1 = a then z.1 else z.1⁻¹),
          (if (skyChart a b z).2 = b then z.2 else z.2⁻¹))) :=
    (((sbr g F γ ρ₀ R K T r Tm hflow hr hrR hTm hTmT).2 (skyChart a b z)) _
      hmem).differentiableAt (hSo.mem_nhds hmem) |>.continuousAt
  have hpair : ContinuousAt (fun ζ : ℂ × ℂ => ((x : Point),
      ((if (skyChart a b z).1 = a then ζ.1 else ζ.1⁻¹),
        (if (skyChart a b z).2 = b then ζ.2 else ζ.2⁻¹)))) z :=
    continuousAt_const.prodMk hzc
  have hB' := ContinuousAt.comp (g := fun q : Point × (ℂ × ℂ) =>
      skyBranch F γ Tm r q.1 (skyChart a b z) q.2) (f := fun ζ : ℂ × ℂ => ((x : Point),
      ((if (skyChart a b z).1 = a then ζ.1 else ζ.1⁻¹),
        (if (skyChart a b z).2 = b then ζ.2 else ζ.2⁻¹)))) hB hpair
  have hβ := ContinuousAt.comp (g := fun p : (Fin 5 → ℂ) × ℂ × ℂ => p.1) continuousAt_fst hB'
  have hO : IsOpen (hitOverlap F γ Tm r (skyChart a b z) (e i)) := by
    have h := (ohol g F γ ρ₀ R K T r Tm ι e φ₀ hflow hr hrR hTm hTmT htrans
      (e.symm (skyChart a b z)) i).1
    rwa [Equiv.apply_symm_apply] at h
  have hβz : (skyBranch F γ Tm r x (skyChart a b z)
      ((if (skyChart a b z).1 = a then z.1 else z.1⁻¹),
        (if (skyChart a b z).2 = b then z.2 else z.2⁻¹))).1 ∈
      hitOverlap F γ Tm r (skyChart a b z) (e i) := by
    rw [hco]
    have h : (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1 ∈
        hitOverlap F γ Tm r (e (e.symm (skyChart a b z))) (e i) := hin
    rwa [Equiv.apply_symm_apply] at h
  filter_upwards [ht.eventually hev, hβ.preimage_mem_nhds (hO.mem_nhds hβz)] with ζ h1 h2
  obtain ⟨-, -, -, hsO, hsφ⟩ := h1
  have h2' : (skyBranch F γ Tm r x (skyChart a b z)
      ((if (skyChart a b z).1 = a then ζ.1 else ζ.1⁻¹),
        (if (skyChart a b z).2 = b then ζ.2 else ζ.2⁻¹))).1 ∈
      hitOverlap F γ Tm r (skyChart a b z) (e i) := h2
  obtain ⟨hβc, w2, hw2, s₂, τ₂, hit2⟩ := h2'
  obtain ⟨-, s₁, τ₁, hit1, -⟩ := htrans _ _ _ hsO
  rw [hsφ, Equiv.apply_symm_apply] at hit1
  have hc := comp g F γ ρ₀ R K T r Tm hflow hr hrR hTm hTmT _ (skyChart a b z) (e i) _ _ w2
    s₁ s₂ τ₁ τ₂ hsO.1 hβc hw2 hit1 hit2
  exact ⟨hsO.1, w2, hw2, _, _, hc⟩

theorem S_6_2_an26_physical_tsg_ray_v1
    (htsg : T_6_2_an23_physical_tsg)
    (eval : T_5_3_sky_screen_evaluation)
    (reparam : T_4_2_flow_reparam)
    (est : T_4_2_hit_estimates)
    (sbe : T_4_2_sky_branch_estimates)
    (sbr : T_4_2_sky_branch)
    (hnd : T_4_2_hilbert_nondeg)
    (nr : T_4_2_null_readout)
    (pst : T_4_2_physical_sky_through_actual_flight)
    (loc : T_4_2_sky_local)
    (ohol : T_4_2_hit_open_holo)
    (comp : T_4_2_hit_compose) :
    T_6_2_an26_physical_tsg_ray := by
  intro ι g F γ ρ R K T hflow e φ₀ htrans i w₀ hw H hH T' hT' hT'T Y V Z W hpair
    D hD hDT hlab hY hM hM' hray
  have hR : 0 < R := hflow.1
  have h3R : 3 * R ≤ T := hflow.2.1
  have hxr : ∀ u ∈ D, ‖γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u‖ < R / 5 :=
    fun u hu => (hray u hu).1
  have hpt := fun u (hu : u ∈ D) => s_an26_hpt nr pst hflow e φ₀ htrans i hw
    (lt_of_lt_of_le (hDT u hu) hT'T) (hray u hu).1 (hray u hu).2.1
    (hray u hu).2.2.1 (hray u hu).2.2.2.1 (hray u hu).2.2.2.2
  exact s_an26_physical_tangentSkyGraph htsg eval reparam est sbe sbr hnd hflow hR
    le_rfl h3R le_rfl e φ₀ htrans i w₀ hw H hH T' hT' hT'T Y V Z W hpair D hD hDT (e i).1 (e i).2
    (an49Lab F γ (e i) w₀) hlab hY hM hM' hpt hxr
    (fun u hu => s_an26_hnear_of_in sbr loc ohol comp hflow hR le_rfl h3R le_rfl e φ₀ htrans i _
      (hxr u hu) (e i).1 (e i).2 _ (hpt u hu).1)

end ProjectiveTwistorEinsteinGerms.Cards
