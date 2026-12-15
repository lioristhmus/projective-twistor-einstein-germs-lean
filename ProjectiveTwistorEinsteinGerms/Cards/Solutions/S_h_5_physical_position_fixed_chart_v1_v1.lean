module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_physical_position_fixed_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_tractor_affine_at_hit
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators

private theorem fixed_spin_normal (a : Bool) (ζ : ℂ) (s : SpinIndex) :
    p1Spinor a ζ s = (if ‖ζ‖ ≤ 1 then 1 else ζ) *
      p1Spinor (p1Normal a ζ).1 (p1Normal a ζ).2 s := by
  unfold p1Normal
  by_cases h : ‖ζ‖ ≤ 1
  · simp [h]
  · have hζ : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one
    simp only [h, ↓reduceIte]
    cases a <;> fin_cases s <;> simp [p1Spinor, p1Hat, hζ]

private theorem fixed_nullDir_normal (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [fixed_spin_normal a z.1 p.1, fixed_spin_normal b z.2 p.2]
  ring

private theorem fixed_factor_ne (ζ : ℂ) : (if ‖ζ‖ ≤ 1 then (1 : ℂ) else ζ) ≠ 0 := by
  split_ifs with h
  · exact one_ne_zero
  · intro h0
    rw [h0, norm_zero] at h
    exact h zero_le_one

private theorem fixed_factor_le (ζ : ℂ) (h : ‖ζ‖ < 5 / 4) :
    ‖(if ‖ζ‖ ≤ 1 then (1 : ℂ) else ζ)‖ ≤ 5 / 4 := by
  split_ifs
  · rw [norm_one]
    norm_num
  · exact h.le

private theorem fixed_skyMult_ne (z : ℂ × ℂ) : skyMult z ≠ 0 :=
  mul_ne_zero (fixed_factor_ne z.1) (fixed_factor_ne z.2)

private theorem fixed_skyMult_le (z : ℂ × ℂ) (h1 : ‖z.1‖ < 5 / 4) (h2 : ‖z.2‖ < 5 / 4) :
    ‖skyMult z‖ ≤ 25 / 16 := by
  show ‖(if ‖z.1‖ ≤ 1 then (1 : ℂ) else z.1) * (if ‖z.2‖ ≤ 1 then (1 : ℂ) else z.2)‖ ≤ 25 / 16
  rw [norm_mul]
  calc _ ≤ 5 / 4 * (5 / 4) :=
        mul_le_mul (fixed_factor_le z.1 h1) (fixed_factor_le z.2 h2) (norm_nonneg _) (by norm_num)
    _ = 25 / 16 := by norm_num

private theorem fixed_p1Normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split
  · rename_i h
    exact h
  · rename_i h
    show ‖ζ⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem position_fixed_chart (sbr : T_4_2_sky_branch)
    (est : T_4_2_sky_branch_estimates) (rep : T_4_2_flow_reparam)
    (frame : T_4_2_tractor_frame_core) (uniq : T_4_2_hit_unique)
    (aff : T_4_2_physical_tractor_affine_at_hit)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hD : IsHitFlowData g F γ ρ₀ R K T) (hP : IsTractorTransportOn Λ g R K T γ P)
    (hr0 : 0 < r) (hr : r ≤ R) (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T)
    (hφ : IsHitTransition F γ Tm r e φ)
    (x : MPt) (A B : Bool) (z : ℂ × ℂ) (hx : ‖x‖ < r / 5)
    (hz1 : ‖z.1‖ < 5 / 4) (hz2 : ‖z.2‖ < 5 / 4) :
      let j := e.symm (A,B)
      let O := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let Q := skyFamily F γ Tm r e x A B z
      let hit := skyBranch F γ Tm r x (A,B) z
      AtlasInChart O Q j ∧ atlasCoord φ Q j = hit.1 ∧
      ∑ k, trX k • skyFrame F γ P Tm r e φ x k A B z j =
        trX + (-(hit.2.2 * hit.2.1)) • tractorT e j hit.1 := by
  intro j O Q hit
  have hflow := hD
  have hζ1 : ‖(skyCoord A B z).1‖ < 5 / 4 :=
    lt_of_le_of_lt (fixed_p1Normal_le A z.1) (by norm_num)
  have hζ2 : ‖(skyCoord A B z).2‖ < 5 / 4 :=
    lt_of_le_of_lt (fixed_p1Normal_le B z.2) (by norm_num)
  have hbr := (sbr g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm).1
  have hsk1 := (hbr x (skyChart A B z) (skyCoord A B z) hx hζ1 hζ2).1
  have hsk2 := (hbr x (A, B) z hx hz1 hz2).1
  obtain ⟨-, hkK, -, hE1⟩ :=
    est g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm x (skyChart A B z) (skyCoord A B z) hx hζ1 hζ2
  obtain ⟨-, hkjK, -, hE2⟩ := est g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm x (A, B) z hx hz1 hz2
  have hb1 := hE1 _ _ _ hsk1
  have hb2 := hE2 _ _ _ hsk2
  rcases h1 : skyBranch F γ Tm r x (skyChart A B z) (skyCoord A B z) with ⟨v, s1, τ1⟩
  rcases h2 : skyBranch F γ Tm r x (A, B) z with ⟨b, s2, τ2⟩
  simp only [h1, h2] at hsk1 hb1 hsk2 hb2 ⊢
  have hHit₁ := hsk1.2.2
  obtain ⟨hv, hs1, hτ1, hγ1, hd1⟩ := hsk1
  obtain ⟨hb, -, -, hγ2, hd2⟩ := hsk2
  obtain ⟨hτ1b, hbase1, -, hs1b, -⟩ := hb1
  obtain ⟨hτ2b, -, -, -, -⟩ := hb2
  obtain ⟨-, h3R, -, -, hmet, -, hgeo, hK2, hbd, -, -, -, -⟩ := hflow
  have hmet' : ∀ y : Point, ‖y‖ < ρ₀ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0 :=
    fun y hy => ⟨(hmet y hy).1, (hmet y hy).2.2⟩
  have hreps := rep g γ ρ₀ R K T hmet' hgeo hbd
  have hm0 : skyMult z ≠ 0 := fixed_skyMult_ne z
  have hmb : ‖skyMult z‖ ≤ 25 / 16 := fixed_skyMult_le z hz1 hz2
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x, hx, hr0, hr]
  have hτ1T : ‖τ1‖ < T := by linarith [hτ1, hTm]
  have hvR : ‖hitBase (skyChart A B z) v‖ < R := by linarith [norm_nonneg x, hbase1, hx, hr0, hr]
  have hcdK : ‖canonDir F (skyChart A B z) v‖ < K :=
    hK2 (skyChart A B z) (hitBase (skyChart A B z) v) (hitDir v) hvR hv.2.1 hv.2.2
  have hmτ : ‖skyMult z * τ2‖ ≤ 10 / 3 * ‖x‖ := by
    rw [norm_mul]
    calc ‖skyMult z‖ * ‖τ2‖ ≤ 25 / 16 * (32 / 15 * ‖x‖) :=
          mul_le_mul hmb hτ2b (norm_nonneg _) (by norm_num)
      _ = 10 / 3 * ‖x‖ := by ring
  have hmτT : ‖skyMult z * τ2‖ < T := by linarith [norm_nonneg x, hmτ, hx, hr0, hr, h3R]
  have hdiff : ‖skyMult z * τ2 - τ1‖ ≤ 82 / 15 * ‖x‖ := by
    calc ‖skyMult z * τ2 - τ1‖ ≤ ‖skyMult z * τ2‖ + ‖τ1‖ := norm_sub_le _ _
      _ ≤ 10 / 3 * ‖x‖ + 32 / 15 * ‖x‖ := add_le_add hmτ hτ1b
      _ = 82 / 15 * ‖x‖ := by ring
  have ht : ‖s1 * (skyMult z * τ2 - τ1)‖ < Tm := by
    rw [norm_mul]
    calc ‖s1‖ * ‖skyMult z * τ2 - τ1‖ ≤ 23 / 20 * (82 / 15 * ‖x‖) :=
          mul_le_mul hs1b hdiff (norm_nonneg _) (by norm_num)
      _ < Tm := by linarith [norm_nonneg x, hx, hr0, h3]
  have htT : ‖s1 * (skyMult z * τ2 - τ1)‖ < T := lt_of_lt_of_le ht hTm
  have htau : τ1 + s1⁻¹ * (s1 * (skyMult z * τ2 - τ1)) = skyMult z * τ2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hs1, one_mul]
    ring
  have hdir1 : s1⁻¹ • deriv (γ x ((F x).mulVec (nullDir (skyChart A B z) (skyCoord A B z)))) τ1 =
      canonDir F (skyChart A B z) v := by
    rw [hd1, smul_smul, inv_mul_cancel₀ hs1, one_smul]
  have R1 := hreps x ((F x).mulVec (nullDir (skyChart A B z) (skyCoord A B z))) τ1 s1⁻¹ hxR hkK
    hτ1T (by rw [hγ1]; exact hvR) (by rw [hdir1]; exact hcdK)
    (s1 * (skyMult z * τ2 - τ1)) htT (by rw [htau]; exact hmτT)
  rw [hγ1, hdir1, htau] at R1
  obtain ⟨hγ0, hd0, -⟩ := hgeo.2 x ((F x).mulVec (nullDir (skyChart A B z) (skyCoord A B z)))
    hxR hkK
  have hkj : skyMult z • (F x).mulVec (nullDir (skyChart A B z) (skyCoord A B z)) =
      (F x).mulVec (nullDir (A, B) z) := by
    rw [← Matrix.mulVec_smul, ← fixed_nullDir_normal]
  have h0T : ‖(0 : ℂ)‖ < T := by
    rw [norm_zero]
    linarith [hr0, hr, h3R]
  have R2 := hreps x ((F x).mulVec (nullDir (skyChart A B z) (skyCoord A B z))) 0 (skyMult z)
    hxR hkK h0T (by rw [hγ0]; exact hxR) (by rw [hd0, hkj]; exact hkjK)
    τ2 (lt_of_le_of_lt hτ2b (by linarith [norm_nonneg x, hx, hr0, hr, h3R]))
    (by rw [zero_add]; exact hmτT)
  rw [hγ0, hd0, hkj, zero_add] at R2
  let i := e.symm (skyChart A B z)
  have hi : e i = skyChart A B z := e.apply_symm_apply _
  have hj : e j = (A,B) := e.apply_symm_apply _
  let speed := s1⁻¹ * (skyMult z)⁻¹ * s2
  let dt := s1 * (skyMult z * τ2 - τ1)
  have hstep : canonHitAt F γ Tm (hitBase (e i) v) (canonDir F (e i) v)
      (e j) b speed dt := by
    rw [hi,hj]
    dsimp only [speed,dt]
    refine ⟨ht, ?_, ?_⟩
    · rw [R1.1, ← R2.1, hγ2]
    · have hD' : deriv (γ x ((F x).mulVec (nullDir (skyChart A B z) (skyCoord A B z))))
          (skyMult z * τ2) = (skyMult z)⁻¹ • (s2 • canonDir F (A, B) b) := by
        rw [← hd2, R2.2, smul_smul, inv_mul_cancel₀ hm0, one_smul]
      rw [R1.2, hD', smul_smul, smul_smul]
  have hv' : v ∈ canonChart r (e i) := by rwa [hi]
  have hb' : b ∈ canonChart r (e j) := by rwa [hj]
  have hij : v ∈ O i j := ⟨hv',b,hb',speed,dt,hstep⟩
  obtain ⟨hbφ, _, _, _, hChoose⟩ := hφ i j v hij
  have heq := (hChoose b speed dt hb' hstep).1
  have hCoord : atlasCoord φ Q j = b := by
    change φ (e.symm (skyChart A B z)) j (skyBranch F γ Tm r x
      (skyChart A B z) (skyCoord A B z)).1 = b
    rw [h1]
    exact heq.symm
  have hstep' : canonHitAt F γ Tm (hitBase (e i) v) (canonDir F (e i) v)
      (e j) (φ i j v) speed dt := heq ▸ hstep
  have hsSelected : hitSpeed F γ Tm e φ i j v = speed := by
    obtain ⟨t,ht⟩ := Classical.epsilon_spec
      (p := fun s : ℂ => ∃ τ : ℂ, canonHitAt F γ Tm (hitBase (e i) v)
        (canonDir F (e i) v) (e j) (φ i j v) s τ) ⟨speed,dt,hstep'⟩
    exact (uniq g F γ ρ₀ R K T r Tm hD hr hTm _ _ _ _ _ _ _ _ _
      hv' hbφ hbφ ht hstep').2.1
  have htSelected : hitTime F γ Tm e φ i j v = dt := by
    obtain ⟨s,hs⟩ := Classical.epsilon_spec
      (p := fun τ : ℂ => ∃ s : ℂ, canonHitAt F γ Tm (hitBase (e i) v)
        (canonDir F (e i) v) (e j) (φ i j v) s τ) ⟨dt,speed,hstep'⟩
    exact (uniq g F γ ρ₀ R K T r Tm hD hr hTm _ _ _ _ _ _ _ _ _
      hv' hbφ hbφ hs hstep').2.2
  have hX₁ := (frame Λ g F γ P ρ₀ R K T Tm hD hP hTm x (skyChart A B z) (skyChart A B z)
    (skyCoord A B z) v s1 τ1 hxR (by linarith) (by linarith) hvR hHit₁).2.2.2
  have hT₁ : trTheta (nullDir (skyChart A B z) (hitDir v)) = tractorT e i v := by
    rw [tractorT,hi]
  have hAff := aff Λ g F γ P ρ₀ R K T r Tm e φ hD hP hr0 hr h3 hTm hφ i j v hij
    1 1 (-(τ1 * s1))
  change (tractorTransition F γ P Tm e φ i j v).mulVec
    (trX + (-(τ1 * s1) / ((1 : ℂˣ) : ℂ)) • tractorT e i v) =
    trX + (hitSpeed F γ Tm e φ i j v * ((1 : ℂˣ) : ℂ) / ((1 : ℂˣ) : ℂ) *
      (-(τ1 * s1) - ((1 : ℂˣ) : ℂ) * hitTime F γ Tm e φ i j v)) •
      ((((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) • tractorT e j (φ i j v)) at hAff
  simp only [Units.val_one, inv_one, one_smul, mul_one, div_one, one_mul] at hAff
  rw [hsSelected, htSelected, ← heq] at hAff
  have ha : speed * (-(τ1 * s1) - dt) = -(τ2 * s2) := by
    calc
      _ = (s1⁻¹ * s1) * ((skyMult z)⁻¹ * skyMult z) * (-(τ2 * s2)) := by
        dsimp only [speed,dt]
        ring
      _ = _ := by rw [inv_mul_cancel₀ hs1, inv_mul_cancel₀ hm0, one_mul, one_mul]
  rw [ha] at hAff
  refine ⟨?_, ?_, ?_⟩
  · change (skyBranch F γ Tm r x (skyChart A B z) (skyCoord A B z)).1 ∈
      O (e.symm (skyChart A B z)) j
    rw [h1]
    exact hij
  · simpa only [hit,h2] using hCoord
  · simp only [skyFrame,hit,h1,h2, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
    rw [hX₁,hT₁]
    exact hAff

theorem S_h_5_physical_position_fixed_chart_v1_v1
    (sbr : T_4_2_sky_branch) (est : T_4_2_sky_branch_estimates) (rep : T_4_2_flow_reparam)
    (frame : T_4_2_tractor_frame_core) (uniq : T_4_2_hit_unique)
    (aff : T_4_2_physical_tractor_affine_at_hit) :
    T_h_5_physical_position_fixed_chart_v1 := by
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr0 hr h3 hTm hφ x j z hx hz1 hz2
  simpa only [Equiv.symm_apply_apply, Prod.mk.eta] using
    position_fixed_chart sbr est rep frame uniq aff Λ g F γ P ρ₀ R K T r Tm
      ι e φ hD hP hr0 hr h3 hTm hφ x (e j).1 (e j).2 z hx hz1 hz2

end ProjectiveTwistorEinsteinGerms.Cards
end
