module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an35_sky_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import Mathlib.Tactic.FinCases

/-!
# Proof card: physical sky points lie in the hit overlap with the label chart (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

private theorem an35s_spin_normal (a : Bool) (ζ : ℂ) (s : SpinIndex) :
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

private theorem an35s_nullDir_normal (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [an35s_spin_normal a z.1 p.1, an35s_spin_normal b z.2 p.2]
  ring

private theorem an35s_factor_ne (ζ : ℂ) : (if ‖ζ‖ ≤ 1 then (1 : ℂ) else ζ) ≠ 0 := by
  split_ifs with h
  · exact one_ne_zero
  · intro h0
    rw [h0, norm_zero] at h
    exact h zero_le_one

private theorem an35s_factor_le (ζ : ℂ) (h : ‖ζ‖ < 5 / 4) :
    ‖(if ‖ζ‖ ≤ 1 then (1 : ℂ) else ζ)‖ ≤ 5 / 4 := by
  split_ifs
  · rw [norm_one]
    norm_num
  · exact h.le

private theorem an35s_skyMult_ne (z : ℂ × ℂ) : skyMult z ≠ 0 :=
  mul_ne_zero (an35s_factor_ne z.1) (an35s_factor_ne z.2)

private theorem an35s_skyMult_le (z : ℂ × ℂ) (h1 : ‖z.1‖ < 5 / 4) (h2 : ‖z.2‖ < 5 / 4) :
    ‖skyMult z‖ ≤ 25 / 16 := by
  show ‖(if ‖z.1‖ ≤ 1 then (1 : ℂ) else z.1) * (if ‖z.2‖ ≤ 1 then (1 : ℂ) else z.2)‖ ≤ 25 / 16
  rw [norm_mul]
  calc _ ≤ 5 / 4 * (5 / 4) :=
        mul_le_mul (an35s_factor_le z.1 h1) (an35s_factor_le z.2 h2) (norm_nonneg _) (by norm_num)
    _ = 25 / 16 := by norm_num

private theorem an35s_p1Normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split
  · rename_i h
    exact h
  · rename_i h
    show ‖ζ⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem an35s_sky_hitOverlap (sbr : T_4_2_sky_branch) (est : T_4_2_sky_branch_estimates)
    (rep : T_4_2_flow_reparam) {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {r Tm : ℝ} (hr0 : 0 < r) (hr : r ≤ R) (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T)
    {x : Point} (hx : ‖x‖ < r / 5) (A B : Bool) {z : ℂ × ℂ} (hz1 : ‖z.1‖ < 5 / 4)
    (hz2 : ‖z.2‖ < 5 / 4) :
    (skyBranch F γ Tm r x (skyChart A B z) (skyCoord A B z)).1 ∈
      hitOverlap F γ Tm r (skyChart A B z) (A, B) := by
  have hζ1 : ‖(skyCoord A B z).1‖ < 5 / 4 :=
    lt_of_le_of_lt (an35s_p1Normal_le A z.1) (by norm_num)
  have hζ2 : ‖(skyCoord A B z).2‖ < 5 / 4 :=
    lt_of_le_of_lt (an35s_p1Normal_le B z.2) (by norm_num)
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
  obtain ⟨hv, hs1, hτ1, hγ1, hd1⟩ := hsk1
  obtain ⟨hb, -, -, hγ2, hd2⟩ := hsk2
  obtain ⟨hτ1b, hbase1, -, hs1b, -⟩ := hb1
  obtain ⟨hτ2b, -, -, -, -⟩ := hb2
  obtain ⟨-, h3R, -, -, hmet, -, hgeo, hK2, hbd, -, -, -, -⟩ := hflow
  have hmet' : ∀ y : Point, ‖y‖ < ρ₀ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0 :=
    fun y hy => ⟨(hmet y hy).1, (hmet y hy).2.2⟩
  have hreps := rep g γ ρ₀ R K T hmet' hgeo hbd
  have hm0 : skyMult z ≠ 0 := an35s_skyMult_ne z
  have hmb : ‖skyMult z‖ ≤ 25 / 16 := an35s_skyMult_le z hz1 hz2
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
    rw [← Matrix.mulVec_smul, ← an35s_nullDir_normal]
  have h0T : ‖(0 : ℂ)‖ < T := by
    rw [norm_zero]
    linarith [hr0, hr, h3R]
  have R2 := hreps x ((F x).mulVec (nullDir (skyChart A B z) (skyCoord A B z))) 0 (skyMult z)
    hxR hkK h0T (by rw [hγ0]; exact hxR) (by rw [hd0, hkj]; exact hkjK)
    τ2 (lt_of_le_of_lt hτ2b (by linarith [norm_nonneg x, hx, hr0, hr, h3R]))
    (by rw [zero_add]; exact hmτT)
  rw [hγ0, hd0, hkj, zero_add] at R2
  show v ∈ canonChart r (skyChart A B z) ∧ ∃ w' ∈ canonChart r (A, B), ∃ s τ : ℂ,
    canonHitAt F γ Tm (hitBase (skyChart A B z) v) (canonDir F (skyChart A B z) v) (A, B) w' s τ
  refine ⟨hv, b, hb, s1⁻¹ * (skyMult z)⁻¹ * s2, s1 * (skyMult z * τ2 - τ1), ht, ?_, ?_⟩
  · rw [R1.1, ← R2.1, hγ2]
  · have hD : deriv (γ x ((F x).mulVec (nullDir (skyChart A B z) (skyCoord A B z))))
        (skyMult z * τ2) = (skyMult z)⁻¹ • (s2 • canonDir F (A, B) b) := by
      rw [← hd2, R2.2, smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [R1.2, hD, smul_smul, smul_smul]

private theorem an35s_sky_mem (sbr : T_4_2_sky_branch) (est : T_4_2_sky_branch_estimates)
    (rep : T_4_2_flow_reparam) {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {r Tm : ℝ} (hr0 : 0 < r) (hr : r ≤ R) (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T)
    {ι : Type} (e : ι ≃ Bool × Bool) {O₀ : ι → ι → Set (Fin 5 → ℂ)}
    (hO : ∀ k l, O₀ k l = hitOverlap F γ Tm r (e k) (e l)) (j : ι) (A B : Bool)
    (he : e j = (A, B)) {y : MPt} (hy : ‖y‖ < r / 5) {z : ℂ × ℂ} (hz1 : ‖z.1‖ < 5 / 4)
    (hz2 : ‖z.2‖ < 5 / 4) :
    (skyFamily F γ Tm r e y A B z).2 ∈ O₀ (skyFamily F γ Tm r e y A B z).1 j := by
  rw [hO]
  show (skyBranch F γ Tm r y (skyChart A B z) (skyCoord A B z)).1 ∈
    hitOverlap F γ Tm r (e (e.symm (skyChart A B z))) (e j)
  rw [Equiv.apply_symm_apply, he]
  exact an35s_sky_hitOverlap sbr est rep hflow hr0 hr h3 hTm hy A B hz1 hz2

theorem S_6_2_an35_sky_hit_v1 :
    T_4_2_sky_branch → T_4_2_sky_branch_estimates → T_4_2_flow_reparam →
      T_6_2_an35_sky_hit := by
  intro sbr est rep
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ hflow _ _ hr0 hr h3 hTm _ hx A B _ hz1 hz2
    exact an35s_sky_hitOverlap sbr est rep hflow hr0 hr h3 hTm hx A B hz1 hz2
  · intro _ _ _ _ _ _ _ hflow _ _ hr0 hr h3 hTm _ e _ hO j A B he _ hy _ hz1 hz2
    exact an35s_sky_mem sbr est rep hflow hr0 hr h3 hTm e hO j A B he hy hz1 hz2
  · intro _ _ _ _ _ _ _ hflow _ _ hr0 hr h3 hTm _ e _ hO j A B he _ hy w hw1 hw2
    have e1 : ∀ᶠ w' in 𝓝 w, ‖w'.1‖ < 5 / 4 :=
      continuous_fst.norm.continuousAt.eventually_lt continuousAt_const hw1
    have e2 : ∀ᶠ w' in 𝓝 w, ‖w'.2‖ < 5 / 4 :=
      continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hw2
    filter_upwards [e1, e2] with w' h1 h2
    exact an35s_sky_mem sbr est rep hflow hr0 hr h3 hTm e hO j A B he hy
      (by simpa using h1) (by simpa using h2)
  · intro _ _ _ _ _ _ _ hflow r _ hr0 hr h3 hTm _ e _ hO j A B he I x hI hx _ hz1 hz2
    have e1 : ∀ᶠ x' in 𝓝 x, ‖I x'‖ < r / 5 :=
      hI.norm.eventually_lt continuousAt_const hx
    filter_upwards [e1] with x' h1
    exact an35s_sky_mem sbr est rep hflow hr0 hr h3 hTm e hO j A B he h1 hz1 hz2

end ProjectiveTwistorEinsteinGerms.Cards
