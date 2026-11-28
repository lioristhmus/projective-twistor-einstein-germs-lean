module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_sky_hit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_sky_through_actual_flight
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an35_sky_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

private theorem c4_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign; split_ifs <;> norm_num


private theorem c4_sign_sq (i : K5Chart) : generationHilbertFrameSign i ^ 2 = 1 := by
  unfold generationHilbertFrameSign; split_ifs <;> norm_num


private theorem c4_param_deriv_an (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E × ℂ → ℂ} {p₀ : E × ℂ}
    (hF : AnalyticAt ℂ F p₀) :
    AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2) p₀ :=
  jetCalc.2.1.2.1 hF


private theorem c4_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : AnalyticAt ℂ g y) (hf : AnalyticAt ℂ f x) (hxy : f x = y) :
    AnalyticAt ℂ (fun u => g (f u)) x := by
  subst hxy; exact hg.comp hf


private theorem c4_ev_an_tendsto {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : AnalyticAt ℂ g y) (hf : Tendsto f (𝓝 x) (𝓝 y)) :
    ∀ᶠ u in 𝓝 x, AnalyticAt ℂ g (f u) :=
  hf.eventually hg.eventually_analyticAt


private theorem c4_snd_fst {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (p : E × F × G) : AnalyticAt ℂ (fun u : E × F × G => u.2.1) p :=
  analyticAt_fst.comp analyticAt_snd


private theorem c4_snd_snd {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (p : E × F × G) : AnalyticAt ℂ (fun u : E × F × G => u.2.2) p :=
  analyticAt_snd.comp analyticAt_snd


private theorem c4_proj_comp {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {f : E → ι → ℂ} {x : E} (a : ι) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun u => f u a) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).analyticAt _).comp hf


private theorem c4_k5Tube_isOpen (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))


private theorem c4_p1Normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal; split
  · assumption
  · rename_i h; show ‖ζ⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))


private theorem c4_skyMult_ne (z : ℂ × ℂ) : skyMult z ≠ 0 := by
  unfold skyMult; apply mul_ne_zero
  · split_ifs with h
    · exact one_ne_zero
    · intro h0; rw [h0, norm_zero] at h; exact h zero_le_one
  · split_ifs with h
    · exact one_ne_zero
    · intro h0; rw [h0, norm_zero] at h; exact h zero_le_one


private theorem c4_nullDir_normal (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  have hsp : ∀ (c : Bool) (ζ : ℂ) (s : SpinIndex),
      p1Spinor c ζ s = (if ‖ζ‖ ≤ 1 then 1 else ζ) * p1Spinor (p1Normal c ζ).1 (p1Normal c ζ).2 s := by
    intro c ζ s; unfold p1Normal
    by_cases h : ‖ζ‖ ≤ 1
    · simp [h]
    · have hζ : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact h zero_le_one
      simp only [h, ↓reduceIte]; cases c <;> fin_cases s <;> simp [p1Spinor, p1Hat, hζ]
  funext p; simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [hsp a z.1 p.1, hsp b z.2 p.2]; ring


private theorem c4_frame_det {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {y : Point} (hy : ‖y‖ < R) : (F y).det ≠ 0 := by
  have gram := (hflow.2.2.2.2.2.1.2 y (mem_ball_zero_iff.mpr hy)).2.1
  have dets := congrArg Matrix.det gram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at dets
  intro h; rw [h, zero_mul, zero_mul] at dets
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero dets.symm


private theorem c4_pair_frame (A M : Matrix Index Index ℂ) (v : Point) :
    metricPair (A.transpose * M * A) v v = metricPair M (A.mulVec v) (A.mulVec v) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]


private theorem c4_null_decomp (nr : T_4_2_null_readout) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : P9Pt}
    (hw : w ∈ canonChart R c) {t : ℂ} (ht : ‖t‖ < T)
    (hx : ‖γ (hitBase c w) (canonDir F c w) t‖ < R) (ha : an28Amp F γ c w t ≠ 0) :
    deriv (γ (hitBase c w) (canonDir F c w)) t =
      an28Amp F γ c w t • (F (γ (hitBase c w) (canonDir F c w) t)).mulVec
        (nullDir c (an49Lab F γ c w t)) := by
  have hrad := hflow.2.2.2.2.2.1
  have hb : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K := hflow.2.2.2.2.2.2.2.1 c _ (hitDir w) hb hw.2.1 hw.2.2
  have hFx := (hrad.2 _ (mem_ball_zero_iff.mpr hx)).2.1
  have hU : IsUnit (F (γ (hitBase c w) (canonDir F c w) t)).det :=
    isUnit_iff_ne_zero.mpr (c4_frame_det hflow hx)
  have hFv : (F (γ (hitBase c w) (canonDir F c w) t)).mulVec (an28Vel F γ c w t) =
      deriv (γ (hitBase c w) (canonDir F c w)) t := by
    rw [an28Vel, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hk0 : metricPair (g (hitBase c w)) (canonDir F c w) (canonDir F c w) = 0 := by
    have h := c4_pair_frame (F (hitBase c w)) (g (hitBase c w)) (nullDir c (hitDir w))
    rw [(hrad.2 _ (mem_ball_zero_iff.mpr hb)).2.1, nr.1 c (hitDir w)] at h; exact h.symm
  have hnull : metricPair FixedTangent.metric (an28Vel F γ c w t) (an28Vel F γ c w t) = 0 := by
    rw [← hFx, c4_pair_frame, hFv, (hflow.2.2.2.2.2.2.2.2.2.2.2.1 _ _ t hb hk ht).2]; exact hk0
  have hdec := nr.2 c (an28Vel F γ c w t) hnull ha
  have h := congrArg (F (γ (hitBase c w) (canonDir F c w) t)).mulVec hdec
  rw [Matrix.mulVec_smul, hFv] at h; exact h


private theorem c4_ray_conditions (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : P9Pt}
    (hw : w ∈ canonChart R c) {δ₁ : ℝ} (hb : ‖hitBase c w‖ < δ₁) (h18 : 18 * δ₁ < R / 5)
    (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) :
    ∀ u ∈ ball (0 : ℂ) (4 * δ₁),
      ‖γ (hitBase c w) (canonDir F c w) u‖ < 18 * δ₁ ∧
      an28Amp F γ c w u ≠ 0 ∧
      ‖(an49Lab F γ c w u).1‖ < 5 / 4 ∧ ‖(an49Lab F γ c w u).2‖ < 5 / 4 ∧
      ‖-an28Amp F γ c w u * u‖ < T := by
  intro t htb
  have ht4 : ‖t‖ < 4 * δ₁ := mem_ball_zero_iff.mp htb
  have hest := est g F γ ρ₀ R K T hflow
  have hbR : ‖hitBase c w‖ < R := hw.1
  have hk3 := hest.1 c w hbR hw.2.1 hw.2.2
  have hδ0 : 0 ≤ δ₁ := le_trans (norm_nonneg _) hb.le
  have htT : ‖t‖ < T := by linarith [hflow.1, hflow.2.1]
  set b := hitBase c w; set k := canonDir F c w; set η := γ b k
  have hpos := hest.2.1 b k t hbR hk3.2.2 htT
  have hη18 : ‖η t‖ < 18 * δ₁ := by
    have e : η t = b + t • k + (η t - b - t • k) := by abel
    have h1 : ‖η t‖ ≤ ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by
      calc ‖η t‖ = ‖b + t • k + (η t - b - t • k)‖ := congrArg norm e
        _ ≤ ‖b + t • k‖ + ‖η t - b - t • k‖ := norm_add_le _ _
        _ ≤ ‖b‖ + ‖t • k‖ + ‖t‖ / 100 := add_le_add (norm_add_le _ _) hpos
        _ = ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by rw [norm_smul]
    have h2 : ‖t‖ * ‖k‖ ≤ 4 * δ₁ * (104 / 25) := mul_le_mul ht4.le hk3.1 (norm_nonneg _) (by linarith)
    linarith
  have hηR : ‖η t‖ < R := by linarith [hflow.1]
  set n := nullDir c (hitDir w)
  have hN : ‖n‖ ≤ 65 / 64 * (65 / 64) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
    show ‖p1Spinor c.1 (w 3) p.1 * p1Spinor c.2 (w 4) p.2‖ ≤ 65 / 64 * (65 / 64)
    rw [norm_mul]
    have hs1 : ‖p1Spinor c.1 (w 3) p.1‖ ≤ 65 / 64 := by unfold p1Spinor; split_ifs <;> [norm_num; exact hd1]
    have hs2 : ‖p1Spinor c.2 (w 4) p.2‖ ≤ 65 / 64 := by unfold p1Spinor; split_ifs <;> [norm_num; exact hd2]
    exact mul_le_mul hs1 hs2 (norm_nonneg _) (by norm_num)
  have hmv : ∀ (M : Matrix Index Index ℂ) (x : Point),
      (∀ a b, ‖M a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100) →
      ‖M.mulVec x - x‖ ≤ 4 * (1 / 100) * ‖x‖ := fun M x hM => by
    rw [show M.mulVec x - x = (M - 1).mulVec x by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    calc ‖∑ b', (M a b' - (1 : Matrix Index Index ℂ) a b') * x b'‖
        ≤ ∑ b', ‖(M a b' - (1 : Matrix Index Index ℂ) a b') * x b'‖ := norm_sum_le _ _
      _ ≤ ∑ _b' : Index, (1 / 100 : ℝ) * ‖x‖ := Finset.sum_le_sum fun b' _ => by
          rw [norm_mul]; exact mul_le_mul (hM a b') (norm_le_pi_norm x b') (norm_nonneg _) (by norm_num)
      _ = 4 * (1 / 100) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h4 : Fintype.card Index = 4 := by decide
          rw [h4]; push_cast; ring
  have hkn := hmv (F b) n fun a b' => (hflow.2.2.2.2.2.2.2.2.2.2.1 _ hbR a b').1
  have hdk := (hflow.2.2.2.2.2.2.2.2.2.2.2.1 _ _ t hbR hk3.2.2 htT).1
  have hun : ‖deriv η t - n‖ ≤ 1 / 100 + 4 * (1 / 100) * ‖n‖ := by
    have e : deriv η t - n = (deriv η t - k) + (k - n) := by abel
    rw [e]; exact (norm_add_le _ _).trans (add_le_add hdk hkn)
  have hu' : ‖deriv η t‖ ≤ ‖n‖ + ‖deriv η t - n‖ := by
    have e : deriv η t = n + (deriv η t - n) := by abel
    calc ‖deriv η t‖ = ‖n + (deriv η t - n)‖ := congrArg norm e
      _ ≤ ‖n‖ + ‖deriv η t - n‖ := norm_add_le _ _
  have hAu := hmv _ (deriv η t) fun a b' => (hflow.2.2.2.2.2.2.2.2.2.2.1 _ hηR a b').2
  have hvn : ‖an28Vel F γ c w t - n‖ ≤ 1 / 10 := by
    have e : an28Vel F γ c w t - n = ((F (η t))⁻¹.mulVec (deriv η t) - deriv η t) + (deriv η t - n) := by unfold an28Vel; abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith [norm_nonneg n])
  have hcomp (p : Index) : ‖an28Vel F γ c w t p - n p‖ ≤ 1 / 10 := (norm_le_pi_norm _ p).trans hvn
  have hnhh : n (p1Hat c.1, p1Hat c.2) = 1 := by rcases c with ⟨a, b'⟩; cases a <;> cases b' <;> simp [n, nullDir, p1Spinor, p1Hat]
  have hnoh : n (p1Other c.1, p1Hat c.2) = w 3 := by rcases c with ⟨a, b'⟩; cases a <;> cases b' <;> simp [n, nullDir, p1Spinor, p1Hat, p1Other, hitDir]
  have hnho : n (p1Hat c.1, p1Other c.2) = w 4 := by rcases c with ⟨a, b'⟩; cases a <;> cases b' <;> simp [n, nullDir, p1Spinor, p1Hat, p1Other, hitDir]
  have ha1 : ‖an28Amp F γ c w t - 1‖ ≤ 1 / 10 := by simpa [an28Amp, hnhh] using hcomp (p1Hat c.1, p1Hat c.2)
  have halow : 9 / 10 ≤ ‖an28Amp F γ c w t‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (an28Amp F γ c w t); rw [norm_sub_rev, norm_one] at h; linarith
  have hahigh : ‖an28Amp F γ c w t‖ ≤ 11 / 10 := by
    have h := norm_sub_norm_le (an28Amp F γ c w t) 1; rw [norm_one] at h; linarith
  have ha0 : an28Amp F γ c w t ≠ 0 := fun h => by rw [h, norm_zero] at halow; linarith
  have hapos : 0 < ‖an28Amp F γ c w t‖ := by linarith
  have hq1 : ‖(an49Lab F γ c w t).1‖ < 5 / 4 := by
    have h := hcomp (p1Other c.1, p1Hat c.2); rw [hnoh] at h
    have h' : ‖an28Vel F γ c w t (p1Other c.1, p1Hat c.2)‖ ≤ ‖w 3‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (an28Vel F γ c w t (p1Other c.1, p1Hat c.2)) (w 3); linarith
    change ‖an28Vel F γ c w t (p1Other c.1, p1Hat c.2) / an28Amp F γ c w t‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]; linarith
  have hq2 : ‖(an49Lab F γ c w t).2‖ < 5 / 4 := by
    have h := hcomp (p1Hat c.1, p1Other c.2); rw [hnho] at h
    have h' : ‖an28Vel F γ c w t (p1Hat c.1, p1Other c.2)‖ ≤ ‖w 4‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (an28Vel F γ c w t (p1Hat c.1, p1Other c.2)) (w 4); linarith
    change ‖an28Vel F γ c w t (p1Hat c.1, p1Other c.2) / an28Amp F γ c w t‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]; linarith
  have hback : ‖-an28Amp F γ c w t * t‖ < T := by
    rw [norm_mul, norm_neg]
    have h1 := mul_le_mul hahigh ht4.le (norm_nonneg _) (by norm_num)
    linarith [hflow.1, hflow.2.1]
  exact ⟨hη18, ha0, hq1, hq2, hback⟩


private theorem c4_skyVel_direct (reparam : T_4_2_flow_reparam) (est : T_4_2_hit_estimates)
    (sbr : T_4_2_sky_branch) (sbe : T_4_2_sky_branch_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {ι : Type} (e : ι ≃ Bool × Bool) (y : MPt) (a b : Bool) (ζ : ℂ × ℂ) (i : ι)
    {w₀ : P9Pt} {t : ℂ} (hy : ‖y‖ < R / 5) (hyT : 282 * ‖y‖ < T)
    (hov : (skyFamily F γ T R e y a b ζ).2 ∈
      hitOverlap F γ T R (e (skyFamily F γ T R e y a b ζ).1) (e i))
    (hw₀ : atlasCoord (hitTransition F γ T R e) (skyFamily F γ T R e y a b ζ) i = w₀)
    (hw₀c : w₀ ∈ canonChart R (e i)) (ht : ‖t‖ < T)
    (hΓt : γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t = y) :
    skyTwist F γ T R e (hitTransition F γ T R e) y a b ζ i •
        (F y).mulVec (nullDir (a, b) ζ) =
      deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t := by
  have hR0 := hflow.1; have h3 := hflow.2.1
  have hz1 : ‖(skyCoord a b ζ).1‖ < 5 / 4 := lt_of_le_of_lt (c4_p1Normal_le a ζ.1) (by norm_num)
  have hz2 : ‖(skyCoord a b ζ).2‖ < 5 / 4 := lt_of_le_of_lt (c4_p1Normal_le b ζ.2) (by norm_num)
  have hsbe := sbe g F γ ρ₀ R K T R T hflow hR0 le_rfl h3 le_rfl y (skyChart a b ζ) (skyCoord a b ζ) hy hz1 hz2
  have hB := ((sbr g F γ ρ₀ R K T R T hflow hR0 le_rfl h3 le_rfl).1 y (skyChart a b ζ) (skyCoord a b ζ) hy hz1 hz2).1
  obtain ⟨hτ₁b, hx₁b, hs₁l, hs₁u, -⟩ := hsbe.2.2.2 _ _ _ hB
  obtain ⟨hw₁, hs₁, hτ₁, h1, h1'⟩ := hB
  have hex : ∃ w' : P9Pt, w' ∈ canonChart R (e i) ∧ ∃ s τ : ℂ,
      canonHitAt F γ T (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2)
        (canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2) (e i) w' s τ := by
    obtain ⟨-, w', hw', s, τ, h⟩ := hov; exact ⟨w', hw', s, τ, h⟩
  have hT := Classical.epsilon_spec hex
  have htgt : hitTransition F γ T R e (e.symm (skyChart a b ζ)) i (skyFamily F γ T R e y a b ζ).2 ∈ canonChart R (e i) := hT.1
  obtain ⟨τ₂, hh⟩ := Classical.epsilon_spec hT.2
  have hest := est g F γ ρ₀ R K T hflow
  have hsrc : (skyFamily F γ T R e y a b ζ).2 ∈ canonChart R (e (e.symm (skyChart a b ζ))) := hov.1
  have h3e := hest.2.2 R T le_rfl le_rfl _ _ _ _ _ τ₂ hsrc htgt hh
  have hs₂ : hitSpeed F γ T e (hitTransition F γ T R e) (e.symm (skyChart a b ζ)) i (skyFamily F γ T R e y a b ζ).2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h3e.2.1)
  have hec : e (e.symm (skyChart a b ζ)) = skyChart a b ζ := e.apply_symm_apply _
  have hτ₂ : ‖τ₂‖ ≤ 200 / 23 * ‖hitBase (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1‖ := by
    have hk3 := hest.1 _ _ hsrc.1 hsrc.2.1 hsrc.2.2
    have hpos := hest.2.1 _ _ τ₂ hsrc.1 hk3.2.2 hh.1
    have hcomp := (norm_le_pi_norm _ (p1Hat (e i).1, p1Hat (e i).2)).trans hpos
    have hval : (γ (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2)
        (canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2) τ₂ -
        hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 -
        τ₂ • canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2) (p1Hat (e i).1, p1Hat (e i).2) =
        -(hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 (p1Hat (e i).1, p1Hat (e i).2) +
          τ₂ * canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 (p1Hat (e i).1, p1Hat (e i).2)) := by
      rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hh.2.1]; simp only [hitBase, ↓reduceIte]; ring
    rw [hval, norm_neg] at hcomp
    have hsub := norm_sub_le (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 (p1Hat (e i).1, p1Hat (e i).2) +
      τ₂ * canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 (p1Hat (e i).1, p1Hat (e i).2))
      (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 (p1Hat (e i).1, p1Hat (e i).2))
    rw [add_sub_cancel_left, norm_mul] at hsub
    have hxq := norm_le_pi_norm (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2) (p1Hat (e i).1, p1Hat (e i).2)
    have hkq : ‖τ₂‖ * (1 / 8) ≤ ‖τ₂‖ * ‖canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 (p1Hat (e i).1, p1Hat (e i).2)‖ :=
      mul_le_mul_of_nonneg_left h3e.2.2.2.le (norm_nonneg _)
    have hxb_eq : ‖hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2‖ =
        ‖hitBase (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1‖ := by
      rw [hec]; rfl
    linarith
  set s₁ := (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).2.1
  set s₂ := hitSpeed F γ T e (hitTransition F γ T R e) (e.symm (skyChart a b ζ)) i (skyFamily F γ T R e y a b ζ).2
  set τ₁ := (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).2.2
  have hτ₁b' : ‖τ₁‖ ≤ 32 / 15 * ‖y‖ := hτ₁b
  have hs₁l' : 17 / 20 ≤ ‖s₁‖ := hs₁l
  have hs₁u' : ‖s₁‖ ≤ 23 / 20 := hs₁u
  have hs₂u' : ‖s₂‖ ≤ 5 := h3e.2.2.1
  have hτ₂' : ‖τ₂‖ ≤ 900 / 23 * ‖y‖ := by linarith [hτ₂, hx₁b]
  have hs₁0 : 0 < ‖s₁‖ := by linarith
  have hinv : ‖s₁⁻¹ * τ₂‖ ≤ 20 / 17 * (900 / 23 * ‖y‖) := by
    rw [norm_mul, norm_inv, inv_mul_eq_div, div_le_iff₀ hs₁0]
    nlinarith [mul_le_mul_of_nonneg_left hs₁l' (norm_nonneg y)]
  have hT1 : ‖τ₁ + s₁⁻¹ * τ₂‖ < T := by
    have hA : ‖τ₁ + s₁⁻¹ * τ₂‖ ≤ 49 * ‖y‖ := (norm_add_le _ _).trans (by linarith [norm_nonneg y])
    linarith
  have hT2 : ‖-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)‖ < T := by
    have hA : ‖τ₁ + s₁⁻¹ * τ₂‖ ≤ 49 * ‖y‖ := (norm_add_le _ _).trans (by linarith [norm_nonneg y])
    have hss : ‖s₁‖ * ‖s₂‖ ≤ 23 / 20 * 5 := mul_le_mul hs₁u' hs₂u' (norm_nonneg _) (by norm_num)
    rw [norm_mul, norm_neg, norm_mul]
    have hB := mul_le_mul hss hA (norm_nonneg _) (by norm_num)
    linarith
  have hmet : ∀ x : Point, ‖x‖ < ρ₀ → (∀ p q, AnalyticAt ℂ (fun x' => g x' p q) x) ∧ (g x).det ≠ 0 :=
    fun x hx => ⟨(hflow.2.2.2.2.1 x hx).1, (hflow.2.2.2.2.1 x hx).2.2⟩
  have hframe := hflow.2.2.2.2.2.2.2.1
  have hk₁' := hframe (skyChart a b ζ) _ (hitDir _) hw₁.1 hw₁.2.1 hw₁.2.2
  have hk₀ := hframe (e i) _ (hitDir w₀) hw₀c.1 hw₀c.2.1 hw₀c.2.2
  have hφ : hitTransition F γ T R e (e.symm (skyChart a b ζ)) i (skyFamily F γ T R e y a b ζ).2 = w₀ := hw₀
  obtain ⟨hτ₂lt, h2_raw, h2'_raw⟩ := hh
  have hbase_sc : hitBase (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1 =
      hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 := by rw [hec]; rfl
  have hdir_sc : canonDir F (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1 =
      canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2 := by rw [hec]; rfl
  have h2 : γ (hitBase (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1)
      (canonDir F (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1) τ₂ = hitBase (e i) w₀ := by
    rw [hbase_sc, hdir_sc, ← hφ]; exact h2_raw
  have h2' : deriv (γ (hitBase (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1)
      (canonDir F (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1)) τ₂ =
      s₂ • canonDir F (e i) w₀ := by
    rw [hbase_sc, hdir_sc, ← hφ]; exact h2'_raw
  have hk : s₁⁻¹ • deriv (γ y ((F y).mulVec (nullDir (skyChart a b ζ) (skyCoord a b ζ)))) τ₁ =
      canonDir F (skyChart a b ζ) (skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ)).1 := by
    rw [h1', smul_smul, inv_mul_cancel₀ hs₁, one_smul]
  have hA := reparam g γ ρ₀ R K T hmet hflow.2.2.2.2.2.2.1 hflow.2.2.2.2.2.2.2.2.1
    y _ τ₁ s₁⁻¹ (by linarith) hsbe.2.1 hτ₁ (by rw [h1]; exact hw₁.1) (by rw [hk]; exact hk₁') τ₂ hτ₂lt hT1
  rw [hk, h1, h2, h2'] at hA
  have hD : deriv (γ y ((F y).mulVec (nullDir (skyChart a b ζ) (skyCoord a b ζ)))) (τ₁ + s₁⁻¹ * τ₂) =
      (s₁ * s₂) • canonDir F (e i) w₀ := by
    have h := congrArg (fun v : Point => s₁ • v) hA.2
    simp only [smul_smul, mul_inv_cancel₀ hs₁, one_smul] at h; exact h.symm
  have hs12 : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  have hk0' : (s₁ * s₂)⁻¹ • deriv (γ y ((F y).mulVec (nullDir (skyChart a b ζ) (skyCoord a b ζ)))) (τ₁ + s₁⁻¹ * τ₂) =
      canonDir F (e i) w₀ := by rw [hD, smul_smul, inv_mul_cancel₀ hs12, one_smul]
  have h0 : τ₁ + s₁⁻¹ * τ₂ + (s₁ * s₂)⁻¹ * (-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)) = 0 := by
    rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hs12, neg_one_mul, add_neg_cancel]
  have hB2 := reparam g γ ρ₀ R K T hmet hflow.2.2.2.2.2.2.1 hflow.2.2.2.2.2.2.2.2.1
    y _ (τ₁ + s₁⁻¹ * τ₂) (s₁ * s₂)⁻¹ (by linarith) hsbe.2.1 hT1
    (by rw [← hA.1]; exact hw₀c.1) (by rw [hk0']; exact hk₀) _ hT2 (by rw [h0, norm_zero]; linarith)
  rw [hk0', ← hA.1, h0] at hB2
  obtain ⟨hy0, hyd, -⟩ := hflow.2.2.2.2.2.2.1.2 y _ (by linarith) hsbe.2.1
  rw [hy0, hyd] at hB2
  have hq := (hest.1 (e i) w₀ hw₀c.1 hw₀c.2.1 hw₀c.2.2).2.1
  have h1p := norm_sub_le (canonDir F (e i) w₀ (p1Hat (e i).1, p1Hat (e i).2))
    (canonDir F (e i) w₀ (p1Hat (e i).1, p1Hat (e i).2) - 1)
  rw [sub_sub_cancel, norm_one] at h1p
  have htu := hflow.2.2.2.2.2.2.2.2.2.2.2.2 (p1Hat (e i).1, p1Hat (e i).2)
    (hitBase (e i) w₀) (canonDir F (e i) w₀) hw₀c.1 hk₀ (by linarith) t _ ht hT2 (congrFun (hΓt.trans hB2.1.symm) _)
  rw [htu, hB2.2]; simp only [skyTwist]
  rw [c4_nullDir_normal, Matrix.mulVec_smul, smul_smul]
  congr 1
  have hm := c4_skyMult_ne ζ
  rw [mul_assoc, mul_inv, mul_comm (skyMult ζ)⁻¹ (s₁ * s₂)⁻¹, mul_assoc, inv_mul_cancel₀ hm, mul_one]


private theorem c4_an20Ray_sky_and_eq
    (hitAtlas : T_4_2_hit_atlas_core) (reparam : T_4_2_flow_reparam) (est : T_4_2_hit_estimates)
    (nr : T_4_2_null_readout) (pst : T_4_2_physical_sky_through_actual_flight)
    (sbr : T_4_2_sky_branch) (sbe : T_4_2_sky_branch_estimates) (hSkyKod : T_4_2_sky_kodaira)
    (hTimeClock : T_6_2_an32_time_clock) (hSkyHit : T_6_2_an35_sky_hit)
    {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {Λ' : ℂ} {P_tr : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R_hit T_hit ρX δ₁ R₁ ρE δ Rd : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (htrans : IsHitTransition F γ T_hit R_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart))
    {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hDch : ∀ l, D.chart l = k5Tube δ Rd)
    (hPres : IsPrescribedMoser P (hilbertForm g F P.physicalChart) D Y)
    (hPush : IsPushedForwardSkies D Y
      (generationRayTupleWithFrame P Λ' g F γ P_tr R_hit T_hit)
      (D.chart, launchConjugateOverlap Y D.chart
          (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
          (hitTransition F γ T_hit R_hit P.physicalChart),
        launchConjugateTransition Y (hitTransition F γ T_hit R_hit P.physicalChart),
        fun _ z' => k5AlphaCLM z',
        an49NormalizedMultiplier Y (hitTransition F γ T_hit R_hit P.physicalChart)
          (hitContactScale F γ T_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart)),
        an49MixSky D.pointRadius (launchPulledSky Y (skyFamily F γ T_hit R_hit P.physicalChart))
          (an49PulledSkyRep Y D.chart
            (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
            (hitTransition F γ T_hit R_hit P.physicalChart) (skyFamily F γ T_hit R_hit P.physicalChart)),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0))
    (hEvA : ∀ y ∈ ball (0 : MPt) ρE, DifferentiableAt ℂ (storedEval Y false) y ∧
      storedEval Y true (storedEval Y false y) = y)
    (hσne : ∀ x ∈ ball (0 : MPt) ρE, Y (.density false) x ≠ 0)
    (hV : ∀ l, ∀ y ∈ D.chart l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hδ : 0 < δ₁) (h4 : 4 * δ₁ ≤ ρX) (hδR : δ₁ ≤ R_hit) (hR₁ : R₁ ≤ 65 / 64)
    (h18 : 18 * δ₁ < R_hit / 5) (h18E : 18 * δ₁ ≤ ρE) (h5076 : 5076 * δ₁ ≤ T_hit)
    (hE4le : ∀ y ∈ ball (0 : MPt) ρE, ‖storedEval Y false y‖ ≤ 2 * ‖y‖)
    (h36E : 36 * δ₁ ≤ ρE)
    {i : K5Chart} {z : P9Pt} (hzV : z ∈ D.chart i)
    (hMfA : AnalyticAt ℂ (storedMoser Y i false) z)
    (hMiA : AnalyticAt ℂ (storedMoser Y i true) (storedMoser Y i false z))
    (hMRight : ∀ᶠ y in 𝓝 (storedMoser Y i false z),
      storedMoser Y i true y ∈ D.chart i ∧ storedMoser Y i false (storedMoser Y i true y) = y)
    (hdens : ∀ s ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s' => Y (.density false) (storedEval Y false
        (an20PhysRay P.physicalChart F γ Y i z s'))) s ∧
      ‖Y (.density false) (storedEval Y false
        (an20PhysRay P.physicalChart F γ Y i z s)) ^ 2 - 1‖ ≤ 1 / 2)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit Y i z‖ * δ₁))
    (hIdAt : DifferentiableAt ℂ (storedEval Y true) (an20Ray P.physicalChart F γ Y ρX i z u)) :
    let O₀ := fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m)
    let φ₀ := hitTransition F γ T_hit R_hit P.physicalChart
    let Q₀ := skyFamily F γ T_hit R_hit P.physicalChart
    let Q := an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
    let τ := an32Time (fun s => Y (.density false) (storedEval Y false
      (an20PhysRay P.physicalChart F γ Y i z s))) ρX (an20ChartUnit Y i z) u
    let ang := -an49Lab F γ (P.physicalChart i) (storedMoser Y i false z) τ
    atlasCoord (launchConjugateTransition Y φ₀) (Q (an20Ray P.physicalChart F γ Y ρX i z u) i.2 i.1 ang) i = z ∧
    ∀ v : MPt,
      metricPair (generationAuxMetric Y g (an20Ray P.physicalChart F γ Y ρX i z u))
        (deriv (an20Ray P.physicalChart F γ Y ρX i z) u) v =
        skyKod (launchConjugateTransition Y φ₀) (fun _ z' => k5AlphaCLM z') Q
          (an20Ray P.physicalChart F γ Y ρX i z u) v i.2 i.1 ang i := by
  intro O₀ φ₀ Q₀ Q τ ang
  have hatlas := hitAtlas g F γ ρ₀ R_hit 5 T_hit R_hit T_hit K5Chart P.physicalChart φ₀
    hflow hflow.1 le_rfl hflow.2.1 le_rfl htrans
  obtain ⟨_, _, hPres'⟩ := hPres
  have left : ∀ l, ∀ y ∈ D.chart l, storedMoser Y l true (storedMoser Y l false y) = y :=
    fun l y hy => (hPres' l y hy).2.2.1
  have hopen : ∀ l, IsOpen (D.chart l) := fun l => by rw [hDch l]; exact c4_k5Tube_isOpen δ Rd
  have he : P.physicalChart i = (!i.2, !i.1) := hP.2.2.2.1 i
  have hμi : Y (.moserMultiplier i false) z ≠ 0 :=
    left_ne_zero_of_mul_eq_one (hPres' i z hzV).2.2.2.2.1
  have ha : an20ChartUnit Y i z ≠ 0 := mul_ne_zero (c4_sign_ne i) hμi
  obtain ⟨-, -, -, -, -, hmap, -, -, hloc, -⟩ :=
    hTimeClock (Φ := fun s => Y (.density false) (storedEval Y false
      (an20PhysRay P.physicalChart F γ Y i z s))) ha hδ h4
      (fun s hs => (hdens s hs).1) (fun s hs => (hdens s hs).2)
  set Γ := an20PhysRay P.physicalChart F γ Y i z
  set Tinv := an20ClockInv1 (an20Rate Y Γ) ρX
  set a := an20ChartUnit Y i z
  have hs : τ ∈ ball (0 : ℂ) (4 * δ₁) := hmap hu
  have htD : HasDerivAt (fun s => Tinv (s / a))
      ((a * Y (.density false) (storedEval Y false (Γ τ)) ^ 2)⁻¹) u := (hloc u hu).2.2.2.self_of_nhds
  have htube := hV i z hzV
  have hcc0 := hcanon (P.physicalChart i) htube
  have hwc : storedMoser Y i false z ∈ canonChart R_hit (P.physicalChart i) :=
    ⟨hcc0.1.trans_le hδR, hcc0.2.1, hcc0.2.2⟩
  obtain ⟨hΓ18, hamp_ne, hq1, hq2, hback⟩ :=
    c4_ray_conditions est hflow (P.physicalChart i) hwc hcc0.1 h18
      (htube.2.2.2.1.le.trans hR₁) (htube.2.2.2.2.le.trans hR₁) τ hs
  have hxr : ‖Γ τ‖ < R_hit / 5 := lt_trans hΓ18 h18
  have hxE : Γ τ ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (lt_of_lt_of_le hΓ18 h18E)
  have hX_E : storedEval Y false (Γ τ) ∈ ball (0 : MPt) ρE :=
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (hE4le (Γ τ) hxE) (by have hΓ18' : ‖Γ τ‖ < 18 * δ₁ := hΓ18; linarith [hΓ18', h36E]))
  have hτT : ‖τ‖ < T_hit := by linarith [mem_ball_zero_iff.mp hs, hflow.1, hflow.2.1]
  have hnd := c4_null_decomp nr hflow (P.physicalChart i) hwc hτT (by linarith [hflow.1]) hamp_ne
  obtain ⟨hpt_in, hpt_eq⟩ := pst g F γ ρ₀ R_hit 5 T_hit hflow K5Chart P.physicalChart i φ₀ htrans
    (storedMoser Y i false z) hwc τ (an28Amp F γ (P.physicalChart i) (storedMoser Y i false z) τ)
    (an49Lab F γ (P.physicalChart i) (storedMoser Y i false z) τ) hτT hamp_ne hxr hq1 hq2 hback hnd
  have hest := est g F γ ρ₀ R_hit 5 T_hit hflow
  have hk3 := hest.1 (P.physicalChart i) (storedMoser Y i false z) hwc.1 hwc.2.1 hwc.2.2
  have hΓd : DifferentiableAt ℂ Γ τ :=
    (AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => (hitBase (P.physicalChart i) (storedMoser Y i false z),
        canonDir F (P.physicalChart i) (storedMoser Y i false z), s))
      (hflow.2.2.2.2.2.2.2.2.2.1 _ ⟨hwc.1, hk3.2.2, hτT⟩)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
  obtain ⟨hEd, hIE0⟩ := hEvA (Γ τ) hxE
  have hId : DifferentiableAt ℂ (storedEval Y true) (storedEval Y false (Γ τ)) := hIdAt
  have hIE : ∀ᶠ y in 𝓝 (Γ τ), storedEval Y true (storedEval Y false y) = y :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hxE) fun y hy => (hEvA y hy).2
  have hin_all : ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ (A B : Bool) (w' : ℂ × ℂ),
      (Q₀ (storedEval Y true x) (!A) (!B) (-w'.1, -w'.2)).2 ∈
        storedMoser Y (Q₀ (storedEval Y true x) (!A) (!B) (-w'.1, -w'.2)).1 false ''
          D.chart (Q₀ (storedEval Y true x) (!A) (!B) (-w'.1, -w'.2)).1 := by
    intro x hx A B w'
    obtain ⟨j', z', _, hold, hco, hsame⟩ := hPush x hx A B w'
    have hmix : Q x A B w' = ((Q₀ (storedEval Y true x) (!A) (!B) (-w'.1, -w'.2)).1,
        storedMoser Y (Q₀ (storedEval Y true x) (!A) (!B) (-w'.1, -w'.2)).1 true
          (Q₀ (storedEval Y true x) (!A) (!B) (-w'.1, -w'.2)).2) := by
      simp only [Q, an49MixSky, hx, ↓reduceIte, launchPulledSky]
    change AtlasSame _ _ (Q x A B w') _ at hsame; rw [hmix] at hsame
    obtain ⟨⟨hv, hMv, z'', hz'', hz''eq⟩, h2⟩ := hsame
    have hzz : z'' = z' := by unfold launchConjugateTransition at h2; rw [← hz''eq, left j' z'' hz''] at h2; exact h2
    let ps := Q₀ (storedEval Y true x) (!A) (!B) (-w'.1, -w'.2)
    change storedMoser Y j' false z'' = φ₀ ps.1 j' (storedMoser Y ps.1 false (storedMoser Y ps.1 true ps.2)) at hz''eq
    change φ₀ ps.1 j' ps.2 = storedMoser Y j' false z' at hco
    have hφ : φ₀ ps.1 j' (storedMoser Y ps.1 false (storedMoser Y ps.1 true ps.2)) = φ₀ ps.1 j' ps.2 := by
      rw [← hz''eq, hzz, hco]
    have hback' := congrArg (φ₀ j' ps.1) hφ
    rw [hatlas.2.2.2.2.2.1 ps.1 j' _ hMv, hatlas.2.2.2.2.2.1 ps.1 j' ps.2 hold] at hback'
    exact ⟨storedMoser Y ps.1 true ps.2, hv, hback'⟩
  have hread_pt : ∀ (x' : MPt) (u' : ℂ × ℂ),
      let ps := Q₀ (storedEval Y true x') (!i.2) (!i.1) (-u'.1, -u'.2)
      ps.2 ∈ O₀ ps.1 i → φ₀ ps.1 i ps.2 ∈ storedMoser Y i false '' D.chart i →
      atlasCoord (launchConjugateTransition Y φ₀) (Q x' i.2 i.1 u') i =
        storedMoser Y i true (φ₀ ps.1 i ps.2) := by
    intro x' u' ps hj himg
    have hrep : ∀ (k : K5Chart) (p : P9Pt), p ∈ storedMoser Y k false '' D.chart k →
        ((k = ps.1 ∧ p = ps.2) ∨ (ps.2 ∈ O₀ ps.1 k ∧ p = φ₀ ps.1 k ps.2)) →
        atlasCoord (launchConjugateTransition Y φ₀) (k, storedMoser Y k true p) i =
          storedMoser Y i true (φ₀ ps.1 i ps.2) := by
      intro k p ⟨v, hv, hMv⟩ hcase
      have hMi : storedMoser Y k true p = v := by rw [← hMv]; exact left k v hv
      have hbk : storedMoser Y k false (storedMoser Y k true p) = p := by rw [hMi, hMv]
      have hki : φ₀ k i p = φ₀ ps.1 i ps.2 := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨hk, rfl⟩
        · rfl
        · have hmap' := hatlas.2.2.2.2.1 ps.1 k hk
          have hinv' := hatlas.2.2.2.2.2.1 ps.1 k ps.2 hk
          have hco := hatlas.2.2.2.2.2.2.1 k ps.1 i (φ₀ ps.1 k ps.2) hmap' (by rw [hinv']; exact hj)
          rw [hinv'] at hco; exact hco.2.symm
      show storedMoser Y i true (φ₀ k i (storedMoser Y k false (storedMoser Y k true p))) = _
      rw [hbk, hki]
    by_cases hx' : x' ∈ ball (0 : MPt) D.pointRadius
    · have hm : Q x' i.2 i.1 u' = (ps.1, storedMoser Y ps.1 true ps.2) := by
        simp only [Q, an49MixSky, hx', ↓reduceIte, launchPulledSky, ps]
      rw [hm]; exact hrep ps.1 ps.2 (hin_all x' hx' i.2 i.1 u') (Or.inl ⟨rfl, rfl⟩)
    · simp only [Q, an49MixSky, hx', ↓reduceIte, an49PulledSkyRep]
      by_cases h1 : ps.2 ∈ storedMoser Y ps.1 false '' D.chart ps.1
      · simp only [ps] at h1 ⊢; simp only [h1, ↓reduceIte]
        exact hrep ps.1 ps.2 h1 (Or.inl ⟨rfl, rfl⟩)
      · have hex : ∃ k, ps.2 ∈ O₀ ps.1 k ∧ φ₀ ps.1 k ps.2 ∈ storedMoser Y k false '' D.chart k := ⟨i, hj, himg⟩
        simp only [ps] at h1 hex ⊢; simp only [h1, ↓reduceIte, hex, ↓reduceDIte]
        exact hrep hex.choose _ hex.choose_spec.2 (Or.inr ⟨hex.choose_spec.1, rfl⟩)
  let Φ : MPt → P9Pt := fun y => atlasCoord φ₀ (Q₀ y (!i.2) (!i.1) (-ang)) i
  have hΦ_diff : DifferentiableAt ℂ Φ (Γ τ) := by
    have hζ1 : ‖(skyCoord (!i.2) (!i.1) (-ang)).1‖ < 5 / 4 := lt_of_le_of_lt (c4_p1Normal_le _ _) (by norm_num)
    have hζ2 : ‖(skyCoord (!i.2) (!i.1) (-ang)).2‖ < 5 / 4 := lt_of_le_of_lt (c4_p1Normal_le _ _) (by norm_num)
    obtain ⟨-, hdiff⟩ := sbr g F γ ρ₀ R_hit 5 T_hit R_hit T_hit hflow hflow.1 le_rfl hflow.2.1 le_rfl
    have hS : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < R_hit / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
    have hc1 := (hdiff (skyChart (!i.2) (!i.1) (-ang)) (Γ τ, skyCoord (!i.2) (!i.1) (-ang)) ⟨hxr, hζ1, hζ2⟩).differentiableAt
      (hS.mem_nhds ⟨hxr, hζ1, hζ2⟩)
    have hc4 := (DifferentiableAt.comp
      (g := fun q : Point × (ℂ × ℂ) => skyBranch F γ T_hit R_hit q.1 (skyChart (!i.2) (!i.1) (-ang)) q.2)
      (f := fun y' : Point => (y', skyCoord (!i.2) (!i.1) (-ang))) (Γ τ) hc1
      (hasFDerivAt_prodMk_left (Γ τ) _).differentiableAt).fst
    have hneg_ang' : -ang = an49Lab F γ (P.physicalChart i) (storedMoser Y i false z) τ := by simp [ang]
    have hin := hSkyHit.2.1 hflow hflow.1 le_rfl hflow.2.1 le_rfl P.physicalChart (fun _ _ => rfl) i (!i.2) (!i.1) he hxr
      (by simpa [ang] using hq1) (by simpa [ang] using hq2)
    rw [← hneg_ang'] at hin
    have hφd := (hatlas.2.2.2.1 _ i).differentiableAt ((hatlas.2.1 _ i).1.mem_nhds hin)
    exact DifferentiableAt.comp (g := φ₀ _ i) (f := fun y' : Point => (skyBranch F γ T_hit R_hit y' _ _).1) (Γ τ) hφd hc4
  have hneg_ang : (-ang.1, -ang.2) = an49Lab F γ (P.physicalChart i) (storedMoser Y i false z) τ := by
    simp [ang]
  have hΦ_val : Φ (Γ τ) = storedMoser Y i false z := by
    have h1 : Q₀ (Γ τ) (!i.2) (!i.1) (-ang) = Q₀ (Γ τ) (P.physicalChart i).1 (P.physicalChart i).2
        (an49Lab F γ (P.physicalChart i) (storedMoser Y i false z) τ) := by
      simp [he, ang]
    show atlasCoord φ₀ (Q₀ (Γ τ) (!i.2) (!i.1) (-ang)) i = _
    rw [h1]; exact hpt_eq
  have hQev : ∀ᶠ x' in 𝓝 (an20Ray P.physicalChart F γ Y ρX i z u),
      atlasCoord (launchConjugateTransition Y φ₀) (Q x' i.2 i.1 ang) i =
        storedMoser Y i true (Φ (storedEval Y true x')) := by
    have hmem := hSkyHit.2.2.2 hflow hflow.1 le_rfl hflow.2.1 le_rfl P.physicalChart (O₀ := O₀)
      (fun _ _ => rfl) i (!i.2) (!i.1) he (storedEval Y true) hId.continuousAt
      (by show ‖storedEval Y true (storedEval Y false (Γ τ))‖ < R_hit / 5; rw [hIE0]; exact hxr)
      (by simpa [ang] using hq1) (by simpa [ang] using hq2)
    have hcont : ContinuousAt (fun x' => Φ (storedEval Y true x')) (storedEval Y false (Γ τ)) :=
      ContinuousAt.comp_of_eq (f := storedEval Y true) hΦ_diff.continuousAt hId.continuousAt hIE0
    have hval : Φ (storedEval Y true (storedEval Y false (Γ τ))) = storedMoser Y i false z := by
      rw [hIE0, hΦ_val]
    have himg : ∀ᶠ x' in 𝓝 (storedEval Y false (Γ τ)),
        Φ (storedEval Y true x') ∈ storedMoser Y i false '' D.chart i := by
      have ht' : Tendsto (fun x' => Φ (storedEval Y true x'))
          (𝓝 (storedEval Y false (Γ τ))) (𝓝 (storedMoser Y i false z)) := by rw [← hval]; exact hcont.tendsto
      exact (ht'.eventually hMRight).mono fun x' hx' => ⟨_, hx'.1, hx'.2⟩
    filter_upwards [hmem, himg] with x' h2 h3'
    have hneg_ang' : -ang = an49Lab F γ (P.physicalChart i) (storedMoser Y i false z) τ := by simp [ang]
    have hps_eq : Q₀ (storedEval Y true x') (!i.2) (!i.1) (-ang.1, -ang.2) =
        Q₀ (storedEval Y true x') (!i.2) (!i.1) (-ang) := rfl
    rw [← hneg_ang'] at h2
    exact hread_pt x' ang (by simpa [hps_eq] using h2) (by simpa [hps_eq, Φ, atlasCoord] using h3')
  constructor
  · rw [hQev.self_of_nhds]; show storedMoser Y i true (Φ (storedEval Y true (storedEval Y false (Γ τ)))) = z
    rw [hIE0, hΦ_val, left i z hzV]
  · intro v
    have hX : HasDerivAt (an18Ray (storedEval Y false) Γ Tinv a)
        ((a * Y (.density false) (storedEval Y false (Γ τ)) ^ 2)⁻¹ •
          fderiv ℂ (storedEval Y false) (Γ τ) (deriv Γ τ)) u :=
      HasDerivAt.scomp (x := u) (h := fun s => Tinv (s / a))
        (HasFDerivAt.comp_hasDerivAt (x := τ) hEd.hasFDerivAt hΓd.hasDerivAt) htD
    have hLHS : metricPair (generationAuxMetric Y g (an20Ray P.physicalChart F γ Y ρX i z u))
        (deriv (an20Ray P.physicalChart F γ Y ρX i z) u) v =
        a⁻¹ * metricPair (g (Γ τ)) (deriv Γ τ)
          (fderiv ℂ (storedEval Y true) (an20Ray P.physicalChart F γ Y ρX i z u) v) := by
      have hid := (HasFDerivAt.comp (g := storedEval Y true) (f := storedEval Y false) (Γ τ)
        hId.hasFDerivAt hEd.hasFDerivAt).unique ((hasFDerivAt_id (Γ τ)).congr_of_eventuallyEq hIE)
      have hLΓ : fderiv ℂ (storedEval Y true) (storedEval Y false (Γ τ))
          (fderiv ℂ (storedEval Y false) (Γ τ) (deriv Γ τ)) = deriv Γ τ := by
        simpa using congrArg (fun M' : Point →L[ℂ] Point => M' (deriv Γ τ)) hid
      have hσ2 : Y (.density false) (storedEval Y false (Γ τ)) ^ 2 ≠ 0 := pow_ne_zero 2 (hσne _ hX_E)
      have hp : metricPair (ActualNonlinearMetricPullback.pullback (storedEval Y true) g (storedEval Y false (Γ τ)))
          ((a * Y (.density false) (storedEval Y false (Γ τ)) ^ 2)⁻¹ •
            fderiv ℂ (storedEval Y false) (Γ τ) (deriv Γ τ)) v =
          metricPair (g (storedEval Y true (storedEval Y false (Γ τ))))
            (fderiv ℂ (storedEval Y true) (storedEval Y false (Γ τ))
              ((a * Y (.density false) (storedEval Y false (Γ τ)) ^ 2)⁻¹ •
                fderiv ℂ (storedEval Y false) (Γ τ) (deriv Γ τ)))
            (fderiv ℂ (storedEval Y true) (storedEval Y false (Γ τ)) v) := by
        unfold metricPair ActualNonlinearMetricPullback.pullback
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [ActualNonlinearMetricPullback.jacobian, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
      change metricPair (generationAuxMetric Y g (an18Ray (storedEval Y false) Γ Tinv a u))
        (deriv (an18Ray (storedEval Y false) Γ Tinv a) u) v = _
      rw [hX.deriv]
      show metricPair (generationAuxMetric Y g (storedEval Y false (Γ τ))) _ v = _
      unfold generationAuxMetric metricPair at hp ⊢
      rw [Matrix.smul_mulVec, dotProduct_smul, hp, hIE0, map_smul, hLΓ, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, mul_inv, ← mul_assoc, ← mul_assoc,
        mul_comm (Y (.density false) (storedEval Y false (Γ τ)) ^ 2) a⁻¹,
        mul_assoc a⁻¹, mul_inv_cancel₀ hσ2, mul_one]; rfl
    have hmoser : ∀ ξ, k5AlphaCLM (storedMoser Y i true (Φ (Γ τ)))
        (fderiv ℂ (storedMoser Y i true) (Φ (Γ τ)) ξ) =
        a⁻¹ * hilbertForm g F P.physicalChart i (Φ (Γ τ)) ξ := by
      rw [hΦ_val]; intro ξ
      have hl : ∀ᶠ y in 𝓝 z, storedMoser Y i true (storedMoser Y i false y) = y :=
        Filter.eventually_of_mem ((hopen i).mem_nhds hzV) fun y hy => left i y hy
      have hB := (HasFDerivAt.comp (g := storedMoser Y i true) (f := storedMoser Y i false) z
        hMiA.differentiableAt.hasFDerivAt hMfA.differentiableAt.hasFDerivAt).unique
        ((hasFDerivAt_id z).congr_of_eventuallyEq hl)
      have hlin : (fderiv ℂ (storedMoser Y i true) (storedMoser Y i false z)).toLinearMap ∘ₗ
          (fderiv ℂ (storedMoser Y i false) z).toLinearMap = LinearMap.id :=
        LinearMap.ext fun w' => by simpa using congrArg (fun L : P9Pt →L[ℂ] P9Pt => L w') hB
      have hξ : fderiv ℂ (storedMoser Y i false) z (fderiv ℂ (storedMoser Y i true) (storedMoser Y i false z) ξ) = ξ := by
        simpa using LinearMap.congr_fun ((LinearMap.comp_eq_id_comm ℂ P9Pt).mp hlin) ξ
      have hid := (hPres' i z hzV).2.2.2.1 (fderiv ℂ (storedMoser Y i true) (storedMoser Y i false z) ξ)
      rw [hξ] at hid
      have hlam : generationHilbertFrameSign i / Y (.moserMultiplier i false) z = a⁻¹ := by
        show generationHilbertFrameSign i / Y (.moserMultiplier i false) z =
          (generationHilbertFrameSign i * Y (.moserMultiplier i false) z)⁻¹
        have hsi : (generationHilbertFrameSign i)⁻¹ = generationHilbertFrameSign i :=
          inv_eq_of_mul_eq_one_right (by simpa [sq] using c4_sign_sq i)
        rw [mul_inv, div_eq_mul_inv, hsi]
      rw [left i z hzV, ← hlam, div_mul_eq_mul_div, hid, mul_div_cancel_left₀ _ hμi]
    have hpt_in' : AtlasInChart O₀ (Q₀ (Γ τ) (!i.2) (!i.1) (-ang)) i := by
      have h1 : Q₀ (Γ τ) (!i.2) (!i.1) (-ang) = Q₀ (Γ τ) (P.physicalChart i).1 (P.physicalChart i).2
          (an49Lab F γ (P.physicalChart i) (storedMoser Y i false z) τ) := by simp [he, ang]
      rw [h1]; exact hpt_in
    have hkod : ∀ w' : MPt, hilbertForm g F P.physicalChart i (Φ (Γ τ)) (fderiv ℂ Φ (Γ τ) w') =
        skyTwist F γ T_hit R_hit P.physicalChart φ₀ (Γ τ) (!i.2) (!i.1) (-ang) i *
          metricPair (g (Γ τ)) ((F (Γ τ)).mulVec (nullDir (!i.2, !i.1) (-ang))) w' := fun w' =>
      hSkyKod g F γ ρ₀ R_hit 5 T_hit R_hit T_hit K5Chart P.physicalChart φ₀ hflow hflow.1 le_rfl
        hflow.2.1 le_rfl htrans (Γ τ) hxr w' (!i.2) (!i.1) (-ang) i hpt_in'
    have hvel : skyTwist F γ T_hit R_hit P.physicalChart φ₀ (Γ τ) (!i.2) (!i.1) (-ang) i •
        (F (Γ τ)).mulVec (nullDir (!i.2, !i.1) (-ang)) = deriv Γ τ :=
      c4_skyVel_direct reparam est sbr sbe hflow P.physicalChart (Γ τ) (!i.2) (!i.1) (-ang) i
        hxr (by have hΓ18' : ‖Γ τ‖ < 18 * δ₁ := hΓ18; linarith [hΓ18', h5076]) hpt_in' hΦ_val hwc hτT rfl
    have hM' : DifferentiableAt ℂ (storedMoser Y i true) (Φ (Γ τ)) := by rw [hΦ_val]; exact hMiA.differentiableAt
    have hcomp := HasFDerivAt.comp (g := storedMoser Y i true) (f := Φ ∘ storedEval Y true)
      (storedEval Y false (Γ τ)) (by rw [Function.comp_apply, hIE0]; exact hM'.hasFDerivAt)
      (HasFDerivAt.comp (g := Φ) (f := storedEval Y true) (storedEval Y false (Γ τ))
        (by rw [hIE0]; exact hΦ_diff.hasFDerivAt) hId.hasFDerivAt)
    have hRHS : skyKod (launchConjugateTransition Y φ₀) (fun _ z' => k5AlphaCLM z') Q
        (an20Ray P.physicalChart F γ Y ρX i z u) v i.2 i.1 ang i =
        (a⁻¹ * skyTwist F γ T_hit R_hit P.physicalChart φ₀ (Γ τ) (!i.2) (!i.1) (-ang) i) *
          metricPair (g (Γ τ)) ((F (Γ τ)).mulVec (nullDir (!i.2, !i.1) (-ang)))
            (fderiv ℂ (storedEval Y true) (an20Ray P.physicalChart F γ Y ρX i z u) v) := by
      unfold skyKod
      have hx0 := hQev.self_of_nhds
      have hfd := (hcomp.congr_of_eventuallyEq hQev).fderiv
      rw [show an20Ray P.physicalChart F γ Y ρX i z u = storedEval Y false (Γ τ) from rfl] at hx0 ⊢
      rw [hfd, hx0, hIE0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hmoser, hkod, mul_assoc]
    rw [hLHS, hRHS]; unfold metricPair
    have hmatch : (a⁻¹ * skyTwist F γ T_hit R_hit P.physicalChart φ₀ (Γ τ) (!i.2) (!i.1) (-ang) i) •
        (F (Γ τ)).mulVec (nullDir (!i.2, !i.1) (-ang)) = a⁻¹ • deriv Γ τ := by rw [mul_smul, hvel]
    rw [← smul_eq_mul (a⁻¹ * _), ← smul_dotProduct, hmatch, smul_dotProduct, smul_eq_mul]


private theorem c4_whits_match_point
    (reparam : T_4_2_flow_reparam) (sbr : T_4_2_sky_branch) (sbe : T_4_2_sky_branch_estimates)
    {P : GenerationPresentation} {ρ₀ R_hit T_hit δ₁ : ℝ}
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    (hR_hit : 0 < R_hit) (h3RT : 3 * R_hit ≤ T_hit)
    (h18 : 18 * δ₁ < R_hit / 5) (_h600 : 600 * δ₁ < T_hit)
    (hfl : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (htr : IsHitTransition F γ T_hit R_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart))
    (i : K5Chart) {y : MPt} {ζ : ℂ × ℂ} {τ : ℂ} {w : P9Pt} {u_scale : ℂ}
    (hy : ‖y‖ < 2 * δ₁) (hζ1 : ‖ζ.1‖ < 5 / 4) (hζ2 : ‖ζ.2‖ < 5 / 4)
    (hτ : ‖τ‖ < δ₁) (hw : w ∈ canonChart R_hit (P.physicalChart i))
    (hK : ‖(F y).mulVec (nullDir (P.physicalChart i) ζ)‖ < 5)
    (hpos : γ y ((F y).mulVec (nullDir (P.physicalChart i) ζ)) τ = hitBase (P.physicalChart i) w)
    (hvel : deriv (γ y ((F y).mulVec (nullDir (P.physicalChart i) ζ))) τ =
      u_scale • canonDir F (P.physicalChart i) w) :
    atlasCoord (hitTransition F γ T_hit R_hit P.physicalChart)
      (skyFamily F γ T_hit R_hit P.physicalChart y (P.physicalChart i).1 (P.physicalChart i).2 ζ) i = w := by
  let c := P.physicalChart i
  set cs := skyChart c.1 c.2 ζ
  set ζs := skyCoord c.1 c.2 ζ
  have hζs1 : ‖ζs.1‖ < 5 / 4 := lt_of_le_of_lt (c4_p1Normal_le _ _) (by norm_num)
  have hζs2 : ‖ζs.2‖ < 5 / 4 := lt_of_le_of_lt (c4_p1Normal_le _ _) (by norm_num)
  have hB := ((sbr g F γ ρ₀ R_hit 5 T_hit R_hit T_hit hfl hR_hit le_rfl h3RT le_rfl).1
    y cs ζs (by linarith) hζs1 hζs2).1
  have hsbe := sbe g F γ ρ₀ R_hit 5 T_hit R_hit T_hit hfl hR_hit le_rfl h3RT le_rfl
    y cs ζs (by linarith) hζs1 hζs2
  obtain ⟨hτb_le, _, _, hsbu, -⟩ := hsbe.2.2.2 _ _ _ hB
  obtain ⟨hwb, hsb_ne, hτb_lt, hγb, hγb'⟩ := hB
  set wb := (skyBranch F γ T_hit R_hit y cs ζs).1
  set sb := (skyBranch F γ T_hit R_hit y cs ζs).2.1
  set τb := (skyBranch F γ T_hit R_hit y cs ζs).2.2
  set m := skyMult ζ
  have hm_ne : m ≠ 0 := c4_skyMult_ne ζ
  have hm_le : ‖m‖ ≤ 25 / 16 := by
    unfold m skyMult; rw [norm_mul]
    have h1 : ‖if ‖ζ.1‖ ≤ 1 then (1 : ℂ) else ζ.1‖ ≤ 5 / 4 := by split_ifs <;> [norm_num; exact hζ1.le]
    have h2 : ‖if ‖ζ.2‖ ≤ 1 then (1 : ℂ) else ζ.2‖ ≤ 5 / 4 := by split_ifs <;> [norm_num; exact hζ2.le]
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hK_eq : (F y).mulVec (nullDir c ζ) = m • (F y).mulVec (nullDir cs ζs) := by
    rw [c4_nullDir_normal, Matrix.mulVec_smul]
  have hmet : ∀ x : Point, ‖x‖ < ρ₀ → (∀ p' q', AnalyticAt ℂ (fun x' => g x' p' q') x) ∧ (g x).det ≠ 0 :=
    fun x hx => ⟨(hfl.2.2.2.2.1 x hx).1, (hfl.2.2.2.2.1 x hx).2.2⟩
  have hkb_K : ‖canonDir F cs wb‖ < 5 := hfl.2.2.2.2.2.2.2.1 cs _ (hitDir wb) hwb.1 hwb.2.1 hwb.2.2
  have hτ_comb : ‖sb * (m * τ - τb)‖ < T_hit := by
    rw [norm_mul]
    have h1 : ‖m * τ - τb‖ ≤ 25 / 16 * δ₁ + 32 / 15 * (2 * δ₁) := by
      calc ‖m * τ - τb‖ ≤ ‖m * τ‖ + ‖τb‖ := norm_sub_le _ _
        _ = ‖m‖ * ‖τ‖ + ‖τb‖ := by rw [norm_mul]
        _ ≤ 25 / 16 * δ₁ + 32 / 15 * (2 * δ₁) :=
            add_le_add (mul_le_mul hm_le hτ.le (norm_nonneg _) (by norm_num)) (by linarith)
    have h2 := mul_le_mul hsbu h1 (norm_nonneg _) (by norm_num)
    linarith
  have hτ_mτ : ‖m * τ‖ < T_hit := by
    rw [norm_mul]; have h1 := mul_le_mul hm_le hτ.le (norm_nonneg _) (by norm_num); linarith
  have hR1 := reparam g γ ρ₀ R_hit 5 T_hit hmet hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1
    y ((F y).mulVec (nullDir cs ζs)) 0 m (by linarith) hsbe.2.1
    (by rw [norm_zero]; linarith)
    (by rw [(hfl.2.2.2.2.2.2.1.2 _ _ (by linarith) hsbe.2.1).1]; linarith)
    (by rw [(hfl.2.2.2.2.2.2.1.2 _ _ (by linarith) hsbe.2.1).2.1, ← hK_eq]; exact hK)
    τ (by linarith) (by simpa using hτ_mτ)
  rw [(hfl.2.2.2.2.2.2.1.2 _ _ (by linarith) hsbe.2.1).1,
      (hfl.2.2.2.2.2.2.1.2 _ _ (by linarith) hsbe.2.1).2.1, ← hK_eq, zero_add] at hR1
  have hkd : sb⁻¹ • deriv (γ y ((F y).mulVec (nullDir cs ζs))) τb = canonDir F cs wb := by
    rw [hγb', smul_smul, inv_mul_cancel₀ hsb_ne, one_smul]
  have hsum_t : τb + sb⁻¹ * (sb * (m * τ - τb)) = m * τ := by
    rw [← mul_assoc, inv_mul_cancel₀ hsb_ne, one_mul]; ring
  have hR2 := reparam g γ ρ₀ R_hit 5 T_hit hmet hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1
    y ((F y).mulVec (nullDir cs ζs)) τb sb⁻¹ (by linarith) hsbe.2.1
    hτb_lt (by rw [hγb]; exact hwb.1) (by rw [hkd]; exact hkb_K) (sb * (m * τ - τb)) hτ_comb
    (by rw [hsum_t]; exact hτ_mτ)
  rw [hkd, hγb, hsum_t] at hR2
  have hcan : canonHitAt F γ T_hit
      (hitBase (P.physicalChart (P.physicalChart.symm cs)) wb)
      (canonDir F (P.physicalChart (P.physicalChart.symm cs)) wb)
      (P.physicalChart i) w (sb⁻¹ * m⁻¹ * u_scale) (sb * (m * τ - τb)) := by
    rw [Equiv.apply_symm_apply]
    refine ⟨hτ_comb, hR2.1.trans (hR1.1.symm.trans hpos), ?_⟩
    have hv1 : deriv (γ y ((F y).mulVec (nullDir cs ζs))) (m * τ) =
        m⁻¹ • deriv (γ y ((F y).mulVec (nullDir c ζ))) τ := by
      have h := congrArg (fun v : Point => m⁻¹ • v) hR1.2
      simp only [smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at h; exact h.symm
    rw [hR2.2, hv1, hvel, smul_smul, smul_smul]
  obtain ⟨_, _, _, _, huniq⟩ := htr (P.physicalChart.symm cs) i wb
    ⟨by rw [Equiv.apply_symm_apply]; exact hwb, w, hw, _, _, hcan⟩
  exact (huniq w _ _ hw hcan).1.symm


private theorem c4_whits_hit_time_an
    (compInv : T_6_2_compact_parameter_inverse)
    {P : GenerationPresentation} {η R_hit T_hit δ₁ R₁ : ℝ}
    {F : ℂ × Point → Matrix Index Index ℂ} {γ : ℂ × (Point × Point × ℂ) → Point}
    (hη : 0 < η) (h18 : 18 * δ₁ < R_hit / 5) (h600 : 600 * δ₁ < T_hit)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
      γ (0, x, v, t) = x + t • v)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (i : K5Chart) {w₀ : P9Pt} (hw₀ : w₀ ∈ launchPhysicalTube δ₁ R₁) (hR₁ : R₁ ≤ 65 / 64)
    {s₀ : ℂ} (hs₀ : ‖s₀‖ < δ₁ / 2) :
    let c := P.physicalChart i
    let ζ₀ := hitDir w₀
    let y₀ := hitBase c w₀ + s₀ • nullDir c ζ₀
    let K_fn : ℂ × MPt × (ℂ × ℂ) → Point := fun q => (F (q.1, q.2.1)).mulVec (nullDir c q.2.2)
    let Γ_fn : (ℂ × MPt × (ℂ × ℂ)) × ℂ → Point := fun p => γ (p.1.1, p.1.2.1, K_fn p.1, p.2)
    ‖y₀‖ < 2 * δ₁ ∧ ‖ζ₀.1‖ < 5 / 4 ∧ ‖ζ₀.2‖ < 5 / 4 ∧
    ‖K_fn (0, y₀, ζ₀)‖ < 5 ∧
    AnalyticAt ℂ K_fn (0, y₀, ζ₀) ∧
    AnalyticAt ℂ Γ_fn ((0, y₀, ζ₀), -s₀) ∧
    ∃ τ_fn : ℂ × MPt × (ℂ × ℂ) → ℂ,
      AnalyticAt ℂ τ_fn (0, y₀, ζ₀) ∧
      τ_fn (0, y₀, ζ₀) = -s₀ ∧
      ∀ᶠ q : ℂ × MPt × (ℂ × ℂ) in 𝓝 (0, y₀, ζ₀), Γ_fn (q, τ_fn q) (p1Hat c.1, p1Hat c.2) = 0 := by
  intro c ζ₀ y₀ K_fn Γ_fn
  have hcc0 := hcanon c hw₀
  have hδ₁ : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg _) hcc0.1
  have hζ1 : ‖ζ₀.1‖ < 5 / 4 := lt_of_lt_of_le hw₀.2.2.2.1 (by linarith)
  have hζ2 : ‖ζ₀.2‖ < 5 / 4 := lt_of_lt_of_le hw₀.2.2.2.2 (by linarith)
  have hnd_le : ‖nullDir c ζ₀‖ ≤ 25 / 16 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q => ?_
    show ‖p1Spinor c.1 ζ₀.1 q.1 * p1Spinor c.2 ζ₀.2 q.2‖ ≤ 25 / 16
    rw [norm_mul]
    have h1 : ‖p1Spinor c.1 ζ₀.1 q.1‖ ≤ 5 / 4 := by unfold p1Spinor; split_ifs <;> [norm_num; exact hζ1.le]
    have h2 : ‖p1Spinor c.2 ζ₀.2 q.2‖ ≤ 5 / 4 := by unfold p1Spinor; split_ifs <;> [norm_num; exact hζ2.le]
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hy₀_lt : ‖y₀‖ < 2 * δ₁ := by
    calc ‖y₀‖ ≤ ‖hitBase c w₀‖ + ‖s₀ • nullDir c ζ₀‖ := norm_add_le _ _
      _ = ‖hitBase c w₀‖ + ‖s₀‖ * ‖nullDir c ζ₀‖ := by rw [norm_smul]
      _ < δ₁ + (δ₁ / 2) * (25 / 16) := add_lt_add_of_lt_of_le hcc0.1
          (mul_le_mul hs₀.le hnd_le (norm_nonneg _) (by linarith))
      _ < 2 * δ₁ := by linarith
  have hy₀R : ‖y₀‖ < R_hit := by linarith
  have hk₀_lt : ‖K_fn (0, y₀, ζ₀)‖ < 5 := by
    show ‖(F (0, y₀)).mulVec (nullDir c ζ₀)‖ < 5
    rw [hF0 y₀ (mem_ball_zero_iff.mpr hy₀R), Matrix.one_mulVec]; linarith
  have hms₀T : ‖-s₀‖ < T_hit := by rw [norm_neg]; linarith
  have hK_an : AnalyticAt ℂ K_fn (0, y₀, ζ₀) := by
    refine AnalyticAt.pi fun a => ?_
    show AnalyticAt ℂ (fun q : ℂ × MPt × (ℂ × ℂ) => ∑ b : Index, F (q.1, q.2.1) a b * nullDir c q.2.2 b) (0, y₀, ζ₀)
    refine Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
    have hF_q : AnalyticAt ℂ (fun q : ℂ × MPt × (ℂ × ℂ) => F (q.1, q.2.1) a b) (0, y₀, ζ₀) :=
      c4_comp (hFA a b (0, y₀) ⟨mem_ball_self hη, mem_ball_zero_iff.mpr hy₀R⟩)
        (analyticAt_fst.prod (c4_snd_fst (0, y₀, ζ₀))) rfl
    have hnd_q : AnalyticAt ℂ (fun q : ℂ × MPt × (ℂ × ℂ) => nullDir c q.2.2 b) (0, y₀, ζ₀) := by
      show AnalyticAt ℂ (fun q : ℂ × MPt × (ℂ × ℂ) => p1Spinor c.1 q.2.2.1 b.1 * p1Spinor c.2 q.2.2.2 b.2) _
      have hs1 : AnalyticAt ℂ (fun q : ℂ × MPt × (ℂ × ℂ) => p1Spinor c.1 q.2.2.1 b.1) (0, y₀, ζ₀) := by
        unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact analyticAt_fst.comp (c4_snd_snd _)]
      have hs2 : AnalyticAt ℂ (fun q : ℂ × MPt × (ℂ × ℂ) => p1Spinor c.2 q.2.2.2 b.2) (0, y₀, ζ₀) := by
        unfold p1Spinor; split_ifs <;> [exact analyticAt_const; exact analyticAt_snd.comp (c4_snd_snd _)]
      exact hs1.fun_mul hs2
    exact hF_q.fun_mul hnd_q
  have hΓ_an : AnalyticAt ℂ Γ_fn ((0, y₀, ζ₀), -s₀) :=
    c4_comp (hγA (0, y₀, K_fn (0, y₀, ζ₀), -s₀) ⟨mem_ball_self hη, hy₀R, hk₀_lt, hms₀T⟩)
      ((analyticAt_fst.comp analyticAt_fst).prod ((c4_comp (c4_snd_fst (0, y₀, ζ₀)) analyticAt_fst rfl).prod
        ((c4_comp hK_an analyticAt_fst rfl).prod analyticAt_snd))) rfl
  let G : (ℂ × MPt × (ℂ × ℂ)) × ℂ → ℂ := fun p => Γ_fn p (p1Hat c.1, p1Hat c.2)
  have hG_an : AnalyticAt ℂ G ((0, y₀, ζ₀), -s₀) := c4_proj_comp (p1Hat c.1, p1Hat c.2) hΓ_an
  have hG0 : G ((0, y₀, ζ₀), -s₀) = 0 := by
    have hK0 : K_fn (0, y₀, ζ₀) = nullDir c ζ₀ := by simp [K_fn, hF0 y₀ (mem_ball_zero_iff.mpr hy₀R)]
    change γ (0, y₀, K_fn (0, y₀, ζ₀), -s₀) (p1Hat c.1, p1Hat c.2) = 0
    rw [hK0, hγ0 y₀ (mem_ball_zero_iff.mpr hy₀R) (nullDir c ζ₀) (mem_ball_zero_iff.mpr (by linarith)) (-s₀) (mem_ball_zero_iff.mpr hms₀T)]
    simp [y₀, hitBase]
  have hG_deriv : HasFDerivAt (fun τ : ℂ => G ((0, y₀, ζ₀), τ)) (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) (-s₀) := by
    have hev : (fun τ : ℂ => G ((0, y₀, ζ₀), τ)) =ᶠ[𝓝 (-s₀)] fun τ => y₀ (p1Hat c.1, p1Hat c.2) + τ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hms₀T)] with τ hτ
      have hK0 : K_fn (0, y₀, ζ₀) = nullDir c ζ₀ := by simp [K_fn, hF0 y₀ (mem_ball_zero_iff.mpr hy₀R)]
      change γ (0, y₀, K_fn (0, y₀, ζ₀), τ) (p1Hat c.1, p1Hat c.2) = _
      rw [hK0, hγ0 y₀ (mem_ball_zero_iff.mpr hy₀R) (nullDir c ζ₀) (mem_ball_zero_iff.mpr (by linarith)) τ hτ]
      have h1 : nullDir c ζ₀ (p1Hat c.1, p1Hat c.2) = 1 := by rcases c with ⟨a, b⟩; cases a <;> cases b <;> simp [nullDir, p1Spinor, p1Hat]
      simp [h1]
    have h1 := ((hasFDerivAt_const (𝕜 := ℂ) (y₀ (p1Hat c.1, p1Hat c.2)) (-s₀)).add (hasFDerivAt_id (𝕜 := ℂ) (-s₀))).congr_of_eventuallyEq hev
    simpa using h1
  obtain ⟨U_i, V_i, J_i, _, hCU, hVo, hCV, _, hJU, hGJ, hJA⟩ :=
    compInv (E := ℂ × MPt × (ℂ × ℂ)) (X := ℂ) G {((0, y₀, ζ₀), -s₀)} isCompact_singleton
      (Set.injOn_singleton _ _) (fun p hp => by rw [mem_singleton_iff.mp hp]; exact hG_an)
      (fun p hp => by rw [mem_singleton_iff.mp hp]; exact ⟨ContinuousLinearEquiv.refl ℂ ℂ, hG_deriv⟩)
  let τ_fn : ℂ × MPt × (ℂ × ℂ) → ℂ := fun q => J_i (q, 0)
  have hp0V : ((0, y₀, ζ₀), (0 : ℂ)) ∈ V_i := hCV ⟨((0, y₀, ζ₀), -s₀), mem_singleton _, Prod.ext rfl hG0⟩
  refine ⟨hy₀_lt, hζ1, hζ2, hk₀_lt, hK_an, hΓ_an, τ_fn,
    c4_comp (hJA _ hp0V) (analyticAt_id.prod analyticAt_const) rfl, ?_, ?_⟩
  · have h1 := hJU ((0, y₀, ζ₀), -s₀) (hCU (mem_singleton _))
    simpa [τ_fn, hG0] using h1
  · exact Filter.mem_of_superset
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hVo.mem_nhds hp0V))
      fun q hqV => hGJ (q, 0) hqV



private theorem c4_hitBase_chartToPhysical (c : Bool × Bool) (Y U : Point)
    (h0 : Y (p1Hat c.1, p1Hat c.2) = 0) :
    hitBase c (p59ChartToPhysical c Y U) = Y := by
  funext a; unfold hitBase
  split_ifs with h1 h2 h3
  · rw [h1]; exact h0.symm
  · rw [h2]; rfl
  · rw [h3]; rfl
  · have h4 : a = (p1Other c.1, p1Other c.2) := by
      rcases c with ⟨c1, c2⟩; rcases a with ⟨a1, a2⟩
      cases c1 <;> cases c2 <;> fin_cases a1 <;> fin_cases a2 <;>
        simp [p1Hat, p1Other] at h1 h2 h3 ⊢
    rw [h4]; rfl

private theorem c4_chartToPhysical_flat (c : Bool × Bool) (w₀ : P9Pt) :
    p59ChartToPhysical c (hitBase c w₀) (nullDir c (hitDir w₀)) = w₀ := by
  have hne : ∀ a : Bool, p1Other a ≠ p1Hat a := fun a => by cases a <;> decide
  have hsh : ∀ (a : Bool) (u : ℂ), p1Spinor a u (p1Hat a) = 1 := fun a u => by simp [p1Spinor]
  have hso : ∀ (a : Bool) (u : ℂ), p1Spinor a u (p1Other a) = u := fun a u => by simp [p1Spinor, hne a]
  funext m; simp only [p59ChartToPhysical]
  fin_cases m
  · simp [hitBase, hne c.1]
  · simp [hitBase, hne c.2, (hne c.1).symm]
  · simp [hitBase, hne c.1, hne c.2]
  · change nullDir c (hitDir w₀) (p1Other c.1, p1Hat c.2) / nullDir c (hitDir w₀) (p1Hat c.1, p1Hat c.2) = w₀ 3
    simp [nullDir, hsh, hso]; rfl
  · change nullDir c (hitDir w₀) (p1Hat c.1, p1Other c.2) / nullDir c (hitDir w₀) (p1Hat c.1, p1Hat c.2) = w₀ 4
    simp [nullDir, hsh, hso]; rfl

private theorem c4_canonChart_isOpen (R : ℝ) (c : Bool × Bool) : IsOpen (canonChart R c) := by
  have hb : Continuous (hitBase c) := continuous_pi fun q => by
    unfold hitBase; split_ifs <;> [exact continuous_const; exact continuous_apply 0; exact continuous_apply 1; exact continuous_apply 2]
  exact (isOpen_lt (continuous_norm.comp hb) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))

private theorem c4_whits_point_step
    (reparam : T_4_2_flow_reparam) (nr : T_4_2_null_readout)
    (sbr : T_4_2_sky_branch) (sbe : T_4_2_sky_branch_estimates)
    {P : GenerationPresentation} {ρ₀ R_hit T_hit δ₁ : ℝ}
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    (hR_hit : 0 < R_hit) (h3RT : 3 * R_hit ≤ T_hit) (h18 : 18 * δ₁ < R_hit / 5) (h600 : 600 * δ₁ < T_hit)
    (hfl : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (htr : IsHitTransition F γ T_hit R_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart))
    (i : K5Chart) {y : MPt} {ζ : ℂ × ℂ} {τ : ℂ} {Y V U : Point}
    (hqy : ‖y‖ < 2 * δ₁) (hqζ1 : ‖ζ.1‖ < 5 / 4) (hqζ2 : ‖ζ.2‖ < 5 / 4) (hqτ : ‖τ‖ < δ₁)
    (hY_eq : Y = γ y ((F y).mulVec (nullDir (P.physicalChart i) ζ)) τ)
    (hV_eq' : V = deriv (fun s => γ y ((F y).mulVec (nullDir (P.physicalChart i) ζ)) s) τ)
    (hU_eq : U = (F Y)⁻¹.mulVec V)
    (hG_q : Y (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2) = 0)
    (hqw : p59ChartToPhysical (P.physicalChart i) Y U ∈ canonChart R_hit (P.physicalChart i))
    (hqUne : U (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2) ≠ 0)
    (hqY : ‖Y‖ < R_hit) (hqK : ‖(F y).mulVec (nullDir (P.physicalChart i) ζ)‖ < 5) :
    atlasCoord (hitTransition F γ T_hit R_hit P.physicalChart)
      (skyFamily F γ T_hit R_hit P.physicalChart y (P.physicalChart i).1 (P.physicalChart i).2 ζ) i =
      p59ChartToPhysical (P.physicalChart i) Y U := by
  set c := P.physicalChart i
  set w := p59ChartToPhysical c Y U
  set K := (F y).mulVec (nullDir c ζ)
  have hbase_eq : hitBase c w = Y := c4_hitBase_chartToPhysical c Y U hG_q
  have hdetY := c4_frame_det hfl hqY
  have hFU : (F Y).mulVec U = V := by
    rw [hU_eq]; simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetY), Matrix.one_mulVec]
  have hK0_null : metricPair (g y) K K = 0 := by
    have h := c4_pair_frame (F y) (g y) (nullDir c ζ)
    rw [(hfl.2.2.2.2.2.1.2 y (mem_ball_zero_iff.mpr (by linarith))).2.1, nr.1 c ζ] at h; exact h.symm
  have hUnull : metricPair FixedTangent.metric U U = 0 := by
    have h1 := (hfl.2.2.2.2.2.2.2.2.2.2.2.1 y K τ (by linarith) hqK (by linarith)).2.trans hK0_null
    rw [← hY_eq, ← hV_eq'] at h1
    rw [← (hfl.2.2.2.2.2.1.2 Y (mem_ball_zero_iff.mpr hqY)).2.1, c4_pair_frame, hFU]; exact h1
  have hV_eq : deriv (fun s => γ y K s) τ = U (p1Hat c.1, p1Hat c.2) • canonDir F c w := by
    have hdec := nr.2 c U hUnull hqUne
    have h2 := congrArg (F Y).mulVec hdec
    rw [hFU, Matrix.mulVec_smul] at h2
    rw [← hV_eq', h2]; simp only [canonDir, hbase_eq]; congr 2
  exact c4_whits_match_point reparam sbr sbe hR_hit h3RT h18 h600 hfl htr i
    hqy hqζ1 hqζ2 hqτ hqw hqK (hY_eq.symm.trans hbase_eq.symm) hV_eq

private theorem c4_whits_build_YV
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {P : GenerationPresentation} {R_hit T_hit : ℝ}
    {F : ℂ × Point → Matrix Index Index ℂ}
    {γ : ℂ × (Point × Point × ℂ) → Point}
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
      γ (0, x, v, t) = x + t • v)
    (i : K5Chart) {w₀ : P9Pt} {s₀ : ℂ}
    (hy₀R : ‖hitBase (P.physicalChart i) w₀ + s₀ • nullDir (P.physicalChart i) (hitDir w₀)‖ < R_hit)
    (hms₀T : ‖-s₀‖ < T_hit)
    (hk₀_lt : ‖(F (0, hitBase (P.physicalChart i) w₀ + s₀ • nullDir (P.physicalChart i) (hitDir w₀))).mulVec
      (nullDir (P.physicalChart i) (hitDir w₀))‖ < 5)
    (hΓ_an : AnalyticAt ℂ (fun p : (ℂ × MPt × (ℂ × ℂ)) × ℂ =>
      γ (p.1.1, p.1.2.1, (F (p.1.1, p.1.2.1)).mulVec (nullDir (P.physicalChart i) p.1.2.2), p.2))
      ((0, hitBase (P.physicalChart i) w₀ + s₀ • nullDir (P.physicalChart i) (hitDir w₀), hitDir w₀), -s₀))
    (τ_fn : ℂ × MPt × (ℂ × ℂ) → ℂ)
    (hτ_an : AnalyticAt ℂ τ_fn
      (0, hitBase (P.physicalChart i) w₀ + s₀ • nullDir (P.physicalChart i) (hitDir w₀), hitDir w₀))
    (hτ0 : τ_fn (0, hitBase (P.physicalChart i) w₀ + s₀ • nullDir (P.physicalChart i) (hitDir w₀), hitDir w₀) = -s₀) :
    let c := P.physicalChart i
    let ζ₀ := hitDir w₀
    let y₀ := hitBase c w₀ + s₀ • nullDir c ζ₀
    ∃ (Y_fn V_fn : ℂ × MPt × (ℂ × ℂ) → Point),
      (∀ q, Y_fn q = γ (q.1, q.2.1, (F (q.1, q.2.1)).mulVec (nullDir c q.2.2), τ_fn q)) ∧
      (∀ q, V_fn q = deriv (fun τ => γ (q.1, q.2.1, (F (q.1, q.2.1)).mulVec (nullDir c q.2.2), τ)) (τ_fn q)) ∧
      AnalyticAt ℂ Y_fn (0, y₀, ζ₀) ∧ Y_fn (0, y₀, ζ₀) = hitBase c w₀ ∧
      (∀ a : Index, AnalyticAt ℂ (fun q => V_fn q a) (0, y₀, ζ₀)) ∧
      V_fn (0, y₀, ζ₀) = nullDir c ζ₀ := by
  intro c ζ₀ y₀
  let K_fn : ℂ × MPt × (ℂ × ℂ) → Point := fun q => (F (q.1, q.2.1)).mulVec (nullDir c q.2.2)
  let Γ_fn : (ℂ × MPt × (ℂ × ℂ)) × ℂ → Point := fun p => γ (p.1.1, p.1.2.1, K_fn p.1, p.2)
  let Y_fn : ℂ × MPt × (ℂ × ℂ) → Point := fun q => Γ_fn (q, τ_fn q)
  let V_fn : ℂ × MPt × (ℂ × ℂ) → Point := fun q => deriv (fun τ => Γ_fn (q, τ)) (τ_fn q)
  have hY_an : AnalyticAt ℂ Y_fn (0, y₀, ζ₀) :=
    c4_comp hΓ_an (analyticAt_id.prod hτ_an) (Prod.ext rfl hτ0)
  have hK0 : K_fn (0, y₀, ζ₀) = nullDir c ζ₀ := by simp [K_fn, hF0 y₀ (mem_ball_zero_iff.mpr hy₀R)]
  have hnd5 : ‖nullDir c ζ₀‖ < 5 := by rw [← hK0]; exact hk₀_lt
  have hY0 : Y_fn (0, y₀, ζ₀) = hitBase c w₀ := by
    change γ (0, y₀, K_fn (0, y₀, ζ₀), τ_fn (0, y₀, ζ₀)) = hitBase c w₀
    rw [hK0, hτ0, hγ0 y₀ (mem_ball_zero_iff.mpr hy₀R) (nullDir c ζ₀) (mem_ball_zero_iff.mpr hnd5) (-s₀) (mem_ball_zero_iff.mpr hms₀T)]
    simp [y₀]
  have hV_an : ∀ a : Index, AnalyticAt ℂ (fun q => V_fn q a) (0, y₀, ζ₀) := fun a => by
    have hd := c4_param_deriv_an jetCalc (c4_proj_comp a hΓ_an)
    refine (c4_comp hd (analyticAt_id.prod hτ_an) (Prod.ext rfl hτ0)).congr ?_
    filter_upwards [(c4_ev_an_tendsto hΓ_an
      ((continuousAt_id.prodMk hτ_an.continuousAt).tendsto.mono_right (by rw [hτ0]; exact le_rfl)))] with q hq
    have hdiff : DifferentiableAt ℂ (fun τ => Γ_fn (q, τ)) (τ_fn q) :=
      (c4_comp hq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt
      (τ_fn q) hdiff.hasDerivAt).deriv
  have hV0 : V_fn (0, y₀, ζ₀) = nullDir c ζ₀ := by
    have hev : (fun τ : ℂ => Γ_fn ((0, y₀, ζ₀), τ)) =ᶠ[𝓝 (-s₀)] fun τ => y₀ + τ • nullDir c ζ₀ := by
      filter_upwards [(isOpen_ball (ε := T_hit)).mem_nhds (mem_ball_zero_iff.mpr hms₀T)] with τ hτ
      change γ (0, y₀, K_fn (0, y₀, ζ₀), τ) = _
      rw [hK0, hγ0 y₀ (mem_ball_zero_iff.mpr hy₀R) (nullDir c ζ₀) (mem_ball_zero_iff.mpr hnd5) τ hτ]
    change deriv (fun τ => Γ_fn ((0, y₀, ζ₀), τ)) (τ_fn (0, y₀, ζ₀)) = nullDir c ζ₀
    rw [hτ0, hev.deriv_eq]
    exact (((hasDerivAt_const (-s₀) y₀).add ((hasDerivAt_id (-s₀)).smul_const (nullDir c ζ₀))).deriv).trans (by simp)
  exact ⟨Y_fn, V_fn, fun _ => rfl, fun _ => rfl, hY_an, hY0, hV_an, hV0⟩

private theorem c4_whits_inv_F
    {η R_hit : ℝ} {F : ℂ × Point → Matrix Index Index ℂ}
    (hη : 0 < η)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) R_hit))
    {q₀ : ℂ × MPt × (ℂ × ℂ)} (hq₀ : q₀.1 = 0)
    {Y_fn : ℂ × MPt × (ℂ × ℂ) → Point}
    (hY_an : AnalyticAt ℂ Y_fn q₀) (hY_ball : ‖Y_fn q₀‖ < R_hit) :
    F (q₀.1, Y_fn q₀) = 1 ∧
    ∀ a b : Index, AnalyticAt ℂ (fun q => (F (q.1, Y_fn q))⁻¹ a b) q₀ := by
  have hFY0 : F (q₀.1, Y_fn q₀) = 1 := by rw [hq₀]; exact hF0 _ (mem_ball_zero_iff.mpr hY_ball)
  have hFinv : ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × Point => (F v)⁻¹ a b) (0, Y_fn q₀) :=
    AnalyticMatrixInverse.analyticAt_inverse_component F
      (fun a b => hFA a b (0, Y_fn q₀) ⟨mem_ball_self hη, mem_ball_zero_iff.mpr hY_ball⟩)
      (by rw [hF0 _ (mem_ball_zero_iff.mpr hY_ball), Matrix.det_one]; exact one_ne_zero)
  exact ⟨hFY0, fun a b => (hFinv a b).comp_of_eq (analyticAt_fst.prod hY_an) (Prod.ext hq₀ rfl)⟩

private theorem c4_whits_build_U
    {η R_hit : ℝ} {F : ℂ × Point → Matrix Index Index ℂ}
    (hη : 0 < η)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) R_hit))
    (c : Bool × Bool) {w₀ : P9Pt} {y₀ : MPt} {ζ₀ : ℂ × ℂ}
    (hbwR : ‖hitBase c w₀‖ < R_hit)
    (Y_fn V_fn : ℂ × MPt × (ℂ × ℂ) → Point)
    (hY_an : AnalyticAt ℂ Y_fn (0, y₀, ζ₀)) (hY0 : Y_fn (0, y₀, ζ₀) = hitBase c w₀)
    (hV_an : ∀ a : Index, AnalyticAt ℂ (fun q => V_fn q a) (0, y₀, ζ₀))
    (hV0 : V_fn (0, y₀, ζ₀) = nullDir c ζ₀) :
    (∀ a : Index, AnalyticAt ℂ (fun q => (F (q.1, Y_fn q))⁻¹.mulVec (V_fn q) a) (0, y₀, ζ₀)) ∧
    (F (0, Y_fn (0, y₀, ζ₀)))⁻¹.mulVec (V_fn (0, y₀, ζ₀)) = nullDir c ζ₀ ∧
    (F (0, Y_fn (0, y₀, ζ₀)))⁻¹.mulVec (V_fn (0, y₀, ζ₀)) (p1Hat c.1, p1Hat c.2) ≠ 0 := by
  obtain ⟨hFY0, hFY_inv⟩ := c4_whits_inv_F hη hF0 hFA (q₀ := (0, y₀, ζ₀)) rfl hY_an (by rw [hY0]; exact hbwR)
  have hU_an : ∀ a : Index, AnalyticAt ℂ (fun q => (F (q.1, Y_fn q))⁻¹.mulVec (V_fn q) a) (0, y₀, ζ₀) := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun b _ => (hFY_inv a b).fun_mul (hV_an b)
  have hU0 : (F (0, Y_fn (0, y₀, ζ₀)))⁻¹.mulVec (V_fn (0, y₀, ζ₀)) = nullDir c ζ₀ := by
    rw [hFY0, hV0, Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix Index Index ℂ)), Matrix.one_mulVec]
  have hU0_ne : (F (0, Y_fn (0, y₀, ζ₀)))⁻¹.mulVec (V_fn (0, y₀, ζ₀)) (p1Hat c.1, p1Hat c.2) ≠ 0 := by
    rw [hU0]; rcases c with ⟨a, b⟩; cases a <;> cases b <;> simp [nullDir, p1Spinor, p1Hat]
  exact ⟨hU_an, hU0, hU0_ne⟩

private theorem c4_whits_build_w
    (c : Bool × Bool) {w₀ : P9Pt} {y₀ : MPt} {ζ₀ : ℂ × ℂ} (hζ₀ : ζ₀ = hitDir w₀)
    (Y_fn U_fn : ℂ × MPt × (ℂ × ℂ) → Point)
    (hY_an : AnalyticAt ℂ Y_fn (0, y₀, ζ₀)) (hY0 : Y_fn (0, y₀, ζ₀) = hitBase c w₀)
    (hU_an : ∀ a : Index, AnalyticAt ℂ (fun q => U_fn q a) (0, y₀, ζ₀))
    (hU0 : U_fn (0, y₀, ζ₀) = nullDir c ζ₀)
    (hU0_ne : U_fn (0, y₀, ζ₀) (p1Hat c.1, p1Hat c.2) ≠ 0) :
    AnalyticAt ℂ (fun q => p59ChartToPhysical c (Y_fn q) (U_fn q)) (0, y₀, ζ₀) ∧
    p59ChartToPhysical c (Y_fn (0, y₀, ζ₀)) (U_fn (0, y₀, ζ₀)) = w₀ := by
  have hw_an : AnalyticAt ℂ (fun q => p59ChartToPhysical c (Y_fn q) (U_fn q)) (0, y₀, ζ₀) := AnalyticAt.pi fun m => by
    fin_cases m
    · exact c4_proj_comp (p1Other c.1, p1Hat c.2) hY_an
    · exact c4_proj_comp (p1Hat c.1, p1Other c.2) hY_an
    · exact c4_proj_comp (p1Other c.1, p1Other c.2) hY_an
    · exact (hU_an (p1Other c.1, p1Hat c.2)).fun_div (hU_an (p1Hat c.1, p1Hat c.2)) hU0_ne
    · exact (hU_an (p1Hat c.1, p1Other c.2)).fun_div (hU_an (p1Hat c.1, p1Hat c.2)) hU0_ne
  have hw_val0 : p59ChartToPhysical c (Y_fn (0, y₀, ζ₀)) (U_fn (0, y₀, ζ₀)) = w₀ := by
    rw [hY0, hU0, hζ₀]; exact c4_chartToPhysical_flat c w₀
  exact ⟨hw_an, hw_val0⟩

private theorem c4_whits_joint_analytic
    (compInv : T_6_2_compact_parameter_inverse) (reparam : T_4_2_flow_reparam)
    (nr : T_4_2_null_readout) (sbr : T_4_2_sky_branch) (sbe : T_4_2_sky_branch_estimates)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {P : GenerationPresentation} {η ρ₀ R_hit T_hit δ₁ R₁ : ℝ}
    {g : ℂ → MetricField} {F : ℂ × Point → Matrix Index Index ℂ}
    {γ : ℂ × (Point × Point × ℂ) → Point}
    (hη : 0 < η) (hR_hit : 0 < R_hit) (h3RT : 3 * R_hit ≤ T_hit)
    (hδ₁R : δ₁ ≤ R_hit) (h18 : 18 * δ₁ < R_hit / 5) (h600 : 600 * δ₁ < T_hit)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
      γ (0, x, v, t) = x + t • v)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η,
      IsHitFlowData (g ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
        (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart))
    (i : K5Chart) {w₀ : P9Pt} (hw₀ : w₀ ∈ launchPhysicalTube δ₁ R₁) (hR₁ : R₁ ≤ 65 / 64)
    {s₀ : ℂ} (hs₀ : ‖s₀‖ < δ₁ / 2) :
    let c := P.physicalChart i
    let ζ₀ := hitDir w₀
    let y₀ := hitBase c w₀ + s₀ • nullDir c ζ₀
    ∃ w_hit : ℂ × MPt × (ℂ × ℂ) → P9Pt,
      AnalyticAt ℂ w_hit (0, y₀, ζ₀) ∧
      w_hit (0, y₀, ζ₀) = w₀ ∧
      ∀ᶠ p : ℂ × MPt × (ℂ × ℂ) in 𝓝 (0, y₀, ζ₀),
        atlasCoord (hitTransition (fun x => F (p.1, x)) (fun x v t => γ (p.1, x, v, t)) T_hit R_hit P.physicalChart)
          (skyFamily (fun x => F (p.1, x)) (fun x v t => γ (p.1, x, v, t)) T_hit R_hit P.physicalChart
            p.2.1 c.1 c.2 p.2.2) i = w_hit p := by
  intro c ζ₀ y₀
  have hcc0 := hcanon c hw₀
  have hδ₁ : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg _) hcc0.1
  obtain ⟨hy₀_lt, hζ1, hζ2, hk₀_lt, hK_an, hΓ_an, τ_fn, hτ_an, hτ0, hGJ_ev⟩ :=
    c4_whits_hit_time_an compInv hη h18 h600 hcanon hF0 hγ0 hFA hγA i hw₀ hR₁ hs₀
  have hy₀R : ‖y₀‖ < R_hit := by linarith
  have hms₀T : ‖-s₀‖ < T_hit := by rw [norm_neg]; linarith
  obtain ⟨Y_fn, V_fn, hY_def, hV_def, hY_an, hY0, hV_an, hV0⟩ :=
    c4_whits_build_YV jetCalc hF0 hγ0 i hy₀R hms₀T hk₀_lt hΓ_an τ_fn hτ_an hτ0
  let U_fn : ℂ × MPt × (ℂ × ℂ) → Point := fun q => (F (q.1, Y_fn q))⁻¹.mulVec (V_fn q)
  obtain ⟨hU_an, hU0, hU0_ne⟩ :=
    c4_whits_build_U hη hF0 hFA c (hcc0.1.trans_le hδ₁R) Y_fn V_fn hY_an hY0 hV_an hV0
  let w_hit : ℂ × MPt × (ℂ × ℂ) → P9Pt := fun q => p59ChartToPhysical c (Y_fn q) (U_fn q)
  obtain ⟨hw_an, hw_val0⟩ := c4_whits_build_w c rfl Y_fn U_fn hY_an hY0 hU_an hU0 hU0_ne
  have hU_def : ∀ q, U_fn q = (F (q.1, Y_fn q))⁻¹.mulVec (V_fn q) := fun _ => rfl
  have hw_def : ∀ q, w_hit q = p59ChartToPhysical c (Y_fn q) (U_fn q) := fun _ => rfl
  refine ⟨w_hit, hw_an, hw_val0, ?_⟩
  have hw0_can : w_hit (0, y₀, ζ₀) ∈ canonChart R_hit c := by
    change p59ChartToPhysical c (Y_fn (0, y₀, ζ₀)) (U_fn (0, y₀, ζ₀)) ∈ canonChart R_hit c
    rw [hw_val0]; exact ⟨hcc0.1.trans_le hδ₁R, hcc0.2.1, hcc0.2.2⟩
  filter_upwards [
    ((isOpen_ball (ε := η)).preimage continuous_fst).mem_nhds (mem_ball_self hη),
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).mem_nhds hy₀_lt,
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))) continuous_const).mem_nhds hζ1,
    (isOpen_lt (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const).mem_nhds hζ2,
    hτ_an.continuousAt.preimage_mem_nhds ((isOpen_ball (ε := δ₁)).mem_nhds (by rw [mem_ball_zero_iff, hτ0, norm_neg]; linarith)),
    hw_an.continuousAt.preimage_mem_nhds ((c4_canonChart_isOpen R_hit c).mem_nhds hw0_can),
    (hU_an (p1Hat c.1, p1Hat c.2)).continuousAt.eventually_ne hU0_ne,
    hY_an.continuousAt.preimage_mem_nhds ((isOpen_ball (ε := R_hit)).mem_nhds (by rw [mem_ball_zero_iff, hY0]; exact hcc0.1.trans_le hδ₁R)),
    hK_an.continuousAt.preimage_mem_nhds ((isOpen_ball (ε := (5 : ℝ))).mem_nhds (mem_ball_zero_iff.mpr hk₀_lt)),
    hGJ_ev]
    with q hqη hqy hqζ1 hqζ2 hqτ hqw hqUne hqY hqK hG_q
  obtain ⟨hfl, htr⟩ := hHitAt q.1 hqη
  rw [hw_def q]
  exact c4_whits_point_step reparam nr sbr sbe hR_hit h3RT h18 h600 hfl htr i
    hqy hqζ1 hqζ2 (mem_ball_zero_iff.mp hqτ) (hY_def q) (hV_def q) (hU_def q)
    (by rw [hY_def q]; exact hG_q) (by rw [← hw_def q]; exact hqw) hqUne
    (mem_ball_zero_iff.mp hqY) (mem_ball_zero_iff.mp hqK)


theorem S_5_9_rehit_sky_hit_v1_v1
    (reparam : T_4_2_flow_reparam)
    (hitAtlas : T_4_2_hit_atlas_core)
    (est : T_4_2_hit_estimates)
    (nr : T_4_2_null_readout)
    (pst : T_4_2_physical_sky_through_actual_flight)
    (sbr : T_4_2_sky_branch)
    (sbe : T_4_2_sky_branch_estimates)
    (hSkyKod : T_4_2_sky_kodaira)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hTimeClock : T_6_2_an32_time_clock)
    (hSkyHit : T_6_2_an35_sky_hit)
    (compInv : T_6_2_compact_parameter_inverse) :
    T_5_9_rehit_sky_hit_v1 :=
  ⟨c4_an20Ray_sky_and_eq hitAtlas reparam est nr pst sbr sbe hSkyKod hTimeClock hSkyHit,
   c4_whits_joint_analytic compInv reparam nr sbr sbe jetCalc⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
