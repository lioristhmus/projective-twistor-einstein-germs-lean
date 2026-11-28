module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_geom_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Proof solution for `T_6_2_an39_geom_group` (Section 6.2, version 2)

Self-contained proof of `an39_geomGroup` (`T_6_2_an39_geom_group`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private def s_gg_vel (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (c : Bool × Bool) (w : Fin 5 → ℂ) (t : ℂ) : Point :=
  (F (γ (hitBase c w) (canonDir F c w) t))⁻¹.mulVec (deriv (γ (hitBase c w) (canonDir F c w)) t)

private def s_gg_amp (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (c : Bool × Bool) (w : Fin 5 → ℂ) (t : ℂ) : ℂ :=
  s_gg_vel F γ c w t (p1Hat c.1, p1Hat c.2)

private theorem s_gg_mulVec_near (M : Matrix Index Index ℂ) (x : Point) {ε : ℝ}
    (hM : ∀ i j, ‖M i j - (1 : Matrix Index Index ℂ) i j‖ ≤ ε) :
    ‖M.mulVec x - x‖ ≤ 4 * ε * ‖x‖ := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (hM (0, 0) (0, 0))
  have hsub : M.mulVec x - x = (M - 1).mulVec x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hsub]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hrow : (M - 1).mulVec x i = ∑ j, (M i j - (1 : Matrix Index Index ℂ) i j) * x j := rfl
  rw [hrow]
  calc ‖∑ j, (M i j - (1 : Matrix Index Index ℂ) i j) * x j‖
      ≤ ∑ j : Index, ‖(M i j - (1 : Matrix Index Index ℂ) i j) * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Index, ε * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hε
    _ = 4 * ε * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h4 : (Fintype.card Index : ℝ) = 4 := by
          simp only [Fintype.card_prod, Fintype.card_fin]
          norm_num
        rw [h4]
        ring

private theorem s_gg_spinor_norm (a : Bool) {ζ : ℂ} {r : ℝ} (h1 : 1 ≤ r) (hζ : ‖ζ‖ ≤ r)
    (s : SpinIndex) : ‖p1Spinor a ζ s‖ ≤ r := by
  unfold p1Spinor
  split_ifs
  · simpa using h1
  · exact hζ

private theorem s_gg_nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) {r : ℝ} (h1 : 1 ≤ r)
    (hz1 : ‖z.1‖ ≤ r) (hz2 : ‖z.2‖ ≤ r) : ‖nullDir c z‖ ≤ r * r := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  show ‖p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2‖ ≤ r * r
  rw [norm_mul]
  exact mul_le_mul (s_gg_spinor_norm _ h1 hz1 _) (s_gg_spinor_norm _ h1 hz2 _) (norm_nonneg _)
    (by linarith)

private theorem s_gg_nullDir_hh (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  rcases c with ⟨i, j⟩
  cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat]

private theorem s_gg_nullDir_oh (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Other c.1, p1Hat c.2) = z.1 := by
  rcases c with ⟨i, j⟩
  cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat, p1Other]

private theorem s_gg_nullDir_ho (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
  rcases c with ⟨i, j⟩
  cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat, p1Other]

private theorem s_gg_vel_near {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) {t : ℂ}
    (ht : ‖t‖ < T) (hη : ‖γ (hitBase c w) (canonDir F c w) t‖ < R) :
    ‖s_gg_vel F γ c w t - nullDir c (hitDir w)‖ ≤ 1 / 10 := by
  obtain ⟨_, _, _, _, _, _, _, speed, _, _, near, flowNear, _⟩ := hflow
  have hb : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K := speed c (hitBase c w) (hitDir w) hb hw.2.1 hw.2.2
  set n := nullDir c (hitDir w)
  set k := canonDir F c w
  set u := deriv (γ (hitBase c w) k) t
  have hN : ‖n‖ ≤ 65 / 64 * (65 / 64) :=
    s_gg_nullDir_norm c (hitDir w) (by norm_num) hd1 hd2
  have hkn : ‖k - n‖ ≤ 4 * (1 / 100) * ‖n‖ :=
    s_gg_mulVec_near (F (hitBase c w)) n fun i j => (near _ hb i j).1
  have hdk : ‖u - k‖ ≤ 1 / 100 := (flowNear _ _ t hb hk ht).1
  have hun : ‖u - n‖ ≤ 1 / 100 + 4 * (1 / 100) * ‖n‖ := by
    have e : u - n = (u - k) + (k - n) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hdk hkn)
  have hu' : ‖u‖ ≤ ‖n‖ + ‖u - n‖ := by
    have e : u = n + (u - n) := by abel
    calc ‖u‖ = ‖n + (u - n)‖ := congrArg norm e
      _ ≤ ‖n‖ + ‖u - n‖ := norm_add_le _ _
  have hAu : ‖(F (γ (hitBase c w) k t))⁻¹.mulVec u - u‖ ≤ 4 * (1 / 100) * ‖u‖ :=
    s_gg_mulVec_near _ u fun i j => (near _ hη i j).2
  have hv : s_gg_vel F γ c w t = (F (γ (hitBase c w) k t))⁻¹.mulVec u := rfl
  have e : s_gg_vel F γ c w t - n =
      ((F (γ (hitBase c w) k t))⁻¹.mulVec u - u) + (u - n) := by rw [hv]; abel
  rw [e]
  have hn0 : 0 ≤ ‖n‖ := norm_nonneg _
  calc ‖((F (γ (hitBase c w) k t))⁻¹.mulVec u - u) + (u - n)‖
      ≤ ‖(F (γ (hitBase c w) k t))⁻¹.mulVec u - u‖ + ‖u - n‖ := norm_add_le _ _
    _ ≤ 1 / 10 := by linarith

private theorem s_gg_ray_conditions (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {δ₁ : ℝ} (hb : ‖hitBase c w‖ < δ₁) (h18 : 18 * δ₁ < R / 5)
    (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) :
    ∀ u ∈ Metric.ball (0 : ℂ) (4 * δ₁), AnalyticAt ℂ (an49Lab F γ c w) u ∧
      ‖γ (hitBase c w) (canonDir F c w) u‖ < R / 5 ∧ s_gg_amp F γ c w u ≠ 0 ∧
      ‖(an49Lab F γ c w u).1‖ < 5 / 4 ∧ ‖(an49Lab F γ c w u).2‖ < 5 / 4 ∧
      ‖-s_gg_amp F γ c w u * u‖ < T := by
  intro t htb
  have ht4 : ‖t‖ < 4 * δ₁ := mem_ball_zero_iff.mp htb
  have hest := est g F γ ρ₀ R K T hflow
  have hflow' := hflow
  obtain ⟨pos, budget, _, _, _, radial, _, speed, _, regular, _, _, _⟩ := hflow'
  have hbR : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K := speed c (hitBase c w) (hitDir w) hbR hw.2.1 hw.2.2
  have hk' : ‖canonDir F c w‖ ≤ 104 / 25 :=
    (hest.1 c w hbR hw.2.1 hw.2.2).1
  have hδ0 : 0 ≤ δ₁ := le_trans (norm_nonneg _) hb.le
  have htT : ‖t‖ < T := by linarith [pos, budget]
  set b := hitBase c w
  set k := canonDir F c w
  set η := γ b k
  have hpos : ‖η t - b - t • k‖ ≤ ‖t‖ / 100 := hest.2.1 b k t hbR hk htT
  have hηt : ‖η t‖ < R / 5 := by
    have e : η t = b + t • k + (η t - b - t • k) := by abel
    have h1 : ‖η t‖ ≤ ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by
      calc ‖η t‖ = ‖b + t • k + (η t - b - t • k)‖ := congrArg norm e
        _ ≤ ‖b + t • k‖ + ‖η t - b - t • k‖ := norm_add_le _ _
        _ ≤ ‖b‖ + ‖t • k‖ + ‖t‖ / 100 := add_le_add (norm_add_le _ _) hpos
        _ = ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by rw [norm_smul]
    have h2 : ‖t‖ * ‖k‖ ≤ 4 * δ₁ * (104 / 25) :=
      mul_le_mul ht4.le hk' (norm_nonneg _) (by linarith)
    linarith
  have hηR : ‖η t‖ < R := by linarith [pos]
  have hvn := s_gg_vel_near hflow c hw hd1 hd2 htT hηR
  set n := nullDir c (hitDir w) with hn
  have hcomp (p : Index) : ‖s_gg_vel F γ c w t p - n p‖ ≤ 1 / 10 := by
    have h := norm_le_pi_norm (s_gg_vel F γ c w t - n) p
    rw [Pi.sub_apply] at h
    exact h.trans hvn
  have ha1 : ‖s_gg_amp F γ c w t - 1‖ ≤ 1 / 10 := by
    have h := hcomp (p1Hat c.1, p1Hat c.2)
    rw [hn, s_gg_nullDir_hh] at h
    exact h
  have halow : 9 / 10 ≤ ‖s_gg_amp F γ c w t‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (s_gg_amp F γ c w t)
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hahigh : ‖s_gg_amp F γ c w t‖ ≤ 11 / 10 := by
    have h := norm_sub_norm_le (s_gg_amp F γ c w t) 1
    rw [norm_one] at h
    linarith
  have ha0 : s_gg_amp F γ c w t ≠ 0 := by
    intro h
    rw [h, norm_zero] at halow
    linarith
  have hapos : 0 < ‖s_gg_amp F γ c w t‖ := by linarith
  have hq1 : ‖(an49Lab F γ c w t).1‖ < 5 / 4 := by
    have h := hcomp (p1Other c.1, p1Hat c.2)
    rw [hn, s_gg_nullDir_oh] at h
    have h' : ‖s_gg_vel F γ c w t (p1Other c.1, p1Hat c.2)‖ ≤ ‖w 3‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (s_gg_vel F γ c w t (p1Other c.1, p1Hat c.2)) (hitDir w).1
      change ‖s_gg_vel F γ c w t (p1Other c.1, p1Hat c.2)‖ - ‖w 3‖ ≤ _ at h3
      linarith
    change ‖s_gg_vel F γ c w t (p1Other c.1, p1Hat c.2) / s_gg_amp F γ c w t‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]
    linarith
  have hq2 : ‖(an49Lab F γ c w t).2‖ < 5 / 4 := by
    have h := hcomp (p1Hat c.1, p1Other c.2)
    rw [hn, s_gg_nullDir_ho] at h
    have h' : ‖s_gg_vel F γ c w t (p1Hat c.1, p1Other c.2)‖ ≤ ‖w 4‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (s_gg_vel F γ c w t (p1Hat c.1, p1Other c.2)) (hitDir w).2
      change ‖s_gg_vel F γ c w t (p1Hat c.1, p1Other c.2)‖ - ‖w 4‖ ≤ _ at h3
      linarith
    change ‖s_gg_vel F γ c w t (p1Hat c.1, p1Other c.2) / s_gg_amp F γ c w t‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]
    linarith
  have hback : ‖-s_gg_amp F γ c w t * t‖ < T := by
    rw [norm_mul, norm_neg]
    have h1 : ‖s_gg_amp F γ c w t‖ * ‖t‖ ≤ 11 / 10 * (4 * δ₁) :=
      mul_le_mul hahigh ht4.le (norm_nonneg _) (by norm_num)
    linarith [pos, budget]
  have symplectic : metric.det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  have detF : (F (η t)).det ≠ 0 := by
    have gram := (radial.2 (η t) (mem_ball_zero_iff.mpr hηR)).2.1
    have dets := congrArg Matrix.det gram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at dets
    intro h
    rw [h, zero_mul, zero_mul] at dets
    exact symplectic dets.symm
  have launchA : AnalyticAt ℂ (fun s : ℂ => (b, k, s)) t :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have site : (b, k, t) ∈ flowDom R K T := ⟨hbR, hk, htT⟩
  have ηA : AnalyticAt ℂ η t :=
    AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => (b, k, s)) (regular (b, k, t) site) launchA
  have current (j : Index) : AnalyticAt ℂ (fun s => deriv η s j) t :=
    ((ContinuousLinearMap.proj j : Point →L[ℂ] ℂ).analyticAt _).comp ηA.deriv
  have regularF (i j : Index) : AnalyticAt ℂ (fun s => F (η s) i j) t :=
    AnalyticAt.comp (g := fun y => F y i j) (f := η)
      ((radial.2 (η t) (mem_ball_zero_iff.mpr hηR)).1 i j) ηA
  have vA (i : Index) : AnalyticAt ℂ (fun s => s_gg_vel F γ c w s i) t := by
    change AnalyticAt ℂ (fun s => ∑ j, (F (η s))⁻¹ i j * deriv η s j) t
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component (fun s => F (η s)) regularF detF
        i j).fun_mul (current j)
  have aA : AnalyticAt ℂ (s_gg_amp F γ c w) t := vA (p1Hat c.1, p1Hat c.2)
  have qA : AnalyticAt ℂ (an49Lab F γ c w) t :=
    ((vA (p1Other c.1, p1Hat c.2)).div aA ha0).prod ((vA (p1Hat c.1, p1Other c.2)).div aA ha0)
  exact ⟨qA, hηt, ha0, hq1, hq2, hback⟩

private theorem s_gg_rayForms_eq {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) :
    generationRayForms (W.ray p ε) =
      hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart := by
  rw [(hW.2.2.2.2.2 p hp ε hε).2.2.2.2.2.2.1]
  rfl

private theorem s_gg_physGraph (est : T_4_2_hit_estimates) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k}
    (hW : IsCartanGenerationWitness P a W) {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) (i : K5Chart) {w : P9Pt}
    (hwc : w ∈ canonChart W.chartRadius (P.physicalChart i)) {δ δ₁ : ℝ}
    {Yg Zg : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {lab : ℂ → ℂ × ℂ}
    (hlab_eq : lab = an49Lab (W.frame p ε) (W.geodesic p ε) (P.physicalChart i) w)
    (hpot : ∀ t : ℂ, ‖t‖ < δ →
      (Yg t).det ≠ 0 ∧ opticalPotential (fun s => (Yg s)⁻¹ * Zg s) t = 0)
    (hTSG : 4 * δ₁ ≤ δ → 18 * δ₁ < W.chartRadius / 5 →
      ‖hitBase (P.physicalChart i) w‖ < δ₁ → ‖w 3‖ ≤ 65 / 64 → ‖w 4‖ ≤ 65 / 64 →
      ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
        IsTangentSkyGraph
          (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
            W.chartRadius (P.physicalChart i) (P.physicalChart j))
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            P.physicalChart)
          (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart)
          (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
          i w (P.physicalChart i).1 (P.physicalChart i).2
          (W.geodesic p ε (hitBase (P.physicalChart i) w)
            (canonDir (W.frame p ε) (P.physicalChart i) w))
          lab ef fr (Metric.ball 0 (4 * δ₁)) (fun u => (Yg u)⁻¹ * Zg u))
    (h4 : 4 * δ₁ ≤ δ) (h18 : 18 * δ₁ < W.chartRadius / 5)
    (hb : ‖hitBase (P.physicalChart i) w‖ < δ₁) (hd1 : ‖w 3‖ ≤ 65 / 64)
    (hd2 : ‖w 4‖ ≤ 65 / 64) :
    ∃ (A Bb : Bool) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (M : ℂ → Fin 2 → Fin 2 → ℂ),
      P.physicalChart i = (!A, !Bb) ∧
      IsTangentSkyGraph
        (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
          W.chartRadius (P.physicalChart i) (P.physicalChart j))
        (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart)
        (generationRayForms (W.ray p ε))
        (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
        i w (!A) (!Bb)
        (W.geodesic p ε (hitBase (P.physicalChart i) w)
          (canonDir (W.frame p ε) (P.physicalChart i) w))
        w₀ e₀ f₀ (Metric.ball (0 : ℂ) (4 * δ₁)) M ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * δ₁), opticalPotential M s = 0) ∧
      DifferentiableOn ℂ w₀ (Metric.ball (0 : ℂ) (4 * δ₁)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁), ‖(w₀ t).1‖ < 5 / 4 ∧ ‖(w₀ t).2‖ < 5 / 4) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
        ‖W.geodesic p ε (hitBase (P.physicalChart i) w)
          (canonDir (W.frame p ε) (P.physicalChart i) w) t‖ < W.chartRadius / 5) := by
  subst hlab_eq
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius := (hW.2.2.2.2.2 p hp ε hε).2.2.2.1
  have hball := s_gg_ray_conditions est hflow (P.physicalChart i) hwc hb h18 hd1 hd2
  obtain ⟨ef, fr, hgraph⟩ := hTSG h4 h18 hb hd1 hd2
  refine ⟨!(P.physicalChart i).1, !(P.physicalChart i).2,
    an49Lab (W.frame p ε) (W.geodesic p ε) (P.physicalChart i) w, ef, fr,
    fun u => (Yg u)⁻¹ * Zg u,
    Prod.ext (Bool.not_not _).symm (Bool.not_not _).symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Bool.not_not, Bool.not_not, s_gg_rayForms_eq hW hp hε]
    exact hgraph
  · intro s hs
    exact (hpot s (lt_of_lt_of_le (mem_ball_zero_iff.mp hs) h4)).2
  · intro t ht
    exact (hball t ht).1.differentiableAt.differentiableWithinAt
  · intro t ht
    exact ⟨(hball t ht).2.2.2.1, (hball t ht).2.2.2.2.1⟩
  · intro t ht
    exact (hball t ht).2.1

private theorem s_gg_ray_norm (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {δ₁ : ℝ} (hb : ‖hitBase c w‖ < δ₁) (h18 : 18 * δ₁ < R / 5) :
    ∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
      ‖γ (hitBase c w) (canonDir F c w) t‖ < 18 * δ₁ := by
  intro t ht
  have ht4 : ‖t‖ < 4 * δ₁ := mem_ball_zero_iff.mp ht
  have hest := est g F γ ρ₀ R K T hflow
  have hR : 0 < R := hflow.1
  have hT3 : 3 * R ≤ T := hflow.2.1
  have hbR : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K :=
    hflow.2.2.2.2.2.2.2.1 c (hitBase c w) (hitDir w) hbR hw.2.1 hw.2.2
  have hk' : ‖canonDir F c w‖ ≤ 104 / 25 := (hest.1 c w hbR hw.2.1 hw.2.2).1
  have hδ0 : 0 ≤ δ₁ := le_trans (norm_nonneg _) hb.le
  have htT : ‖t‖ < T := by linarith
  have hpos := hest.2.1 (hitBase c w) (canonDir F c w) t hbR hk htT
  have e : γ (hitBase c w) (canonDir F c w) t = hitBase c w + t • canonDir F c w +
      (γ (hitBase c w) (canonDir F c w) t - hitBase c w - t • canonDir F c w) := by abel
  have h1 : ‖γ (hitBase c w) (canonDir F c w) t‖ ≤
      ‖hitBase c w‖ + ‖t‖ * ‖canonDir F c w‖ + ‖t‖ / 100 := by
    rw [e]
    calc _ ≤ ‖hitBase c w + t • canonDir F c w‖ +
          ‖γ (hitBase c w) (canonDir F c w) t - hitBase c w - t • canonDir F c w‖ :=
          norm_add_le _ _
      _ ≤ ‖hitBase c w‖ + ‖t • canonDir F c w‖ + ‖t‖ / 100 :=
          add_le_add (norm_add_le _ _) hpos
      _ = ‖hitBase c w‖ + ‖t‖ * ‖canonDir F c w‖ + ‖t‖ / 100 := by rw [norm_smul]
  have h2 : ‖t‖ * ‖canonDir F c w‖ ≤ 4 * δ₁ * (104 / 25) :=
    mul_le_mul ht4.le hk' (norm_nonneg _) (by linarith)
  linarith

private theorem s_gg_tube_conditions {δ₁ R₁ R : ℝ} {c : Bool × Bool} {w : P9Pt}
    (htube : w ∈ launchPhysicalTube δ₁ R₁) (hR₁ : R₁ ≤ 65 / 64)
    (hsub : launchPhysicalTube δ₁ R₁ ⊆ canonChart R c) :
    w ∈ canonChart R c ∧ ‖hitBase c w‖ < δ₁ ∧ ‖w 3‖ ≤ 65 / 64 ∧ ‖w 4‖ ≤ 65 / 64 := by
  have ht : ‖w 0‖ < δ₁ ∧ ‖w 1‖ < δ₁ ∧ ‖w 2‖ < δ₁ ∧ ‖w 3‖ < R₁ ∧ ‖w 4‖ < R₁ := htube
  obtain ⟨h0, h1, h2, h3, h4⟩ := ht
  have hδ : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg _) h0
  refine ⟨hsub htube, ?_, h3.le.trans hR₁, h4.le.trans hR₁⟩
  rw [pi_norm_lt_iff hδ]
  intro q
  simp only [hitBase]
  split_ifs
  · rw [norm_zero]
    exact hδ
  · exact h0
  · exact h1
  · exact h2

private theorem s_gg_rayGroup (est : T_4_2_hit_estimates) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k}
    (hW : IsCartanGenerationWitness P a W) {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) (i : K5Chart) {w : P9Pt} {δ δ₁ R₁ ρE : ℝ}
    (htube : w ∈ launchPhysicalTube δ₁ R₁) (hR₁ : R₁ ≤ 65 / 64)
    (hsub : launchPhysicalTube δ₁ R₁ ⊆ canonChart W.chartRadius (P.physicalChart i))
    {Yg Zg : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {lab : ℂ → ℂ × ℂ}
    (hlab_eq : lab = an49Lab (W.frame p ε) (W.geodesic p ε) (P.physicalChart i) w)
    (hpot : ∀ t : ℂ, ‖t‖ < δ →
      (Yg t).det ≠ 0 ∧ opticalPotential (fun s => (Yg s)⁻¹ * Zg s) t = 0)
    (hTSG : 4 * δ₁ ≤ δ → 18 * δ₁ < W.chartRadius / 5 →
      ‖hitBase (P.physicalChart i) w‖ < δ₁ → ‖w 3‖ ≤ 65 / 64 → ‖w 4‖ ≤ 65 / 64 →
      ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
        IsTangentSkyGraph
          (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
            W.chartRadius (P.physicalChart i) (P.physicalChart j))
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            P.physicalChart)
          (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart)
          (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
          i w (P.physicalChart i).1 (P.physicalChart i).2
          (W.geodesic p ε (hitBase (P.physicalChart i) w)
            (canonDir (W.frame p ε) (P.physicalChart i) w))
          lab ef fr (Metric.ball 0 (4 * δ₁)) (fun u => (Yg u)⁻¹ * Zg u))
    (h4 : 4 * δ₁ ≤ δ) (h18 : 18 * δ₁ < W.chartRadius / 5) (Y : StoredRayTuple ℂ)
    (hIE : ∀ y ∈ Metric.ball (0 : MPt) ρE, storedEval Y true (storedEval Y false y) = y)
    (h18E : 18 * δ₁ ≤ ρE) :
    (∃ (A Bb : Bool) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (M : ℂ → Fin 2 → Fin 2 → ℂ),
      P.physicalChart i = (!A, !Bb) ∧
      IsTangentSkyGraph
        (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
          W.chartRadius (P.physicalChart i) (P.physicalChart j))
        (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart)
        (generationRayForms (W.ray p ε))
        (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
        i w (!A) (!Bb)
        (W.geodesic p ε (hitBase (P.physicalChart i) w)
          (canonDir (W.frame p ε) (P.physicalChart i) w))
        w₀ e₀ f₀ (Metric.ball (0 : ℂ) (4 * δ₁)) M ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * δ₁), opticalPotential M s = 0) ∧
      DifferentiableOn ℂ w₀ (Metric.ball (0 : ℂ) (4 * δ₁)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁), ‖(w₀ t).1‖ < 5 / 4 ∧ ‖(w₀ t).2‖ < 5 / 4) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
        ‖W.geodesic p ε (hitBase (P.physicalChart i) w)
          (canonDir (W.frame p ε) (P.physicalChart i) w) t‖ < W.chartRadius / 5)) ∧
    W.geodesic p ε (hitBase (P.physicalChart i) w)
        (canonDir (W.frame p ε) (P.physicalChart i) w) 0 = hitBase (P.physicalChart i) w ∧
    ∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
      storedEval Y true (storedEval Y false (W.geodesic p ε (hitBase (P.physicalChart i) w)
          (canonDir (W.frame p ε) (P.physicalChart i) w) t)) =
        W.geodesic p ε (hitBase (P.physicalChart i) w)
          (canonDir (W.frame p ε) (P.physicalChart i) w) t := by
  obtain ⟨hwc, hb, hd1, hd2⟩ := s_gg_tube_conditions htube hR₁ hsub
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius := (hW.2.2.2.2.2 p hp ε hε).2.2.2.1
  refine ⟨s_gg_physGraph est hW hp hε i hwc hlab_eq hpot hTSG h4 h18 hb hd1 hd2, ?_, ?_⟩
  · have hk : ‖canonDir (W.frame p ε) (P.physicalChart i) w‖ < W.velocityBound :=
      hflow.2.2.2.2.2.2.2.1 (P.physicalChart i) (hitBase (P.physicalChart i) w) (hitDir w)
        hwc.1 hwc.2.1 hwc.2.2
    exact (hflow.2.2.2.2.2.2.1.2 _ _ hwc.1 hk).1
  · intro t ht
    have hn := s_gg_ray_norm est hflow (P.physicalChart i) hwc hb h18 t ht
    exact hIE _ (mem_ball_zero_iff.mpr (lt_of_lt_of_le hn h18E))

private theorem s_gg_hypTime (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm ρ : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    (hρT : ρ ≤ T) (h5 : 5 / 4 * r ≤ ρ) {c d : Bool × Bool} {w w' : Fin 5 → ℂ} {s τ : ℂ}
    (hw : w ∈ canonChart r c) (hw' : w' ∈ canonChart r d)
    (hhit : canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w' s τ) :
    Classical.epsilon (fun t : ℂ => t ∈ ball (0 : ℂ) ρ ∧
        γ (hitBase c w) (canonDir F c w) t (p1Hat d.1, p1Hat d.2) = 0) = τ ∧
      canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w' s
        (Classical.epsilon (fun t : ℂ => t ∈ ball (0 : ℂ) ρ ∧
          γ (hitBase c w) (canonDir F c w) t (p1Hat d.1, p1Hat d.2) = 0)) ∧
      ‖τ‖ < 5 / 4 * r := by
  obtain ⟨hi, _, hiii⟩ := est g F γ ρ₀ R K T hflow
  obtain ⟨hτ, _, _, hν⟩ := hiii r Tm hr hTm c d w w' s τ hw hw' hhit
  have hb : ‖hitBase c w‖ < R := lt_of_lt_of_le hw.1 hr
  have hk : ‖canonDir F c w‖ < K := (hi c w hb hw.2.1 hw.2.2).2.2
  have hinj := hflow.2.2.2.2.2.2.2.2.2.2.2.2 (p1Hat d.1, p1Hat d.2) (hitBase c w)
    (canonDir F c w) hb hk (lt_trans (by norm_num) hν)
  have h0 : γ (hitBase c w) (canonDir F c w) τ (p1Hat d.1, p1Hat d.2) = 0 := by
    rw [hhit.2.1]
    simp [hitBase]
  have hex : ∃ t : ℂ, t ∈ ball (0 : ℂ) ρ ∧
      γ (hitBase c w) (canonDir F c w) t (p1Hat d.1, p1Hat d.2) = 0 :=
    ⟨τ, mem_ball_zero_iff.mpr (lt_of_lt_of_le hτ h5), h0⟩
  obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
  have heq : Classical.epsilon (fun t : ℂ => t ∈ ball (0 : ℂ) ρ ∧
      γ (hitBase c w) (canonDir F c w) t (p1Hat d.1, p1Hat d.2) = 0) = τ :=
    hinj _ _ (lt_of_lt_of_le (mem_ball_zero_iff.mp he1) hρT) (lt_of_lt_of_le hhit.1 hTm)
      (he2.trans h0.symm)
  refine ⟨heq, ?_, hτ⟩
  rw [heq]
  exact hhit

private theorem s_gg_landing (est : T_4_2_hit_estimates) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k}
    (hW : IsCartanGenerationWitness P a W) {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (i j : K5Chart) {z : P9Pt} {δ₁ R₁ ρ : ℝ}
    (hV : ∀ l, ∀ y ∈ V l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) (hδR : δ₁ ≤ W.chartRadius)
    (left : ∀ l, ∀ v ∈ V l, storedMoser Y l true (storedMoser Y l false v) = v)
    (hzV : z ∈ V i)
    (hov : storedMoser Y i false z ∈ hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
      W.chartRadius (P.physicalChart i) (P.physicalChart j))
    (himg : hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      P.physicalChart i j (storedMoser Y i false z) ∈ storedMoser Y j false '' V j)
    (h5 : 5 / 4 * δ₁ ≤ ρ) (hρT : ρ ≤ W.timeRadius) :
    storedMoser Y j false (storedMoser Y j true (hitTransition (W.frame p ε) (W.geodesic p ε)
        W.timeRadius W.chartRadius P.physicalChart i j (storedMoser Y i false z))) =
      hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
        i j (storedMoser Y i false z) ∧
    storedMoser Y j true (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius
      W.chartRadius P.physicalChart i j (storedMoser Y i false z)) ∈ V j ∧
    hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
      i j (storedMoser Y i false z) ∈ launchPhysicalTube δ₁ R₁ ∧
    Classical.epsilon (fun t : ℂ => t ∈ ball (0 : ℂ) ρ ∧
        W.geodesic p ε (hitBase (P.physicalChart i) (storedMoser Y i false z))
          (canonDir (W.frame p ε) (P.physicalChart i) (storedMoser Y i false z)) t
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
      ball (0 : ℂ) (5 / 4 * δ₁) ∧
    W.geodesic p ε (hitBase (P.physicalChart i) (storedMoser Y i false z))
        (canonDir (W.frame p ε) (P.physicalChart i) (storedMoser Y i false z))
        (Classical.epsilon (fun t : ℂ => t ∈ ball (0 : ℂ) ρ ∧
          W.geodesic p ε (hitBase (P.physicalChart i) (storedMoser Y i false z))
            (canonDir (W.frame p ε) (P.physicalChart i) (storedMoser Y i false z)) t
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0)) =
      hitBase (P.physicalChart j) (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius
        W.chartRadius P.physicalChart i j (storedMoser Y i false z)) := by
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius := (hW.2.2.2.2.2 p hp ε hε).2.2.2.1
  have htr := (hW.2.2.2.2.2 p hp ε hε).2.2.2.2.2.1
  obtain ⟨z'', hz''V, hz''eq⟩ := himg
  have hinv : storedMoser Y j true (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius
      W.chartRadius P.physicalChart i j (storedMoser Y i false z)) = z'' := by
    rw [← hz''eq, left j z'' hz''V]
  have hw'tube : hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      P.physicalChart i j (storedMoser Y i false z) ∈ launchPhysicalTube δ₁ R₁ := by
    rw [← hz''eq]
    exact hV j z'' hz''V
  have hw : storedMoser Y i false z ∈ canonChart δ₁ (P.physicalChart i) :=
    hcanon _ (hV i z hzV)
  have hw' := hcanon (P.physicalChart j) hw'tube
  obtain ⟨-, s, τ, hhit, -⟩ := htr i j (storedMoser Y i false z) hov
  obtain ⟨heq, hhit', hτ⟩ :=
    s_gg_hypTime est hflow hδR le_rfl hρT h5 hw hw' hhit
  refine ⟨?_, ?_, hw'tube, ?_, hhit'.2.1⟩
  · rw [hinv, hz''eq]
  · rw [hinv]
    exact hz''V
  · rw [heq]
    exact mem_ball_zero_iff.mpr hτ

private theorem s_gg_hsub {δ₁ R₁ R : ℝ}
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) (hδR : δ₁ ≤ R) :
    ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R c := by
  intro c w hw
  have h := hcanon c hw
  exact ⟨lt_of_lt_of_le h.1 hδR, h.2.1, h.2.2⟩

/-- Proof of `T_6_2_an39_geom_group` from `T_4_2_hit_estimates`. -/
theorem S_6_2_an39_geom_group_v2 (est : T_4_2_hit_estimates) : T_6_2_an39_geom_group := by
  intro k P a W hW p hp ε hε Y V δ δ₁ R₁ ρE ρ hV hcanon hδR hR₁ left hμV hwit h4 h18 hIE h18E
    h5 hρT i j z hz
  have hz' : z ∈ V i ∧
      storedMoser Y i false z ∈ hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
        W.chartRadius (P.physicalChart i) (P.physicalChart j) ∧
      hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
        i j (storedMoser Y i false z) ∈ storedMoser Y j false '' V j := hz
  obtain ⟨hzV, hov, himg⟩ := hz'
  have hsub := s_gg_hsub hcanon hδR
  have htube := hV i z hzV
  obtain ⟨Yg, Zg, hpot, hTSG⟩ := hwit i _ htube
  obtain ⟨hG, hΓ0, hIEi⟩ :=
    s_gg_rayGroup est hW hp hε i htube hR₁ (hsub _) rfl hpot hTSG h4 h18 Y hIE h18E
  obtain ⟨A, Bb, w₀, e₀, f₀, M, he, hphys, hκ, hw₀, hlab, hxr⟩ := hG
  obtain ⟨hMM, hinvV, htubej, ht₀, hΓ1⟩ :=
    s_gg_landing est hW hp hε Y V i j hV hcanon hδR left hzV hov himg h5 hρT
  have hMM' : storedMoser Y j false (launchConjugateTransition Y (hitTransition (W.frame p ε)
      (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart) i j z) =
      hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
        i j (storedMoser Y i false z) := hMM
  have htubej' : storedMoser Y j false (launchConjugateTransition Y (hitTransition (W.frame p ε)
      (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart) i j z) ∈
      launchPhysicalTube δ₁ R₁ := by
    rw [hMM']
    exact htubej
  obtain ⟨Ygj, Zgj, hpotj, hTSGj⟩ := hwit j _ htubej'
  obtain ⟨-, hΓ0j, hIEj⟩ :=
    s_gg_rayGroup est hW hp hε j htubej' hR₁ (hsub _) rfl hpotj hTSGj h4 h18 Y hIE h18E
  refine ⟨A, Bb, w₀, e₀, f₀, M, he, hphys, hκ, hw₀, hlab, hxr, hzV, htube, hμV i z hzV, hIEi,
    hΓ0, ht₀, ?_, hinvV, hμV j _ hinvV, hΓ0j, hIEj⟩
  rw [hMM']
  exact hΓ1

end ProjectiveTwistorEinsteinGerms.Cards
