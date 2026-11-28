module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_witness_disc
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an26_witness_uniform_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an26_physical_tsg_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Proof of `T_6_2_an49_witness_disc` (Section 6.2, block AN49, supplier #2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private theorem s_an28_mulVec_near (M : Matrix Index Index ℂ) (x : Point) {ε : ℝ}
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

private theorem s_an28_spinor_norm (a : Bool) {ζ : ℂ} {r : ℝ} (h1 : 1 ≤ r) (hζ : ‖ζ‖ ≤ r)
    (s : SpinIndex) : ‖p1Spinor a ζ s‖ ≤ r := by
  unfold p1Spinor
  split_ifs
  · simpa using h1
  · exact hζ

private theorem s_an28_nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) {r : ℝ} (h1 : 1 ≤ r)
    (hz1 : ‖z.1‖ ≤ r) (hz2 : ‖z.2‖ ≤ r) : ‖nullDir c z‖ ≤ r * r := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  show ‖p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2‖ ≤ r * r
  rw [norm_mul]
  exact mul_le_mul (s_an28_spinor_norm _ h1 hz1 _) (s_an28_spinor_norm _ h1 hz2 _) (norm_nonneg _)
    (by linarith)

private theorem s_an28_nullDir_hh (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  rcases c with ⟨i, j⟩
  cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat]

private theorem s_an28_nullDir_oh (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Other c.1, p1Hat c.2) = z.1 := by
  rcases c with ⟨i, j⟩
  cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat, p1Other]

private theorem s_an28_nullDir_ho (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
  rcases c with ⟨i, j⟩
  cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat, p1Other]

private theorem s_an28_vel_near {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) {t : ℂ}
    (ht : ‖t‖ < T) (hη : ‖γ (hitBase c w) (canonDir F c w) t‖ < R) :
    ‖an28Vel F γ c w t - nullDir c (hitDir w)‖ ≤ 1 / 10 := by
  obtain ⟨_, _, _, _, _, _, _, speed, _, _, near, flowNear, _⟩ := hflow
  have hb : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K := speed c (hitBase c w) (hitDir w) hb hw.2.1 hw.2.2
  set n := nullDir c (hitDir w)
  set k := canonDir F c w
  set u := deriv (γ (hitBase c w) k) t
  have hN : ‖n‖ ≤ 65 / 64 * (65 / 64) :=
    s_an28_nullDir_norm c (hitDir w) (by norm_num) hd1 hd2
  have hkn : ‖k - n‖ ≤ 4 * (1 / 100) * ‖n‖ :=
    s_an28_mulVec_near (F (hitBase c w)) n fun i j => (near _ hb i j).1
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
    s_an28_mulVec_near _ u fun i j => (near _ hη i j).2
  have hv : an28Vel F γ c w t = (F (γ (hitBase c w) k t))⁻¹.mulVec u := rfl
  have e : an28Vel F γ c w t - n =
      ((F (γ (hitBase c w) k t))⁻¹.mulVec u - u) + (u - n) := by rw [hv]; abel
  rw [e]
  have hn0 : 0 ≤ ‖n‖ := norm_nonneg _
  calc ‖((F (γ (hitBase c w) k t))⁻¹.mulVec u - u) + (u - n)‖
      ≤ ‖(F (γ (hitBase c w) k t))⁻¹.mulVec u - u‖ + ‖u - n‖ := norm_add_le _ _
    _ ≤ 1 / 10 := by linarith

private theorem s_an28_ray_conditions (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {δ₁ : ℝ} (hb : ‖hitBase c w‖ < δ₁) (h18 : 18 * δ₁ < R / 5)
    (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) :
    ∀ u ∈ Metric.ball (0 : ℂ) (4 * δ₁), AnalyticAt ℂ (an49Lab F γ c w) u ∧
      ‖γ (hitBase c w) (canonDir F c w) u‖ < R / 5 ∧ an28Amp F γ c w u ≠ 0 ∧
      ‖(an49Lab F γ c w u).1‖ < 5 / 4 ∧ ‖(an49Lab F γ c w u).2‖ < 5 / 4 ∧
      ‖-an28Amp F γ c w u * u‖ < T := by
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
  have hvn := s_an28_vel_near hflow c hw hd1 hd2 htT hηR
  set n := nullDir c (hitDir w) with hn
  have hcomp (p : Index) : ‖an28Vel F γ c w t p - n p‖ ≤ 1 / 10 := by
    have h := norm_le_pi_norm (an28Vel F γ c w t - n) p
    rw [Pi.sub_apply] at h
    exact h.trans hvn
  have ha1 : ‖an28Amp F γ c w t - 1‖ ≤ 1 / 10 := by
    have h := hcomp (p1Hat c.1, p1Hat c.2)
    rw [hn, s_an28_nullDir_hh] at h
    exact h
  have halow : 9 / 10 ≤ ‖an28Amp F γ c w t‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (an28Amp F γ c w t)
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hahigh : ‖an28Amp F γ c w t‖ ≤ 11 / 10 := by
    have h := norm_sub_norm_le (an28Amp F γ c w t) 1
    rw [norm_one] at h
    linarith
  have ha0 : an28Amp F γ c w t ≠ 0 := by
    intro h
    rw [h, norm_zero] at halow
    linarith
  have hapos : 0 < ‖an28Amp F γ c w t‖ := by linarith
  have hq1 : ‖(an49Lab F γ c w t).1‖ < 5 / 4 := by
    have h := hcomp (p1Other c.1, p1Hat c.2)
    rw [hn, s_an28_nullDir_oh] at h
    have h' : ‖an28Vel F γ c w t (p1Other c.1, p1Hat c.2)‖ ≤ ‖w 3‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (an28Vel F γ c w t (p1Other c.1, p1Hat c.2)) (hitDir w).1
      change ‖an28Vel F γ c w t (p1Other c.1, p1Hat c.2)‖ - ‖w 3‖ ≤ _ at h3
      linarith
    change ‖an28Vel F γ c w t (p1Other c.1, p1Hat c.2) / an28Amp F γ c w t‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]
    linarith
  have hq2 : ‖(an49Lab F γ c w t).2‖ < 5 / 4 := by
    have h := hcomp (p1Hat c.1, p1Other c.2)
    rw [hn, s_an28_nullDir_ho] at h
    have h' : ‖an28Vel F γ c w t (p1Hat c.1, p1Other c.2)‖ ≤ ‖w 4‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (an28Vel F γ c w t (p1Hat c.1, p1Other c.2)) (hitDir w).2
      change ‖an28Vel F γ c w t (p1Hat c.1, p1Other c.2)‖ - ‖w 4‖ ≤ _ at h3
      linarith
    change ‖an28Vel F γ c w t (p1Hat c.1, p1Other c.2) / an28Amp F γ c w t‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]
    linarith
  have hback : ‖-an28Amp F γ c w t * t‖ < T := by
    rw [norm_mul, norm_neg]
    have h1 : ‖an28Amp F γ c w t‖ * ‖t‖ ≤ 11 / 10 * (4 * δ₁) :=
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
  have vA (i : Index) : AnalyticAt ℂ (fun s => an28Vel F γ c w s i) t := by
    change AnalyticAt ℂ (fun s => ∑ j, (F (η s))⁻¹ i j * deriv η s j) t
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component (fun s => F (η s)) regularF detF
        i j).fun_mul (current j)
  have aA : AnalyticAt ℂ (an28Amp F γ c w) t := vA (p1Hat c.1, p1Hat c.2)
  have qA : AnalyticAt ℂ (an49Lab F γ c w) t :=
    ((vA (p1Other c.1, p1Hat c.2)).div aA ha0).prod ((vA (p1Hat c.1, p1Other c.2)).div aA ha0)
  exact ⟨qA, hηt, ha0, hq1, hq2, hback⟩

private theorem s_an26_witness_tangentSkyGraph'
    (hwug : T_6_2_an26_witness_uniform_graph)
    (htsgRay : T_6_2_an26_physical_tsg_ray)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} (hbase : IsOpen a.base)
    (hne : a.base.Nonempty) {W : CartanGenerationWitness k}
    (hW : IsCartanGenerationWitness P a W) (hTb : W.Tb = 2)
    (hγ : AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) 3) ×ˢ
        flowDom W.chartRadius W.velocityBound W.timeRadius))
    {K₁ : Set (GenerationParam k)} (hK₁ : IsCompact K₁) (hK₁b : K₁ ⊆ a.base)
    {S : Bool × Bool → Set (Fin 5 → ℂ)} (hS : ∀ c, IsCompact (S c))
    (hSc : ∀ c, S c ⊆ canonChart W.chartRadius c)
    {ι : Type} (e : ι ≃ Bool × Bool)
    (φ₀ : GenerationParam k → ℂ → ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (htrans : ∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) 2,
      IsHitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius e (φ₀ p ε)) :
    ∃ (N' : Set (GenerationParam k)) (V : Bool × Bool → Set (Fin 5 → ℂ)) (δ : ℝ),
      IsOpen N' ∧ K₁ ⊆ N' ∧ (∀ c, IsOpen (V c) ∧ S c ⊆ V c) ∧
      0 < δ ∧ δ ≤ W.timeRadius ∧
      ∀ i : ι, ∃ (Y Z : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ →
          Matrix (Fin 2) (Fin 2) ℂ),
        ∀ p ∈ N', ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ w ∈ V (e i),
          p ∈ a.base ∧ w ∈ canonChart W.chartRadius (e i) ∧
          (∀ t : ℂ, ‖t‖ < δ → (Y (((p, ε), w), t)).det ≠ 0 ∧
            opticalPotential (fun s => (Y (((p, ε), w), s))⁻¹ * Z (((p, ε), w), s)) t = 0) ∧
          ∀ D : Set ℂ, IsOpen D → (∀ u ∈ D, ‖u‖ < δ) →
            DifferentiableOn ℂ (an49Lab (W.frame p ε) (W.geodesic p ε) (e i) w) D →
            (∀ u ∈ D,
              ‖W.geodesic p ε (hitBase (e i) w) (canonDir (W.frame p ε) (e i) w) u‖ <
                W.chartRadius / 5 ∧
              an28Amp (W.frame p ε) (W.geodesic p ε) (e i) w u ≠ 0 ∧
              ‖(an49Lab (W.frame p ε) (W.geodesic p ε) (e i) w u).1‖ < 5 / 4 ∧
              ‖(an49Lab (W.frame p ε) (W.geodesic p ε) (e i) w u).2‖ < 5 / 4 ∧
              ‖-an28Amp (W.frame p ε) (W.geodesic p ε) (e i) w u * u‖ < W.timeRadius) →
            ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
              IsTangentSkyGraph
                (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
                  W.chartRadius (e i) (e j))
                (φ₀ p ε) (hilbertForm (W.metric p ε) (W.frame p ε) e)
                (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius e) i w
                (e i).1 (e i).2
                (W.geodesic p ε (hitBase (e i) w) (canonDir (W.frame p ε) (e i) w))
                (an49Lab (W.frame p ε) (W.geodesic p ε) (e i) w) ef fr D
                (fun u => (Y (((p, ε), w), u))⁻¹ * Z (((p, ε), w), u)) := by
  obtain ⟨N', V, δ, hN', hKN, hV, hδ, hδT, hrest⟩ :=
    hwug hbase hne hW hTb hγ hK₁ hK₁b hS hSc
  refine ⟨N', V, δ, hN', hKN, hV, hδ, hδT, fun i => ?_⟩
  obtain ⟨B, H, Y, Vy, Z, Wz, hcol, hfull, hmain⟩ := hrest (e i)
  refine ⟨Y, Z, fun p hp ε hε w hw => ?_⟩
  obtain ⟨hpb, hwc, ht⟩ := hmain p hp ε hε w hw
  have hε2 : ε ∈ Metric.ball (0 : ℂ) 2 :=
    Metric.closedBall_subset_ball (by norm_num) hε
  have hq : ((p, ε), w) ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ
      canonChart W.chartRadius (e i) := ⟨⟨hpb, hε2⟩, hwc⟩
  obtain ⟨-, hHt, hpair⟩ := hfull _ hq
  have hBc : (B ((p, ε), w)).col (0, 0) = canonDir (W.frame p ε) (e i) w := hcol _ hq
  rw [hBc] at hHt hpair
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius :=
    (hW.2.2.2.2.2 p hpb ε (by rw [hTb]; exact Metric.ball_subset_closedBall hε2)).2.2.2.1
  refine ⟨hpb, hwc, fun t htδ => ⟨(ht t htδ).2.2.1, (ht t htδ).2.2.2.2.2⟩, ?_⟩
  intro D hD hDδ hlab hray
  have hT : 0 < W.timeRadius := lt_of_lt_of_le hδ hδT
  have hM : DifferentiableOn ℂ (fun u => (Y (((p, ε), w), u))⁻¹ * Z (((p, ε), w), u)) D := by
    intro u hu
    have han := (ht u (hDδ u hu)).2.2.2.1
    have hin : AnalyticAt ℂ (fun s : ℂ => (((p, ε), w), s)) u :=
      analyticAt_const.prod analyticAt_id
    refine DifferentiableAt.differentiableWithinAt
      (differentiableAt_pi.mpr fun k' => differentiableAt_pi.mpr fun l => ?_)
    exact (AnalyticAt.comp (g := fun v => ((Y v)⁻¹ * Z v) k' l)
      (f := fun s : ℂ => (((p, ε), w), s)) (han k' l) hin).differentiableAt
  exact htsgRay hflow e (φ₀ p ε) (htrans p hpb ε hε2) i w hwc (fun t => H (((p, ε), w), t)) hHt
    W.timeRadius hT le_rfl (fun t => Y (((p, ε), w), t)) (fun t => Vy (((p, ε), w), t))
    (fun t => Z (((p, ε), w), t)) (fun t => Wz (((p, ε), w), t)) hpair D hD
    (fun u hu => lt_of_lt_of_le (hDδ u hu) hδT) hlab
    (fun u hu => (ht u (hDδ u hu)).2.2.1) hM (fun u hu => (ht u (hDδ u hu)).2.2.2.2.1) hray

theorem S_6_2_an49_witness_disc_v1
    (hwug : T_6_2_an26_witness_uniform_graph)
    (htsgRay : T_6_2_an26_physical_tsg_ray)
    (est : T_4_2_hit_estimates) :
    T_6_2_an49_witness_disc := by
  intro k P a hbase hne W hW hTb hγ K₁ hK₁ hK₁b S hS hSc ι e φ₀ htrans
  obtain ⟨N', V, δ, hN', hKN, hV, hδ, hδT, hrest⟩ :=
    s_an26_witness_tangentSkyGraph' hwug htsgRay hbase hne hW hTb hγ hK₁ hK₁b hS hSc e φ₀ htrans
  refine ⟨N', V, δ, hN', hKN, hV, hδ, hδT, fun i => ?_⟩
  obtain ⟨Y, Z, hmain⟩ := hrest i
  refine ⟨Y, Z, fun p hp ε hε w hw => ?_⟩
  obtain ⟨hpb, hwc, hpot, hTSG⟩ := hmain p hp ε hε w hw
  refine ⟨hpb, hwc, hpot, fun δ₁ h4 h18 hb hd1 hd2 => ?_⟩
  have hε2 : ε ∈ Metric.closedBall (0 : ℂ) W.Tb := by
    rw [hTb]
    exact Metric.closedBall_subset_closedBall (by norm_num) hε
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius := (hW.2.2.2.2.2 p hpb ε hε2).2.2.2.1
  have hball := s_an28_ray_conditions est hflow (e i) hwc hb h18 hd1 hd2
  exact hTSG _ Metric.isOpen_ball
    (fun u hu => lt_of_lt_of_le (mem_ball_zero_iff.mp hu) h4)
    (fun u hu => (hball u hu).1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hball u hu).2)

end ProjectiveTwistorEinsteinGerms.Cards
