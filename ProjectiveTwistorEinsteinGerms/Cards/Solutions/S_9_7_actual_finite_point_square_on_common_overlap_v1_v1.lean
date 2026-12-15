module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_finite_point_square_on_common_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_finite_overlap_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_rehit_point_square_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

private theorem specialize_zero_amplitude {z : P9Pt} {P : ℂ × P9Pt → Prop}
    (h : ∀ᶠ a in 𝓝 ((0 : ℂ), z), P a) :
    ∀ᶠ y in 𝓝 z, P (0, y) := by
  have hC : ContinuousAt (fun y : P9Pt => ((0 : ℂ), y)) z :=
    continuousAt_const.prodMk continuousAt_id
  exact hC.tendsto.eventually h

private theorem specialize_small_amplitude {z : P9Pt} {P : ℂ × P9Pt → Prop}
    (h : ∀ᶠ a in 𝓝 ((0 : ℂ), z), P a) :
    ∀ᶠ y in 𝓝 z, ∀ᶠ ε in 𝓝 (0 : ℂ), P (ε, y) := by
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp h
  have hSmall : ∀ᶠ y in 𝓝 z, y ∈ Metric.ball z r := Metric.ball_mem_nhds z hr
  filter_upwards [hSmall] with y hy
  have hTime : ∀ᶠ a : ℂ in 𝓝 0, a ∈ Metric.ball 0 r := Metric.ball_mem_nhds 0 hr
  filter_upwards [hTime] with ε he
  exact hBall (y := (ε, y)) (by rw [Prod.dist_eq]; exact max_lt he hy)

theorem S_9_7_actual_finite_point_square_on_common_overlap_v1_v1
    (hParent : T_9_7_stored_finite_overlap_moving_parent_v1)
    (hSquare : T_9_7_actual_rehit_point_square_v1) :
    T_9_7_actual_finite_point_square_on_common_overlap_v1 := by
  intro N P Λ C D L A Q Y S i j z R raw H Z φ w z' v
    hTransport hD hReg hStored hCore hOpen hOverlap hPhys hFlat hφ hRaw hRaw0 hi hi0 hj hj0 hZ hZ0 hBack
  obtain ⟨hI, hFixed, hMoved⟩ :=
    hParent P D Y R S i j z (Z i) hD hReg hStored hCore hPhys hFlat hφ hZ hZ0
  let pair := fun (f : ℂ × P9Pt → P9Pt) (a : ℂ × P9Pt) => (a.1, f a)
  let left := H j ∘ pair raw
  let right := φ ∘ pair (H i)
  have hPairR : pair raw (0, z) = (0, z') := Prod.ext rfl hRaw0
  have hPairH : pair (H i) (0, z) = (0, w) := Prod.ext rfl hi0
  have hLeft0 : left (0, z) = v := (congrArg (H j) hPairR).trans hj0
  have hLeft : AnalyticAt ℂ left (0, z) := by
    have h : AnalyticAt ℂ (H j) (pair raw (0, z)) := by rwa [hPairR]
    exact h.comp (analyticAt_fst.prod hRaw)
  have hRight : AnalyticAt ℂ right (0, z) := by
    have h : AnalyticAt ℂ φ (pair (H i) (0, z)) := by rwa [hPairH]
    exact h.comp (analyticAt_fst.prod hi)
  have hEvalI :
      AnalyticAt ℂ (moserAtAmplitude Y j true) (pair left (0, z)) := by
    rw [show pair left (0, z) = (0, v) from Prod.ext rfl hLeft0]
    exact hI
  have hINear : ∀ᶠ p in 𝓝 ((0 : ℂ), z),
      AnalyticAt ℂ (moserAtAmplitude Y j true) (pair left p) :=
    (analyticAt_fst.prod hLeft).continuousAt.eventually hEvalI.eventually_analyticAt
  have hU : ∀ᶠ y in 𝓝 z, y ∈ C.overlap i j := hOpen.mem_nhds hOverlap
  refine ⟨hFixed, ?_⟩
  filter_upwards [hU, specialize_small_amplitude hMoved, specialize_zero_amplitude hINear,
    specialize_zero_amplitude hLeft.eventually_analyticAt,
    specialize_zero_amplitude hRight.eventually_analyticAt] with y hy hM hIy hLy hRy
  have hSmall : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsLaunchChartNormalization P D (Y ε) (R ε) (S ε) ∧
      Z i (ε, y) ∈ (S ε).2.1 i j ∧ H i (ε, y) = storedMoser (Y ε) i false (Z i (ε, y)) := by
    filter_upwards [hStored, hM, hBack y hy] with ε he hm hb
    exact ⟨he.2.1, hm.1, hb⟩
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, y)) 0 := analyticAt_id.prod analyticAt_const
  exact hSquare N P Λ C D L A Q Y S i j y hTransport hy hSmall
    (hLy.comp (f := fun ε : ℂ => (ε, y)) hLine) (hRy.comp (f := fun ε : ℂ => (ε, y)) hLine) hIy

end ProjectiveTwistorEinsteinGerms.Cards

end
