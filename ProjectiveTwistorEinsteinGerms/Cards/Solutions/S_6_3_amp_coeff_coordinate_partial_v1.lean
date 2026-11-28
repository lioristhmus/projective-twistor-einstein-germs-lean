module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amp_coeff_coordinate_partial

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology

theorem S_6_3_amp_coeff_coordinate_partial_v1.amplitudeCoeff_congr_germ (k : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : ampTaylorCoeff f k = ampTaylorCoeff g k := by
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

theorem S_6_3_amp_coeff_coordinate_partial_v1.analyticAt_spatial_slice {f : ℂ × Point → ℂ} {ε : ℂ} {x : Point}
    (h : AnalyticAt ℂ f (ε, x)) : AnalyticAt ℂ (fun y => f (ε, y)) x := by
  have hline : AnalyticAt ℂ (fun y : Point => (ε, y)) x :=
    analyticAt_const.prod analyticAt_id
  exact AnalyticAt.comp_of_eq (g := f) (f := fun y => (ε, y)) h hline rfl

theorem S_6_3_amp_coeff_coordinate_partial_v1.main (hc : T_6_amp_coeff_spatial_deriv)
    (f : ℂ × Point → ℂ) {U : Set Point} {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r ×ˢ U))
    (k : ℕ) (i : Index) {x : Point} (hx : x ∈ U) :
    coordPartial i (fun y => ampTaylorCoeff (fun ε => f (ε, y)) k) x =
      ampTaylorCoeff (fun ε => coordinatePartial i f (ε, x)) k := by
  have h := hc Point U r f hU hr hf
  rw [ActualSpinTaylor.coordPartial_eq_fderiv _ x (h.1 k x hx).differentiableAt i]
  have he := h.2 k 1 x hx (fun _ => Pi.single i (1 : ℂ))
  simp only [iteratedFDeriv_one_apply] at he
  refine he.trans (amplitudeCoeff_congr_germ k ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε hε
  exact (ActualSpinTaylor.coordPartial_eq_fderiv _ x
    (analyticAt_spatial_slice (hf (ε, x) ⟨hε, hx⟩)).differentiableAt i).symm

theorem S_6_3_amp_coeff_coordinate_partial_v1 (h₁ : T_6_amp_coeff_spatial_deriv) :
    T_6_3_amp_coeff_coordinate_partial := by
  unfold T_6_3_amp_coeff_coordinate_partial
  exact S_6_3_amp_coeff_coordinate_partial_v1.main h₁

end ProjectiveTwistorEinsteinGerms.Cards
