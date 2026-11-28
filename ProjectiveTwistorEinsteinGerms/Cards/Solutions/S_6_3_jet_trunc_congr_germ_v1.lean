module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)

open scoped Topology

private theorem amplitudeCoeff_congr_germ (k : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : ampTaylorCoeff f k = ampTaylorCoeff g k := by
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

private theorem jetTrunc_congr_germ (N : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [amplitudeCoeff_congr_germ k h]

/-- The card `T_6_3_jet_trunc_congr_germ`. -/
theorem S_6_3_jet_trunc_congr_germ_v1 :
    T_6_3_jet_trunc_congr_germ := by
  unfold T_6_3_jet_trunc_congr_germ
  intro N f g h
  exact @jetTrunc_congr_germ N f g h

end ProjectiveTwistorEinsteinGerms.Cards
