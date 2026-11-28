module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_reciprocal_mul_from_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology BigOperators

private theorem jetTrunc_reciprocal_mul_from_germ (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (invJet : T_6_jet_trunc_inv)
    (N : ℕ) (f g : ℂ → ℂ) (af : AnalyticAt ℂ f 0)
    (units : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε * g ε = 1) :
    jetTrunc N g * jetTrunc N f = 1 := by
  have hne (ε : ℂ) (h : f ε * g ε = 1) : f ε ≠ 0 :=
    fun hz => zero_ne_one (by simpa only [hz,zero_mul] using h)
  have heq : g =ᶠ[𝓝 (0 : ℂ)] fun ε => (f ε)⁻¹ := by
    filter_upwards [units] with ε h
    apply mul_left_cancel₀ (hne ε h)
    rw [h,mul_inv_cancel₀ (hne ε h)]
  rw [jetTrunc_congr_germ N heq]
  exact invJet N f af (hne 0 units.self_of_nhds)

/-- The card `T_6_3_jet_trunc_reciprocal_mul_from_germ`. -/
theorem S_6_3_jet_trunc_reciprocal_mul_from_germ_v1
    (h1 : T_6_3_jet_trunc_congr_germ)
    (h2 : T_6_jet_trunc_inv) :
    T_6_3_jet_trunc_reciprocal_mul_from_germ := by
  unfold T_6_3_jet_trunc_reciprocal_mul_from_germ
  intro N f g af units
  exact @jetTrunc_reciprocal_mul_from_germ h1 h2 N f g af units

end ProjectiveTwistorEinsteinGerms.Cards
