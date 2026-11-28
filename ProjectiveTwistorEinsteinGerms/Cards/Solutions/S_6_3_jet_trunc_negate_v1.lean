module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_negate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter

open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)

open GenericAnalyticGeodesic (inverseField)

open scoped Topology

private theorem jetTrunc_subtract (hRing : T_6_jet_trunc_ring_hom) (N : ℕ)
    (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g := by
  have he := (hRing N (fun ε => f ε - g ε) g (hf.sub hg) hg).1
  have eqn : (fun ε => f ε - g ε + g ε) = f := funext fun ε => sub_add_cancel _ _
  rw [eqn] at he
  exact eq_sub_iff_add_eq.mpr he.symm

/-- Truncation preserves an additive inverse for an analytic scalar family. -/
private theorem jetTrunc_negate (hRing : T_6_jet_trunc_ring_hom) (N : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    jetTrunc N (fun ε => -f ε) = -jetTrunc N f := by
  have zero := (hRing N f f hf hf).2.2 0
  simpa only [zero_sub, zero, map_zero] using
    jetTrunc_subtract hRing N (fun _ => 0) f analyticAt_const hf

/-- The card `T_6_3_jet_trunc_negate`. -/
theorem S_6_3_jet_trunc_negate_v1
    (h1 : T_6_jet_trunc_ring_hom) :
    T_6_3_jet_trunc_negate := by
  unfold T_6_3_jet_trunc_negate
  intro N f hf
  exact @jetTrunc_negate h1 N f hf

end ProjectiveTwistorEinsteinGerms.Cards
