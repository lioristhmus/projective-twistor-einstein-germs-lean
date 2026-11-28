module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_finset_sum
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

/-- Amplitude truncation of a finite sum of analytic scalar functions. -/
private theorem jetTrunc_finset_sum (hRing : T_6_jet_trunc_ring_hom)
    (N : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    jetTrunc N (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, jetTrunc N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using
      (hRing N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, AnalyticAt ℂ (f i) 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := (hRing N (f a) (fun ε => ∑ i ∈ s, f i ε)
      (hf a (Finset.mem_insert_self a s)) (s.analyticAt_fun_sum hs)).1
    simp only [Finset.sum_insert ha]
    rw [hadd, ih hs]

/-- The card `T_6_3_jet_trunc_finset_sum`. -/
theorem S_6_3_jet_trunc_finset_sum_v1
    (h1 : T_6_jet_trunc_ring_hom) :
    T_6_3_jet_trunc_finset_sum := by
  unfold T_6_3_jet_trunc_finset_sum
  intro N ι s f hf
  exact @jetTrunc_finset_sum h1 N ι s f hf

end ProjectiveTwistorEinsteinGerms.Cards
