module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_stored_interchart_multiplier_jets_of_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_interchart_multiplier_jets_of_contact_germs
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- Read both overlap multiplier entries of the actual finite output from
the matching normalized point germs and the two contact pullback laws. -/
private theorem finiteStoredInterchartMultiplierJets_of_contact (storedInterchartMultiplierJets_of_contactGerms : T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_stored_interchart_multiplier_jets_of_contact_germs)
    (ringJet : T_6_jet_trunc_ring_hom) (invJet : T_6_jet_trunc_inv)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (N : ℕ)
    (D E : GenerationDomains) (Y Z : ℂ → StoredRayTuple ℂ)
    (X : StoredRayTuple (JetAlgebra N)) (i j : K5Chart) (z : P9Pt)
    (finite : StoredInterchartMultiplierRead D Y i j z) (cartan : StoredInterchartMultiplierRead E Z i j z)
    (read : ∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x))
    (contact : ∀ q : Fin 5, X (.contact i j q) =ᶠ[𝓝 z] fun x =>
      jetTrunc N (fun ε => Z ε (.contact i j q) x)) :
    ∀ inv : Bool, X (.multiplier i j inv) =ᶠ[𝓝 z] fun x =>
      jetTrunc N (fun ε => Z ε (.multiplier i j inv) x) := by
  have hor : ContinuousAt (fun w : P9Pt => ((0 : ℂ),w)) z := continuousAt_const.prodMk continuousAt_id
  have eqs : ∀ᶠ w in 𝓝 z,
      jetTruncVec N (fun ε => storedPoint (Y ε) i j w) = jetTruncVec N (fun ε => storedPoint (Z ε) i j w) := by
    filter_upwards [hor.tendsto.eventually finite.2,eventually_all.mpr contact] with w hf h
    funext q
    exact (read (.contact i j q) w (hf.1 q)).symm.trans (h q)
  intro inv
  filter_upwards [hor.tendsto.eventually finite.1.eventually_analyticAt,
    hor.tendsto.eventually cartan.1.eventually_analyticAt,eqs.eventually_nhds,
    hor.tendsto.eventually finite.2.eventually_nhds,hor.tendsto.eventually cartan.2.eventually_nhds]
      with w af ac eq h k
  have vert : ContinuousAt (fun ε : ℂ => (ε,w)) 0 := continuousAt_id.prodMk continuousAt_const
  have comparison := storedInterchartMultiplierJets_of_contactGerms ringJet invJet commute reads basic
    N Y Z i j w af ac eq ((vert.tendsto.eventually h).mono fun _ l => l.2.2)
    ((vert.tendsto.eventually k).mono fun _ l => l.2.2) inv
  exact (read (.multiplier i j inv) w (h.self_of_nhds.2.1 inv)).trans comparison

/-- The card `T_6_3_finite_stored_interchart_multiplier_jets_of_contact`. -/
theorem S_6_3_finite_stored_interchart_multiplier_jets_of_contact_v1
    (h1 : T_6_3_stored_interchart_multiplier_jets_of_contact_germs)
    (h2 : T_6_jet_trunc_ring_hom)
    (h3 : T_6_jet_trunc_inv)
    (h4 : T_6_amp_coeff_spatial_deriv)
    (h5 : T_6_jet_coeff_trunc_formula)
    (h6 : T_5_jet_coeff_basic) :
    T_6_3_finite_stored_interchart_multiplier_jets_of_contact := by
  unfold T_6_3_finite_stored_interchart_multiplier_jets_of_contact
  intro N D E Y Z X i j z finite cartan read contact
  exact @finiteStoredInterchartMultiplierJets_of_contact (fun _ _ _ _ _ => h1) h2 h3 h4 h5 h6 N D E Y Z X i j z finite cartan read contact

end ProjectiveTwistorEinsteinGerms.Cards
