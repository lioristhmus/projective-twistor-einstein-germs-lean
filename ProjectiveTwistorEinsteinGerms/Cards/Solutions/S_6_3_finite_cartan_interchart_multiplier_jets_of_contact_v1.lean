module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_interchart_multiplier_jets_of_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_stored_interchart_multiplier_read
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_stored_interchart_multiplier_jets_of_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_transition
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

/-- The contact transition comparison on the selected finite and Cartan
overlaps determines both stored interchart multipliers on the same germs. -/
private theorem finiteCartanInterchartMultiplierJets_of_contact (actualStoredInterchartMultiplierRead : T_4_2_hilbert_transition → T_6_3_actual_stored_interchart_multiplier_read) (finiteStoredInterchartMultiplierJets_of_contact : T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_finite_stored_interchart_multiplier_jets_of_contact)
    (hilbert : T_4_2_hilbert_transition)
    (ringJet : T_6_jet_trunc_ring_hom) (invJet : T_6_jet_trunc_inv)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic)
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k}
    (p : GenerationParam k) (hp : p ∈ a.base) (hW : IsCartanGenerationWitness P a W)
    (B : AnalyticGenerationNormalization k) (hB : IsLaunchAnalyticNormalization P a W B)
    (nearby : p ∈ B.nearby)
    (D : GenerationDomains) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ)
    (dom : HasCommonSkyBuffer D) (transport : IsLaunchFiniteMetricTransport N P (a.label p) D L A)
    (regularity : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (X : StoredRayTuple (JetAlgebra N))
    (read : ∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x))
    (i j : K5Chart) (z : P9Pt) :
    let physical := generationPhysicalRay P (a.label p) L A
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (physical ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (physical ε) (S ε) ∧ IsStoredRayGeometry D (Y ε) (S ε)) →
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), u.2 ∈ (S u.1).2.1 i j ∧
      u.2 ∈ bufferedConjugatedOverlap D (Y u.1) (physical u.1) i j) →
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), u.2 ∈ (B.ray p u.1).2.1 i j ∧
      u.2 ∈ bufferedConjugatedOverlap B.D (B.Y p u.1) (W.ray p u.1) i j) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => (physical u.1).2.2.1 i j u.2)
      (0,storedMoser (Y 0) i false z) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => (W.ray p u.1).2.2.1 i j u.2)
      (0,storedMoser (B.Y p 0) i false z) →
    (∀ q : Fin 5, X (.contact i j q) =ᶠ[𝓝 z] fun w => jetTrunc N (fun ε => B.Y p ε (.contact i j q) w)) →
    ∀ inv : Bool, X (.multiplier i j inv) =ᶠ[𝓝 z] fun w =>
      jetTrunc N (fun ε => B.Y p ε (.multiplier i j inv) w) := by
  intro physical normF nearF nearC hitF hitC sameContact
  let labelAt := fun ε : ℂ => ε * a.label p
  have flowF := transport.1.mono fun _ h => And.intro h.1 h.2.2
  have finite : StoredInterchartMultiplierRead D Y i j z :=
    actualStoredInterchartMultiplierRead hilbert (Set.univ : Set (GenerationParam 0)) 0 (Set.mem_univ _) 0
      le_rfl P labelAt D (fun _ => Y) S L.metric A.frame A.geodesic A.parallelTractor A.ambientRadius
      A.chartRadius A.velocityBound A.timeRadius dom regularity flowF normF i j z nearF hitF
  obtain ⟨_,buffer,hTc,hTb,_,reg,_,_,norm⟩ := hB
  have radius : 0 < B.Tc := zero_lt_one.trans hTc
  have amp : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall 0 B.Tc := closedBall_mem_nhds _ radius
  let physicalC := fun ε => generationRayTupleWithFrame P (labelAt ε) (W.metric p ε) (W.frame p ε)
    (W.geodesic p ε) (W.parallelTractor p ε) W.chartRadius W.timeRadius
  have actual (ε : ℂ) (hε : ε ∈ closedBall (0 : ℂ) B.Tc) :=
    hW.2.2.2.2.2 p hp ε (closedBall_subset_closedBall hTb.le hε)
  have ray : ∀ᶠ ε in 𝓝 (0 : ℂ), W.ray p ε = physicalC ε :=
    amp.mono fun ε hε => (actual ε hε).2.2.2.2.2.2.1
  have flowC := amp.mono fun ε hε => And.intro (actual ε hε).2.2.2.1 (actual ε hε).2.2.2.2.2.1
  have normC : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (physicalC ε)) B.D (B.Y p ε) ∧
      IsLaunchChartNormalization P B.D (B.Y p ε) (physicalC ε) (B.ray p ε) ∧
      IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) := by
    filter_upwards [amp,ray] with ε b eq
    have n := norm p nearby ε b
    rw [eq] at n
    exact ⟨n.2.1,n.2.2.1,n.2.2.2.2.1⟩
  have nearCartan : ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), u.2 ∈ (B.ray p u.1).2.1 i j ∧
      u.2 ∈ bufferedConjugatedOverlap B.D (B.Y p u.1) (physicalC u.1) i j := by
    filter_upwards [nearC,continuous_fst.continuousAt.tendsto.eventually ray] with u h eq
    simpa only [eq] using h
  have hitCartan : AnalyticAt ℂ (fun u : ℂ × P9Pt => (physicalC u.1).2.2.1 i j u.2)
      (0,storedMoser (B.Y p 0) i false z) :=
    hitC.congr ((continuous_fst.continuousAt.tendsto.eventually ray).mono fun u h =>
      congrArg (fun S : RayTuple K5Chart => S.2.2.1 i j u.2) h)
  have cartan : StoredInterchartMultiplierRead B.D (B.Y p) i j z :=
    actualStoredInterchartMultiplierRead hilbert B.nearby p nearby B.Tc radius.le P labelAt B.D B.Y
      (B.ray p) (W.metric p) (W.frame p) (W.geodesic p) (W.parallelTractor p) W.radius
      W.chartRadius W.velocityBound W.timeRadius buffer reg flowC normC i j z nearCartan hitCartan
  exact finiteStoredInterchartMultiplierJets_of_contact ringJet invJet commute reads basic N D B.D
    Y (B.Y p) X i j z finite cartan read sameContact

/-- The card `T_6_3_finite_cartan_interchart_multiplier_jets_of_contact`. -/
theorem S_6_3_finite_cartan_interchart_multiplier_jets_of_contact_v1
    (h1 : T_6_3_actual_stored_interchart_multiplier_read)
    (h2 : T_6_3_finite_stored_interchart_multiplier_jets_of_contact)
    (h3 : T_4_2_hilbert_transition)
    (h4 : T_6_jet_trunc_ring_hom)
    (h5 : T_6_jet_trunc_inv)
    (h6 : T_6_amp_coeff_spatial_deriv)
    (h7 : T_6_jet_coeff_trunc_formula)
    (h8 : T_5_jet_coeff_basic) :
    T_6_3_finite_cartan_interchart_multiplier_jets_of_contact := by
  unfold T_6_3_finite_cartan_interchart_multiplier_jets_of_contact
  intro k N P a W p hp hW B hB nearby D L A S Y dom transport regularity X read i j z
  exact @finiteCartanInterchartMultiplierJets_of_contact (fun _ => h1) (fun _ _ _ _ _ => h2) h3 h4 h5 h6 h7 h8 k N P a W p hp hW B hB nearby D L A S Y dom transport regularity X read i j z

end ProjectiveTwistorEinsteinGerms.Cards
