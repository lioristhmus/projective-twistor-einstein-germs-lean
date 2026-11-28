module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_moser_forward_jets_of_constructed_endpoints
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_prescribed_moser_eq_actual_forward
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter

open scoped Topology

private theorem chartNearMarkedSky {D : GenerationDomains} (d : HasCommonSkyBuffer D)
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) : D.chart i ∈ 𝓝 z := by
  obtain ⟨_,hD,_,opened,⟨δ,hδ,sub⟩,_⟩ := d
  obtain ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ := hz
  exact (opened i).mem_nhds (sub i
    ⟨by simpa [hz0] using hδ,by simpa [hz1] using hδ,by simpa [hz3] using hδ,hz2.trans_lt hD,hz4.trans_lt hD⟩)

/-- The two stored tuples need only obey the prescribed equation. Their
unrecorded flows need no amplitude regularity. Uniqueness identifies their
physical endpoints with the actual trajectories before taking any jet. -/
private theorem storedMoserForwardJets_of_constructedEndpoints (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (storedPrescribedMoser_eq_actualForward : T_6_3_stored_prescribed_moser_eq_actual_forward)
    (N : ℕ) (P : GenerationPresentation) (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z)
    (g h : ℂ → MetricField) (F G : ℂ → Point → Matrix Index Index ℂ)
    (D E : GenerationDomains) (bufD : HasCommonSkyBuffer D) (bufE : HasCommonSkyBuffer E)
    (Y Z : ℂ → StoredRayTuple ℂ)
    (prescribed : ∀ᶠ ε in 𝓝 (0:ℂ),
      IsPrescribedMoser P (hilbertForm (g ε) (F ε) P.physicalChart) D (Y ε) ∧
      IsPrescribedMoser P (hilbertForm (h ε) (G ε) P.physicalChart) E (Z ε))
    (Φ Ψ : ℂ × P9Pt → C(Segment,P9Pt)) (m n : ℂ × P9Pt → ℂ)
    (paths : ∀ᶠ q in 𝓝 ((0:ℂ),z), ActualMoserPathData P i g F q (Φ q) (m q) ∧
      ActualMoserPathData P i h G q (Ψ q) (n q))
    (ends : ∀ᶠ x in 𝓝 z, jetTruncVec N (fun ε => P.toPhysical i (Φ (ε,x) moserFinalTime)) =
      jetTruncVec N (fun ε => P.toPhysical i (Ψ (ε,x) moserFinalTime))) :
    ∀ᶠ x in 𝓝 z, jetTruncVec N (fun ε => storedMoser (Y ε) i false x) =
      jetTruncVec N (fun ε => storedMoser (Z ε) i false x) := by
  obtain ⟨r,hr,box⟩ := Metric.eventually_nhds_iff.mp paths
  filter_upwards [ends,chartNearMarkedSky bufD i z hz,chartNearMarkedSky bufE i z hz,
    Metric.ball_mem_nhds z hr] with x eq hx hx' near
  have slice : ∀ᶠ ε in 𝓝 (0:ℂ), ActualMoserPathData P i g F (ε,x) (Φ (ε,x)) (m (ε,x)) ∧
      ActualMoserPathData P i h G (ε,x) (Ψ (ε,x)) (n (ε,x)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with ε he
    apply box
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨he,near⟩
  funext j
  have heq := congrFun eq j
  change jetTrunc N (fun ε => storedMoser (Y ε) i false x j) =
    jetTrunc N (fun ε => storedMoser (Z ε) i false x j)
  refine (jetTrunc_congr_germ N ?_).trans (heq.trans (jetTrunc_congr_germ N ?_).symm)
  · filter_upwards [prescribed,slice] with ε p s
    exact congrFun (storedPrescribedMoser_eq_actualForward P i g F (ε,x) _ _ s.1
      _ D (Y ε) p.1 hx rfl) j
  · filter_upwards [prescribed,slice] with ε p s
    exact congrFun (storedPrescribedMoser_eq_actualForward P i h G (ε,x) _ _ s.2
      _ E (Z ε) p.2 hx' rfl) j

/-- The card `T_6_3_stored_moser_forward_jets_of_constructed_endpoints`. -/
theorem S_6_3_stored_moser_forward_jets_of_constructed_endpoints_v1
    (card_h1 : T_6_3_jet_trunc_congr_germ)
    (card_h2 : T_6_3_stored_prescribed_moser_eq_actual_forward) :
    T_6_3_stored_moser_forward_jets_of_constructed_endpoints := by
  unfold T_6_3_stored_moser_forward_jets_of_constructed_endpoints
  intro N P i z hz g h F G D E bufD bufE Y Z prescribed Φ Ψ m n paths ends
  exact @storedMoserForwardJets_of_constructedEndpoints card_h1 card_h2 N P i z hz g h F G D E bufD bufE Y Z prescribed Φ Ψ m n paths ends

end ProjectiveTwistorEinsteinGerms.Cards
