module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_evaluated_graph_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_evaluated_graph_joint_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_four_point_angle_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_finite_read_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_four_evaluation_laws_of_normalizer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_graph_laws_around_retained_angle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_evaluation_and_graph_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

/-- Group 3 (evaluation and evaluated graph) of the slice hypothesis of Theorem 6.3, on
the successor normalizations, from the pre-evaluation graph germs. -/
private theorem launchEvaluatedGraphSlices (evaluatedGraphJointGerm : T_6_jet_multivariate_comp_vec → T_6_3_evaluated_graph_joint_germ) (fourPointAngleBound : T_6_3_four_point_angle_bound) (launchFiniteReadGerm : T_6_3_launch_finite_read_germ) (launchFourEvaluationLawsOfNormalizer : T_6_3_launch_four_evaluation_laws_of_normalizer) (launchGraphLawsAroundRetainedAngle : T_6_3_launch_graph_laws_around_retained_angle) (storedEvaluationAndGraphJets : T_6_jet_multivariate_comp_vec → T_6_jet_trunc_residue → T_6_3_stored_evaluation_and_graph_jets) (comp : T_6_jet_multivariate_comp_vec)
    (residue : T_6_jet_trunc_residue) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k}
    {F : FiniteGenerationNormalization k} {B : AnalyticGenerationNormalization k}
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (pre : ∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graphBeforeEvaluation i) →
      F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y)) :
    (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) ∧
    ∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
      F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y) := by
  obtain ⟨dF,_,L,A,Q,Y,witness⟩ := hF.2.2 N p hp.1
  dsimp only at witness
  obtain ⟨_,_,_,_,cF,rF,sF,_,readF⟩ := witness
  let physical := generationPhysicalRay P (a.label p) L A
  have fcharts : ∀ᶠ ε in 𝓝 (0:ℂ),
      IsLaunchChartNormalization P (F.domain N p) (Y ε) (physical ε) (Q ε) :=
    sF.mono fun _ h => h.2.1
  let baseF : Set (GenerationParam 0) := Set.univ
  let liftF := fun (_ : GenerationParam 0) => Y
  have lf := launchFourEvaluationLawsOfNormalizer baseF 0 (Set.mem_univ _) 0 le_rfl P (F.domain N p)
    liftF physical Q dF rF cF fcharts
  obtain ⟨_,dB,tc,_,_,rB,_,_,storage⟩ := hB
  have pos : 0 < B.Tc := lt_trans zero_lt_one tc
  have cb := (storage p hp.2 0 (Metric.mem_closedBall_self pos.le)).2.2.2.2.2.2.1
  have bcharts : ∀ᶠ ε in 𝓝 (0:ℂ),
      IsLaunchChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) pos] with ε he
    exact (storage p hp.2 ε (Metric.ball_subset_closedBall he)).2.2.1
  have lc := launchFourEvaluationLawsOfNormalizer B.nearby p hp.2 B.Tc pos.le P B.D B.Y
    (W.ray p) (B.ray p) dB rB cb bcharts
  have fr := launchFiniteReadGerm hF N p hp.1 dF Y readF
  have raw (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1) :
      ∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), jetTrunc N (fun ε => Y ε (.graphBeforeEvaluation i) z) =
      jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) z) := by
    have hx : ((0:MPt),q) ∈ StoredSkyCore (.graphBeforeEvaluation i) := ⟨rfl,hq⟩
    exact (fr _ _ hx).symm.trans (pre i _ hx)
  have four (j : Fin 4) : ∀ᶠ x in 𝓝 (0:MPt),
      jetTrunc N (fun s => preEvalGraph Y (false,false) (fourPointDirection j) (s,x)) =
      jetTrunc N (fun s => preEvalGraph (B.Y p) (false,false) (fourPointDirection j) (s,x)) := by
    have ins : ContinuousAt (fun x : MPt => (x,fourPointDirection j)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact ins.tendsto.eventually (raw (false,false) _ (fourPointAngleBound j))
  obtain ⟨fw,bw,_⟩ := storedEvaluationAndGraphJets comp residue N Y (B.Y p) lf lc four (false,false)
    (fourPointDirection 0) (fourPointAngleBound 0) (four 0)
  refine ⟨?_,?_⟩
  · intro inv j x hx
    change x = 0 at hx
    subst x
    apply (fr (.evaluation inv j) 0 rfl).trans
    cases inv
    · exact fw.mono fun x hx => congrFun hx j
    · exact bw.mono fun x hx => congrFun hx j
  · intro i x hx
    rcases x with ⟨x,q⟩
    obtain ⟨rfl,hq⟩ := hx
    have f0 := launchGraphLawsAroundRetainedAngle baseF 0 (Set.mem_univ _) 0 le_rfl P (F.domain N p)
      liftF physical Q (hF.2.2 N p hp.1).1 rF fcharts i q hq
    have c0 := launchGraphLawsAroundRetainedAngle B.nearby p hp.2 B.Tc pos.le P B.D B.Y
      (W.ray p) (B.ray p) dB rB bcharts i q hq
    exact (fr (.graph i) (0,q) ⟨rfl,hq⟩).trans (evaluatedGraphJointGerm comp N Y (B.Y p) i q
      (lf.evalAnalytic true) (lc.evalAnalytic true) lf.inverseOrigin bw f0.1 c0.1 (raw i q hq) f0.2 c0.2)

/-- The card `T_6_3_launch_evaluated_graph_slices`. -/
theorem S_6_3_launch_evaluated_graph_slices_v1
    (h1 : T_6_3_evaluated_graph_joint_germ)
    (h2 : T_6_3_four_point_angle_bound)
    (h3 : T_6_3_launch_finite_read_germ)
    (h4 : T_6_3_launch_four_evaluation_laws_of_normalizer)
    (h5 : T_6_3_launch_graph_laws_around_retained_angle)
    (h6 : T_6_3_stored_evaluation_and_graph_jets)
    (h7 : T_6_jet_multivariate_comp_vec)
    (h8 : T_6_jet_trunc_residue) :
    T_6_3_launch_evaluated_graph_slices := by
  unfold T_6_3_launch_evaluated_graph_slices
  intro k P a E W F B hF hB N p hp pre
  exact @launchEvaluatedGraphSlices (fun _ => h1) h2 h3 h4 h5 (fun _ _ => h6) h7 h8 k P a E W F B hF hB N p hp pre

end ProjectiveTwistorEinsteinGerms.Cards
