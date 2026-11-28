module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_optical_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp3_launch_optical_inv_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_launch_optical_slices_rays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_fundamental_eq_on_same_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_potential_constant_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_optical_hit_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_column
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_hessian_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_optical_fundamental
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_clocked_optical_fundamental_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_native_hessian_along_rays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_heavy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_ray_jet_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_moser_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_contact_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_graph_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_hit_time_group
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- `.optical i j inv m n` (both orientations) from the ray statement and the groups. -/
private theorem tz_opticalGroupSlices_rays (tp3_launchOpticalInvSlices : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter in open scoped Topology in ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (T_6_jet_trunc_matrix_inv) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (m : Fin 2), ∀ (n : Fin 2), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.optical i j true m n)) → (∀ a b, F.X N p (.optical i j false a b) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false a b) y)) → F.X N p (.optical i j true m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j true m n) y))) (tp4_launchOpticalSlices_rays : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter in open scoped Topology in ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (T_5_3_optical_fundamental_eq_on_same_potential) → (T_5_3_optical_potential_constant_frame_change) → (T_6_3_optical_hit_jets) → (T_5_3_native_optical_column) → (T_5_3_native_hessian_symmetric) → (T_5_3_native_clocked_hessian_analytic) → (T_5_3_native_clocked_optical_fundamental) → (T_6_3_clocked_optical_fundamental_jets) → (T_6_3_native_hessian_along_rays) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (m : Fin 2), ∀ (n : Fin 2), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.optical i j false m n)) → (F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y)) → (F.X N p (.hitTime i j) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y)) → (F.X N p (.graph i) =ᶠ[𝓝 ((0 : MPt), launchRayAngle x)]
      fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y → TP4HeavyInputs P (F.domain N p) Y Q i x) → (TP4HeavyInputs P B.D (B.Y p) (B.ray p) i x) → F.X N p (.optical i j false m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false m n) y))) (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change) (hit : T_6_3_optical_hit_jets)
    (col : T_5_3_native_optical_column) (hsym : T_5_3_native_hessian_symmetric)
    (han : T_5_3_native_clocked_hessian_analytic)
    (fund : T_5_3_native_clocked_optical_fundamental)
    (fundJ : T_6_3_clocked_optical_fundamental_jets) (along : T_6_3_native_hessian_along_rays)
    (minv : T_6_jet_trunc_matrix_inv)
    (rayStmt : TVRayJetSlicesStatement) (joint : LaunchJointFiniteMetricFromItsStorage)
    (moserG : LaunchMoserGroupSlices) (contactG : LaunchContactGroupSlices)
    (graphG : LaunchGraphDensityGroupSlices) (timeG : TZHitTimeGroupSlices) :
    TZOpticalGroupSlices tzTP4Heavy := by
  intro k P a E F W B J present hF hW hB hJ N p hp metric native i j inv m n x hx
  have hxS : CompactModelSkyOverlap i j x := hx
  have hx' := hxS
  obtain ⟨hx1, -, -⟩ := hx'
  obtain ⟨hM, -⟩ := moserG P a E F W B J present hF hW hB hJ N p hp
  obtain ⟨-, -, hGraph, hEval, hDens⟩ := graphG P a E F W B J present hF hW hB hJ N p hp
  have hMult := (contactG P a E F W B J present hF hW hB hJ N p hp).2 i j false x hxS
  have hTime := timeG P a E F W B J present hF hW hB hJ N p hp metric i j x hxS
  have hq1 : ‖launchRayAngle x‖ ≤ 1 := by
    obtain ⟨-, h2, h4⟩ := hx1
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    fin_cases k
    · exact h2
    · exact h4
  have hgcore : (((0 : MPt), launchRayAngle x) : MPt × K5Dir) ∈ StoredSkyCore (.graph i) := by
    show ((0 : MPt), launchRayAngle x).1 = 0 ∧ ‖((0 : MPt), launchRayAngle x).2‖ ≤ 1
    exact ⟨rfl, hq1⟩
  have hMoser : ∀ (i' : K5Chart) (j' : Fin 5) (x' : P9Pt),
      x' ∈ StoredSkyCore (.moser i' false j') →
      F.X N p (.moser i' false j') =ᶠ[𝓝 x']
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i' false j') y) :=
    fun i' j' x' hx'' => hM i' false j' x' hx''
  have ray := rayStmt present joint hF hW hB N p hp hMoser hGraph hEval hDens metric i x hx1
  obtain ⟨heavyF, heavyB⟩ := native i j x hxS
  have hFalse : ∀ m' n' : Fin 2, F.X N p (.optical i j false m' n') =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false m' n') y) :=
    fun m' n' => tp4_launchOpticalSlices_rays uniq fc hit col hsym han fund fundJ along hF hB N p hp
      i j m' n' x hxS hMult hTime (hGraph i _ hgcore) ray heavyF heavyB
  cases inv with
  | false => exact hFalse m n
  | true => exact tp3_launchOpticalInvSlices minv hF hB N p hp i j m n x hx hFalse

/-- `.optical i j inv m n` without the premise `tzTP4Heavy`: the side inputs come from
`TZHeavyStatement` (proved from the predicates in block TZ v015, `tz_heavyStatement`).
`TZHeavyInputs` is `TP4HeavyInputs` by definition. -/
private theorem tz_opticalGroupSlices_full (tp3_launchOpticalInvSlices : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter in open scoped Topology in ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (T_6_jet_trunc_matrix_inv) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (m : Fin 2), ∀ (n : Fin 2), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.optical i j true m n)) → (∀ a b, F.X N p (.optical i j false a b) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false a b) y)) → F.X N p (.optical i j true m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j true m n) y))) (tp4_launchOpticalSlices_rays : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter in open scoped Topology in ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (T_5_3_optical_fundamental_eq_on_same_potential) → (T_5_3_optical_potential_constant_frame_change) → (T_6_3_optical_hit_jets) → (T_5_3_native_optical_column) → (T_5_3_native_hessian_symmetric) → (T_5_3_native_clocked_hessian_analytic) → (T_5_3_native_clocked_optical_fundamental) → (T_6_3_clocked_optical_fundamental_jets) → (T_6_3_native_hessian_along_rays) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (m : Fin 2), ∀ (n : Fin 2), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.optical i j false m n)) → (F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y)) → (F.X N p (.hitTime i j) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y)) → (F.X N p (.graph i) =ᶠ[𝓝 ((0 : MPt), launchRayAngle x)]
      fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y → TP4HeavyInputs P (F.domain N p) Y Q i x) → (TP4HeavyInputs P B.D (B.Y p) (B.ray p) i x) → F.X N p (.optical i j false m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false m n) y))) (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change) (hit : T_6_3_optical_hit_jets)
    (col : T_5_3_native_optical_column) (hsym : T_5_3_native_hessian_symmetric)
    (han : T_5_3_native_clocked_hessian_analytic)
    (fund : T_5_3_native_clocked_optical_fundamental)
    (fundJ : T_6_3_clocked_optical_fundamental_jets) (along : T_6_3_native_hessian_along_rays)
    (minv : T_6_jet_trunc_matrix_inv) (heavyStmt : TZHeavyStatement)
    (rayStmt : TVRayJetSlicesStatement) (joint : LaunchJointFiniteMetricFromItsStorage)
    (moserG : LaunchMoserGroupSlices) (contactG : LaunchContactGroupSlices)
    (graphG : LaunchGraphDensityGroupSlices) (timeG : TZHitTimeGroupSlices) :
    TZOpticalGroupSlices tzNoPremise := by
  intro k P a E F W B J present hF hW hB hJ N p hp metric _ i j inv m n x hx
  exact (tz_opticalGroupSlices_rays tp3_launchOpticalInvSlices tp4_launchOpticalSlices_rays) uniq fc hit col hsym han fund fundJ along minv rayStmt joint
    moserG contactG graphG timeG P a E F W B J present hF hW hB hJ N p hp metric
    (fun i' _ x' hx' => heavyStmt P a E F W B hF hW hB N p hp i' x' hx'.1) i j inv m n x hx

/-- The card `T_6_3_launch_optical_group`. -/
theorem S_6_3_launch_optical_group_v1
    (h1 : T_6_3_tp3_launch_optical_inv_slices)
    (h2 : T_6_3_tp4_launch_optical_slices_rays)
    (h3 : T_5_3_optical_fundamental_eq_on_same_potential)
    (h4 : T_5_3_optical_potential_constant_frame_change)
    (h5 : T_6_3_optical_hit_jets)
    (h6 : T_5_3_native_optical_column)
    (h7 : T_5_3_native_hessian_symmetric)
    (h8 : T_5_3_native_clocked_hessian_analytic)
    (h9 : T_5_3_native_clocked_optical_fundamental)
    (h10 : T_6_3_clocked_optical_fundamental_jets)
    (h11 : T_6_3_native_hessian_along_rays)
    (h12 : T_6_jet_trunc_matrix_inv)
    (h13 : T_6_3_launch_heavy)
    (h14 : T_6_3_launch_ray_jet_slices)
    (h15 : T_6_3_launch_joint_finite_metric_from_storage)
    (h16 : T_6_3_launch_moser_group)
    (h17 : T_6_3_launch_contact_group)
    (h18 : T_6_3_launch_graph_density_group)
    (h19 : T_6_3_launch_hit_time_group) :
    T_6_3_launch_optical_group := by
  unfold T_6_3_launch_optical_group
  exact @tz_opticalGroupSlices_full (by unfold T_6_3_tp3_launch_optical_inv_slices at h1; intro a1 a2 a3 a4 a5 a6 a7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20; exact @h1 a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20) (by unfold T_6_3_tp4_launch_optical_slices_rays at h2; intro a1 a2 a3 a4 a5 a6 a7 _c8 _c9 _c10 _c11 _c12 _c13 _c14 _c15 _c16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33; exact @h2 a1 a2 a3 a4 a5 a6 a7 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19

end ProjectiveTwistorEinsteinGerms.Cards
