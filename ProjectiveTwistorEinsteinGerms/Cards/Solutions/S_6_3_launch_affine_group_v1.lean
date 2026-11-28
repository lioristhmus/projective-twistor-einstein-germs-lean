module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_affine_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp3_launch_affine_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_contact_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_cauchy_value_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_optical_group
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- `.affine i j s` from the contact group, the Cauchy values and the optical matrices, for any
premise `native` of the optical matrices. -/
private theorem tz_affineGroupSlices (tp3_launchAffineSlices : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter in open scoped Topology in ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (T_6_jet_multivariate_comp_congruent) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (s : Fin 6), ∀ (x : P9Pt), (((x, (0 : ℂ)) : P9Pt × ℂ) ∈ StoredSkyCore (.affine i j s)) → (∀ q : Fin 5, F.X N p (.contact i j q) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j q) y)) → (F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y)) → (F.X N p (.optical i j false 0 1) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false 0 1) y)) → (F.X N p (.cauchy i 0) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 0) y)) → (F.X N p (.cauchy j 0) =ᶠ[𝓝 (k5Transition i j x)]
      fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy j 0) y)) → F.X N p (.affine i j s) =ᶠ[𝓝 (x, (0 : ℂ))]
      fun w => jetTrunc N (fun ε => B.Y p ε (.affine i j s) w))) (comp : T_6_jet_multivariate_comp_congruent)
    (native : TZNativePremise) (contactG : LaunchContactGroupSlices)
    (valueG : TZCauchyValueGroupSlices) (opticalG : TZOpticalGroupSlices native) :
    TZAffineGroupSlices native := by
  intro k P a E F W B J present hF hW hB hJ N p hp metric hN i j s z hz
  obtain ⟨x, t⟩ := z
  have hz' : CompactModelSkyOverlap i j x ∧ t = 0 := hz
  obtain ⟨hxS, rfl⟩ := hz'
  have hc := contactG P a E F W B J present hF hW hB hJ N p hp
  have ho := opticalG P a E F W B J present hF hW hB hJ N p hp metric hN
  have hv := valueG P a E F W B J present hF hW hB hJ N p hp
  exact tp3_launchAffineSlices comp hF hB N p hp i j s x hz
    (fun q => hc.1 i j q x hxS) (hc.2 i j false x hxS) (ho i j false 0 1 x hxS)
    (hv i x hxS.1) (hv j (k5Transition i j x) hxS.2.2)

/-- The card `T_6_3_launch_affine_group`. -/
theorem S_6_3_launch_affine_group_v1
    (h1 : T_6_3_tp3_launch_affine_slices)
    (h2 : T_6_jet_multivariate_comp_congruent)
    (h3 : T_6_3_launch_contact_group)
    (h4 : T_6_3_launch_cauchy_value_group)
    (h5 : T_6_3_launch_optical_group) :
    T_6_3_launch_affine_group := by
  unfold T_6_3_launch_affine_group
  exact @tz_affineGroupSlices (by unfold T_6_3_tp3_launch_affine_slices at h1; intro a1 a2 a3 a4 a5 a6 a7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23; exact @h1 a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23) h2 _ h3 h4
    (by unfold T_6_3_launch_optical_group at h5; exact h5)

end ProjectiveTwistorEinsteinGerms.Cards
