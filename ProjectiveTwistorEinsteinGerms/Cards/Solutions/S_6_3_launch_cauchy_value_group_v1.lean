module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_cauchy_value_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_cauchy_value_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_moser_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_graph_density_group
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- `.cauchy i 0` from the Moser group and groups 3–4. -/
private theorem tz_cauchyValueGroupSlices (launchCauchyValueSlices : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter in open scoped Topology in ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (T_6_jet_multivariate_comp_congruent) → (T_6_jet_multivariate_comp_vec) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → (∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y)) → (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) → (∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
      F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y)) → ∀ (i : K5Chart), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.cauchy i 0)) → F.X N p (.cauchy i 0) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 0) y))) (comp : T_6_jet_multivariate_comp_congruent)
    (compv : T_6_jet_multivariate_comp_vec) (moserG : LaunchMoserGroupSlices)
    (graphG : LaunchGraphDensityGroupSlices) : TZCauchyValueGroupSlices := by
  intro k P a E F W B J present hF hW hB hJ N p hp i x hx
  obtain ⟨hM, -⟩ := moserG P a E F W B J present hF hW hB hJ N p hp
  obtain ⟨-, -, -, hEval, hDens⟩ := graphG P a E F W B J present hF hW hB hJ N p hp
  exact launchCauchyValueSlices comp compv hF hB N p hp
    (fun i' j' x' hx' => hM i' false j' x' hx') hEval hDens i x hx

/-- The card `T_6_3_launch_cauchy_value_group`. -/
theorem S_6_3_launch_cauchy_value_group_v1
    (h1 : T_6_3_launch_cauchy_value_slices)
    (h2 : T_6_jet_multivariate_comp_congruent)
    (h3 : T_6_jet_multivariate_comp_vec)
    (h4 : T_6_3_launch_moser_group)
    (h5 : T_6_3_launch_graph_density_group) :
    T_6_3_launch_cauchy_value_group := by
  unfold T_6_3_launch_cauchy_value_group
  exact @tz_cauchyValueGroupSlices (by unfold T_6_3_launch_cauchy_value_slices at h1; intro a1 a2 a3 a4 a5 a6 a7 _c8 _c9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20; exact @h1 a1 a2 a3 a4 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20) h2 h3 h4 h5

end ProjectiveTwistorEinsteinGerms.Cards
