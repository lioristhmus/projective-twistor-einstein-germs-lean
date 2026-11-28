module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_ray_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_launch_ray_jet_agreement_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tr4_rayCoreStatement (tr3_launchRayJetAgreement_core : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter in open scoped Topology in (T_6_jet_ode_congruent) → (T_6_3_taylor_coeff_bound) → (T_6_3_taylor_hasSum) → (T_6_3_geometric_tail) → (T_6_jet_coeff_clm_comp) → (T_4_2_sky_basic) → (T_4_2_hit_atlas_core) → ∀ {N : ℕ}, ∀ {Nst : ℕ}, ∀ {P : GenerationPresentation}, ∀ {Λ : ℂ}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, ∀ {normalized : ℂ → RayTuple K5Chart}, ∀ {Y : ℂ → StoredRayTuple ℂ}, (IsGenerationPresentation P) → (T_6_3_launch_joint_finite_metric_from_storage) → (IsLaunchFiniteMetricTransport Nst P Λ D L A) → (HasCommonSkyBuffer D) → (IsActualCentralStorage D (Y 0) (normalized 0)) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D
      (fun _ => Y) s) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsConjugateNormalizedOverlaps D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      CentralDirectionStorage (Y ε) ∧ CentralHitTimeStorage D (Y ε)) → ∀ {k : ℕ}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsCartanGenerationWitness P a W) → (IsLaunchAnalyticNormalization P a W B) → ∀ {p : GenerationParam k}, (p ∈ B.nearby) → ∀ (i : K5Chart), (∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) → (∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1)) → ∀ {z₀ : P9Pt}, (CompactModelSky z₀) → (∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match B.ray p w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u') → (∀ᶠ w : K5Dir × MPt in 𝓝 (launchRayAngle z₀, (0 : MPt)),
      ∀ k ≤ N, ampTaylorCoeff (fun ε => launchRayField (Y ε) (L.metric ε) i w.1 w.2 -
        launchRayField (B.Y p ε) (W.metric p ε) i w.1 w.2) k = 0) → (∀ᶠ z' in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (Y ε) i z' - launchRayStart P (B.Y p ε) i z') k = 0) → LaunchRayJetAgreement P N Y (B.Y p) normalized (B.ray p) L.metric (W.metric p) i z₀))
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail) (clm : T_6_jet_coeff_clm_comp)
    (basic : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core) : TR4RayCoreStatement := by
  intro N Nst P Λ D L A normalized Y present hmetric hT dom center0 regularity germ k a W B
    hWit hB p hp i atMarkF atMarkB z₀ hz₀ hK1B fieldJet startJet
  exact tr3_launchRayJetAgreement_core ode coeff series tail clm basic atlas present hmetric hT
    dom center0 regularity germ hWit hB hp i atMarkF atMarkB hz₀ hK1B fieldJet startJet

/-- The card `T_6_3_launch_ray_core`. -/
theorem S_6_3_launch_ray_core_v1
    (h1 : T_6_3_tr3_launch_ray_jet_agreement_core)
    (h2 : T_6_jet_ode_congruent)
    (h3 : T_6_3_taylor_coeff_bound)
    (h4 : T_6_3_taylor_hasSum)
    (h5 : T_6_3_geometric_tail)
    (h6 : T_6_jet_coeff_clm_comp)
    (h7 : T_4_2_sky_basic)
    (h8 : T_4_2_hit_atlas_core)
    (_h9 : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_launch_ray_core := by
  unfold T_6_3_launch_ray_core
  exact @tr4_rayCoreStatement (by unfold T_6_3_tr3_launch_ray_jet_agreement_core at h1; intro _c1 _c2 _c3 _c4 _c5 _c6 _c7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _c18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39; exact @h1 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39) h2 h3 h4 h5 h6 h7 h8

end ProjectiveTwistorEinsteinGerms.Cards
