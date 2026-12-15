module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- On the actual buffered overlap, the stored point and forward contact multiplier
are jointly analytic. The full normalized contact identity holds on a joint germ
with the same nonzero multiplier and the actual overlap point. -/
def T_9_7_stored_joint_overlap_contact_atlas_v1 : Prop :=
  ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (s : ℝ), (0 ≤ s) → ∀ (P : GenerationPresentation), ∀ (Λ : ℂ → ℂ), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (S : ℂ → RayTuple K5Chart), ∀ (g : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (A : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (HasCommonSkyBuffer D) → (∀ q, StoredRayAnalyticOn base s D Y q) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T ∧
      IsHitTransition (F ε) (γ ε) T R P.physicalChart
        (hitTransition (F ε) (γ ε) T R P.physicalChart)) → (let physical := fun ε => generationRayTupleWithFrame P (Λ ε) (g ε) (F ε) (γ ε) (A ε) R T
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (physical ε)) D (Y p ε) ∧
      IsLaunchChartNormalization P D (Y p ε) (physical ε) (S ε) ∧ IsStoredRayGeometry D (Y p ε) (S ε)) →
    ∀ (i j : K5Chart) (z : P9Pt),
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), u.2 ∈ (S u.1).2.1 i j ∧
      u.2 ∈ bufferedConjugatedOverlap D (Y p u.1) (physical u.1) i j) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => (physical u.1).2.2.1 i j u.2)
      (0,storedMoser (Y p 0) i false z) →
    let Q := fun u : ℂ × P9Pt => storedPoint (Y p u.1) i j u.2
    let c := fun u : ℂ × P9Pt => Y p u.1 (.multiplier i j false) u.2
    AnalyticAt ℂ Q (0,z) ∧ AnalyticAt ℂ c (0,z) ∧
      ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
        (S u.1).2.2.1 i j u.2 = Q u ∧ c u ≠ 0 ∧
        ∀ v : P9Pt,
          k5AlphaCLM (Q u) (fderiv ℂ (fun w => Q (u.1,w)) u.2 v) =
            c u * k5AlphaCLM u.2 v)

end ProjectiveTwistorEinsteinGerms.Cards
