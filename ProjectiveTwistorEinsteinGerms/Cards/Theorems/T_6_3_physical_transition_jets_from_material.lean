module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open scoped Topology

/-- From material branch data to the actual physical transition, uniformly
near each retained source point, including boundary directions. -/
def T_6_3_physical_transition_jets_from_material : Prop :=
  ∀ (N : ℕ), ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (G : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (η : ℂ → Point → Point → ℂ → Point), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), ∀ (σ : ℝ), ∀ (S : ℝ), ∀ (L : ℝ), ∀ (V : ℝ), ∀ (φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt), ∀ (ψ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt), ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (CompactModelSkyOverlap i j z) → (∀ᶠ e in 𝓝 (0:ℂ), IsHitFlowData (g e) (F e) (γ e) ρ R K T ∧
      IsHitTransition (F e) (γ e) T R P.physicalChart (φ e)) → (∀ᶠ e in 𝓝 (0:ℂ), IsHitFlowData (h e) (G e) (η e) σ S L V ∧
      IsHitTransition (G e) (η e) V S P.physicalChart (ψ e)) → (let w := generationFlatToPhysical z
    let c := P.physicalChart i
    let d := P.physicalChart j
    let A := fun u : ℂ × (Point × (ℂ × ℂ)) => skyBranch (F u.1) (γ u.1) T R u.2.1 d u.2.2
    let B := fun u : ℂ × (Point × (ℂ × ℂ)) => skyBranch (G u.1) (η u.1) V S u.2.1 d u.2.2
    ∀ r : ℝ, 0 < r →
    AnalyticAt ℂ A (overlapBranchArgument c d (0,w)) →
    AnalyticAt ℂ B (overlapBranchArgument c d (0,w)) →
    (∀ (x : Point) (a : ℂ × ℂ), ‖x‖ < r/5 → ‖a.1‖ < 5/4 → ‖a.2‖ < 5/4 →
      jetTruncVec N (fun e => (A (e,x,a)).1) = jetTruncVec N (fun e => (B (e,x,a)).1)) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => φ u.1 i j u.2) (0,w) ∧
    AnalyticAt ℂ (fun u : ℂ × P9Pt => ψ u.1 i j u.2) (0,w) ∧
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,w),
      u.2 ∈ hitOverlap (F u.1) (γ u.1) T R c d ∧ u.2 ∈ hitOverlap (G u.1) (η u.1) V S c d) ∧
    ∀ᶠ v in 𝓝 w, jetTruncVec N (fun e => φ e i j v) = jetTruncVec N (fun e => ψ e i j v))

end ProjectiveTwistorEinsteinGerms.Cards
