module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_original_family_defs_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1

/-!
# Statement card: uniform contact gate radius on thickened overlap cores (Section 6.2, block AN24)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1240, L1249–1264).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields PlaneWaves Metric

/-- Uniform contact gate radius on thickened model overlap cores (block AN24). -/
def T_6_2_an24_contact_radius_v2 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : GenerationPresentation),
    IsGenerationPresentation P →
    ∀ (Ω C : Set E), IsOpen Ω → C ⊆ Ω → IsCompact C →
    ∀ (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
      (Γ : E × (Point × Point × ℂ) → Point) (ρ R K T : ℝ),
    (∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T ∧
      IsHitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R P.physicalChart
        (hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R P.physicalChart)) →
    (∀ j, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart j))
      (materialSkyDomain Ω R)) →
    ∀ (M : K5Chart → E × P9Pt → P9Pt) (O Tg : K5Chart → Set (E × P9Pt)),
    (∀ i, IsOpen (O i)) → (∀ i, IsOpen (Tg i)) → (∀ i, AnalyticOnNhd ℂ (M i) (O i)) →
    (∀ i, ∀ p ∈ C, ∀ z, CompactModelSky z →
      (p, z) ∈ O i ∧ M i (p, z) = generationFlatToPhysical z) →
    (∀ i, ∀ p ∈ C, ∀ z, CompactModelSky z → (p, generationFlatToPhysical z) ∈ Tg i) →
    ∃ (A : Set E) (ρc : ℝ), IsOpen A ∧ C ⊆ A ∧ A ⊆ Ω ∧ 0 < ρc ∧
      ∀ (δ Rd η m : ℝ), 0 < η → 1 < Rd → 1 - η + m < ρc → δ + m < ρc → Rd - 1 + m < ρc →
      ∀ i j, ∀ p ∈ A, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
        (p, z) ∈ O i ∧
        AnalyticAt ℂ (fun w : E × P9Pt => hitTransition (fun y => F (w.1, y))
          (fun x k t => Γ (w.1, x, k, t)) T R P.physicalChart i j (M i w)) (p, z) ∧
        (p, hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R P.physicalChart
          i j (M i (p, z))) ∈ Tg j ∧
        AnalyticAt ℂ (fun w : E × P9Pt => hitContactScale (fun y => F (w.1, y))
          (fun x k t => Γ (w.1, x, k, t)) T P.physicalChart
          (hitTransition (fun y => F (w.1, y)) (fun x k t => Γ (w.1, x, k, t)) T R
            P.physicalChart) i j (M i w)) (p, z) ∧
        hitContactScale (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T P.physicalChart
          (hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R P.physicalChart)
          i j (M i (p, z)) ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
