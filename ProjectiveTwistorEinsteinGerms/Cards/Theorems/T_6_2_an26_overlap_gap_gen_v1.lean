module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_conjugate_graph_clause_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1

/-!
# Statement Card: Generalized-Radius Overlap Core Gap (Track 6.2-U)

Generalized-radius (`1 < Tm < Tb < Tin`) counterpart of `T_6_2_an26_overlap_gap`, replacing
hardcoded `(7 / 4, 2, 3)` by arbitrary `(Tm, Tb, Tin)`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1240, L1249–1264).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Overlap core gap for conjugated physical hit overlaps at arbitrary radii `1 < Tm < Tb < Tin`. -/
def T_6_2_an26_overlap_gap_gen_v1 : Prop :=
  ∀ (Tm Tb Tin : ℝ), 1 < Tm → Tm < Tb → Tb < Tin →
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∀ W : CartanGenerationWitness k, IsCartanGenerationWitness P a W → W.Tb = Tb → W.Tin = Tin →
      AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
        ((a.base ×ˢ Metric.ball (0 : ℂ) W.Tin) ×ˢ
          flowDom W.chartRadius W.velocityBound W.timeRadius) →
      ∀ (Ω : Set (GenerationParam k × ℂ)) (nR dR : ℝ)
        (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt),
        IsOpen Ω → a.retained ×ˢ Metric.closedBall (0 : ℂ) Tm ⊆ Ω →
        Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin → 0 < nR → 1 < dR →
        (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) →
        (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky, M i (p, z) = generationFlatToPhysical z) →
        ∃ U : Set (GenerationParam k × ℂ), IsOpen U ∧
          a.retained ×ˢ Metric.closedBall (0 : ℂ) Tm ⊆ U ∧ U ⊆ Ω ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ρ ≤ dR - 1 →
          ∃ δh : ℝ, 0 < δh ∧ ∀ δ Rd η : ℝ, δ ≤ δh → Rd ≤ 1 + ρ / 4 → η ≤ 1 - ρ / 2 →
            ∀ Y : GenerationParam k × ℂ → StoredRayTuple ℂ,
              (∀ e i z, storedMoser (Y e) i false z = M i (e, z)) →
              ∀ e ∈ U, ∀ i j,
                launchConjugateOverlap (Y e) (fun _ => k5Tube δ Rd)
                    (fun i j => hitOverlap (W.frame e.1 e.2) (W.geodesic e.1 e.2) W.timeRadius
                      W.chartRadius (P.physicalChart i) (P.physicalChart j))
                    (hitTransition (W.frame e.1 e.2) (W.geodesic e.1 e.2) W.timeRadius
                      W.chartRadius P.physicalChart) i j ⊆
                  launchOverlapCore δ Rd η i j

end ProjectiveTwistorEinsteinGerms.Cards

end
