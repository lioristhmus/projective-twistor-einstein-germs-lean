module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1

/-!
# Block I-B Card B4a: `W`-Free Family-Uniform Overlap Core Gap (`T_5_9_offshell_overlap_gap_v1`)

General-metric, `W`-free counterpart of `T_6_2_an26_overlap_gap`: for any compact subset `C` of an
open parameter domain `Ω`, jointly analytic hit-flow data `(g, F, γ)` and Moser contact maps `M`
agreeing with `generationFlatToPhysical` on the central sky, there is an open neighborhood
`Ug ⊆ Ω` of `C` such that every Moser-conjugate overlap lies inside `launchOverlapCore δ Rd η i j`
for sufficiently small `δ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Topology

/-- `W`-free family-uniform overlap core gap on a neighborhood of a compact parameter set `C ⊆ Ω`. -/
def T_5_9_offshell_overlap_gap_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (Ω C : Set E), IsOpen Ω → C ⊆ Ω → IsCompact C →
    ∀ (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
      (γ : E × (Point × Point × ℂ) → Point) (ρ₀ R K T : ℝ),
      (∀ p ∈ Ω,
        IsHitFlowData (g p) (fun x => F (p, x)) (fun x k t => γ (p, x, k, t)) ρ₀ R K T ∧
        IsHitTransition (fun x => F (p, x)) (fun x k t => γ (p, x, k, t)) T R P.physicalChart
          (hitTransition (fun x => F (p, x)) (fun x k t => γ (p, x, k, t)) T R P.physicalChart)) →
      (∀ a b, AnalyticOnNhd ℂ (fun q => F q a b) (Ω ×ˢ ball (0 : Point) R)) →
      AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T) →
    ∀ (nR dR : ℝ) (M : K5Chart → E × P9Pt → P9Pt),
      0 < nR → 1 < dR →
      (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) →
      (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky, M i (p, z) = generationFlatToPhysical z) →
    ∃ Ug : Set E, IsOpen Ug ∧ C ⊆ Ug ∧ Ug ⊆ Ω ∧
      ∀ ρs : ℝ, 0 < ρs → ρs ≤ 1 / 4 → ρs < dR - 1 →
      ∃ δh : ℝ, 0 < δh ∧
        ∀ δ Rd η : ℝ, δ ≤ δh → Rd ≤ 1 + ρs → η ≤ 1 - ρs →
          ∀ (Y : E → StoredRayTuple ℂ),
            (∀ p i z, storedMoser (Y p) i false z = M i (p, z)) →
            ∀ p ∈ Ug, ∀ i j,
              launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd)
                (fun i j => hitOverlap (fun x => F (p, x)) (fun x k t => γ (p, x, k, t))
                  T R (P.physicalChart i) (P.physicalChart j))
                (hitTransition (fun x => F (p, x)) (fun x k t => γ (p, x, k, t))
                  T R P.physicalChart) i j ⊆
              launchOverlapCore δ Rd η i j

end ProjectiveTwistorEinsteinGerms.Cards

end
