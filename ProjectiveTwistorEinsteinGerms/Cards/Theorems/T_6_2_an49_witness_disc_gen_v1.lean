module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Statement Card: Generalized-Radius Witness-Disc Tangent-Sky Graph Supplier (Track 6.2-U)

Generalized-radius (`1 < Tc < Tb < Tin`) counterpart of `T_6_2_an49_witness_disc`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1238–1256 (Prop. 5.3).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Generalized-radius witness-disc physical tangent-sky graph supplier for arbitrary
`1 < Tc < Tb < Tin`. -/
def T_6_2_an49_witness_disc_gen_v1 : Prop :=
  ∀ {Tc Tb Tin : ℝ}, 1 < Tc → Tc < Tb → Tb < Tin →
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}, IsOpen a.base →
    a.base.Nonempty → ∀ {W : CartanGenerationWitness k}, IsCartanGenerationWitness P a W →
    W.Tb = Tb → W.Tin = Tin →
    AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ
        flowDom W.chartRadius W.velocityBound W.timeRadius) →
    ∀ {K₁ : Set (GenerationParam k)}, IsCompact K₁ → K₁ ⊆ a.base →
    ∀ {S : Bool × Bool → Set (Fin 5 → ℂ)}, (∀ c, IsCompact (S c)) →
    (∀ c, S c ⊆ canonChart W.chartRadius c) →
    ∀ {ι : Type} (e : ι ≃ Bool × Bool)
      (φ₀ : GenerationParam k → ℂ → ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    (∀ p ∈ a.base, ∀ ε ∈ Metric.ball (0 : ℂ) Tb,
      IsHitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius e (φ₀ p ε)) →
    ∃ (N' : Set (GenerationParam k)) (V : Bool × Bool → Set (Fin 5 → ℂ)) (δ : ℝ),
      IsOpen N' ∧ K₁ ⊆ N' ∧ (∀ c, IsOpen (V c) ∧ S c ⊆ V c) ∧
      0 < δ ∧ δ ≤ W.timeRadius ∧
      ∀ i : ι, ∃ (Y Z : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ →
          Matrix (Fin 2) (Fin 2) ℂ),
        ∀ p ∈ N', ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ w ∈ V (e i),
          p ∈ a.base ∧ w ∈ canonChart W.chartRadius (e i) ∧
          (∀ t : ℂ, ‖t‖ < δ → (Y (((p, ε), w), t)).det ≠ 0 ∧
            opticalPotential (fun s => (Y (((p, ε), w), s))⁻¹ * Z (((p, ε), w), s)) t = 0) ∧
          ∀ δ₁ : ℝ, 4 * δ₁ ≤ δ → 18 * δ₁ < W.chartRadius / 5 →
            ‖hitBase (e i) w‖ < δ₁ → ‖w 3‖ ≤ 65 / 64 → ‖w 4‖ ≤ 65 / 64 →
            ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
              IsTangentSkyGraph
                (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
                  W.chartRadius (e i) (e j))
                (φ₀ p ε) (hilbertForm (W.metric p ε) (W.frame p ε) e)
                (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius e) i w
                (e i).1 (e i).2
                (W.geodesic p ε (hitBase (e i) w) (canonDir (W.frame p ε) (e i) w))
                (an49Lab (W.frame p ε) (W.geodesic p ε) (e i) w) ef fr
                (Metric.ball 0 (4 * δ₁))
                (fun u => (Y (((p, ε), w), u))⁻¹ * Z (((p, ε), w), u))

end ProjectiveTwistorEinsteinGerms.Cards

end
