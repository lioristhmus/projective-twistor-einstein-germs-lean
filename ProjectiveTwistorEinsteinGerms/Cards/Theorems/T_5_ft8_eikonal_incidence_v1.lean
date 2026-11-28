module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_ray_ode_defs_v1

/-!
# Ray clauses, jet along curves, and eikonal-to-incidence congruence (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Matrix Amplitude Metric Filter
open scoped Topology

/-- Bundles `ft8_rayClauses_of_hyp`, `ft8_jet_along`, `ft8_incidence_of_eikonal`, and
`ft9_incidence_of_pointwise_eikonal`. -/
def T_5_ft8_eikonal_incidence_v1 : Prop :=
  (∀ {M : ℕ} {C : GenerationStage M} {L : RawSourceOpticalLift} {ρ : K5Chart → P9Pt → ℝ},
    FT8RayHyp C L ρ →
    ∀ i j, ∀ z ∈ C.overlap i j,
      (ft8DirFill L).hitTime 0 i j z ∈ Metric.ball (0 : ℂ) (ρ i z) ∧
      IsPreconnected (Metric.ball (0 : ℂ) (ρ i z)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (ρ i z), ∀ m : Fin 5,
        jetTrunc M (fun ε => k5Jet1 ((ft8DirFill L).graph ε i ((ft8DirFill L).rayPoint ε i z t))
          ![((ft8DirFill L).rayDir ε i z t).1, ((ft8DirFill L).rayDir ε i z t).2] m) =
          jetTrunc M (fun _ => z m)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (ρ i z), ∀ v : MPt,
        jetTrunc M (fun ε =>
          metricPair ((ft8DirFill L).auxMetric ε ((ft8DirFill L).rayPoint ε i z t))
            (deriv ((ft8DirFill L).rayPoint ε i z) t) v) =
        jetTrunc M (fun ε =>
          fderiv ℂ (fun y => (ft8DirFill L).graph ε i y
              ![((ft8DirFill L).rayDir ε i z t).1, ((ft8DirFill L).rayDir ε i z t).2])
            ((ft8DirFill L).rayPoint ε i z t) v)) ∧
      (∀ b : Index, jetTrunc M (fun ε =>
          (ft8DirFill L).rayPoint ε i z ((ft8DirFill L).hitTime ε i j z) b) =
        jetTrunc M (fun ε => match (ft8DirFill L).raw ε with
          | (_, _, φ, _, _, _, _, _, _, _, _) => (ft8DirFill L).rayPoint ε j (φ i j z) 0 b))) ∧
  (∀ (M : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (F : ℂ × E → ℂ) (p : ℂ → E),
    AnalyticAt ℂ F (0, p 0) →
    AnalyticAt ℂ p 0 →
    (∀ᶠ x in 𝓝 (p 0), jetTrunc M (fun ε => F (ε, x)) = 0) →
    jetTrunc M (fun ε => F (ε, p ε)) = 0) ∧
  (∀ {M : ℕ} (L : RawSourceOpticalLift) (i : K5Chart) (z : P9Pt) (c : MPt)
      {R ρ R0 r0 sθ : ℝ},
    0 < R → 0 < ρ → R ≤ R0 → 0 < sθ →
    DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => L.graph p.1 i p.2.1 p.2.2)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) →
    (∀ a b : Index, DifferentiableOn ℂ (fun p : ℂ × MPt => L.auxMetric p.1 p.2 a b)
      (ball (0 : ℂ) R0 ×ˢ ball c r0)) →
    (∀ p ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric p.1 p.2).det ≠ 0) →
    (∀ p ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric p.1 p.2)ᵀ = L.auxMetric p.1 p.2) →
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => L.rayPoint p.1 i z p.2)
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) →
    (∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, L.rayPoint ε i z t ∈ ball c r0) →
    (∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, ∀ v : MPt,
      metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v =
      fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v) →
    (∀ y ∈ ball c r0, ∀ q ∈ ball (![z 2, z 4] : K5Dir) sθ,
      jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε y)⁻¹ y q) = jetTrunc M (fun _ => (0 : ℂ))) →
    (∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z 0)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) →
    ∀ t ∈ ball (0 : ℂ) ρ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m))

end ProjectiveTwistorEinsteinGerms.Cards
