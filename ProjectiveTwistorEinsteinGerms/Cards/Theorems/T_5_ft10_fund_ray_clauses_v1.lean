module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_ray_ode_defs_v1

/-!
# Optical fundamental matrix analyticity and selected-ray evaluation clauses (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Filter Matrix
open scoped Topology

/-- Bundles `ft10_fund_unique`, `ft10_fund_analytic`, `ft14_ray_clauses`,
`ft14_polyLift_analyticAt`, and `ft14_aux_analytic`. -/
def T_5_ft10_fund_ray_clauses_v1 : Prop :=
  (∀ {κ : ℂ → ℂ} {ρ : ℝ}, ContinuousAt κ 0 →
    ∀ {F G : ℂ → Matrix (Fin 2) (Fin 2) ℂ},
    IsOpticalFundamentalOn (ball (0 : ℂ) ρ) κ F →
    IsOpticalFundamentalOn (ball (0 : ℂ) ρ) κ G →
    ∀ t ∈ ball (0 : ℂ) ρ, F t = G t) ∧
  (∀ (κ : ℂ → ℂ → ℂ) (F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {R0 r0 ρ : ℝ},
    0 < R0 → 0 < ρ → ρ < r0 →
    DifferentiableOn ℂ (fun p : ℂ × ℂ => κ p.1 p.2) (ball (0 : ℂ) R0 ×ˢ ball (0 : ℂ) r0) →
    IsOpticalFundamentalOn (ball (0 : ℂ) r0) (κ 0) F0 →
    ∀ (Fch : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsOpticalFundamentalOn (ball (0 : ℂ) ρ) (κ ε) (Fch ε)) →
    ∀ t ∈ ball (0 : ℂ) ρ, ∀ a b : Fin 2,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Fch p.1 p.2 a b) (0, t)) ∧
  (∀ (L : RawSourceOpticalLift) (i : K5Chart) (x0 : ℂ × P9Pt → MPt)
      (ρ : P9Pt → ℝ) (z0 : P9Pt), FT11RayStartHyp L i x0 ρ z0 →
    ∀ (κ : ℂ → ℂ → ℂ),
    (∀ ε t, κ ε t = (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
      generationRicci (L.auxMetric ε)
        (ft11Sel (ft11RayField L i (ε, z0)) (x0 (ε, z0)) (ρ z0) t) a b *
        deriv (ft11Sel (ft11RayField L i (ε, z0)) (x0 (ε, z0)) (ρ z0)) t a *
        deriv (ft11Sel (ft11RayField L i (ε, z0)) (x0 (ε, z0)) (ρ z0)) t b) →
    ∀ {ρ' : ℝ}, 0 < ρ' → ρ' < ρ z0 →
    (∀ k : ℂ → ℂ, DifferentiableOn ℂ k (ball (0 : ℂ) (ρ z0)) →
      ∃ F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsOpticalFundamentalOn (ball (0 : ℂ) (ρ z0)) k F0) →
    ∀ (Fch : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ ε, DifferentiableOn ℂ (κ ε) (ball (0 : ℂ) ρ') →
      IsOpticalFundamentalOn (ball (0 : ℂ) ρ') (κ ε) (Fch ε)) →
    (∀ t ∈ ball (0 : ℂ) (ρ z0),
      AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => L.graph v.1 i v.2.1 v.2.2)
        (0, ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) t, ![z0 2, z0 4]) ∧
      ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.auxMetric v.1 v.2 a b)
        (0, ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) t)) ∧
    ∀ t ∈ ball (0 : ℂ) ρ', ∀ a b : Fin 2,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Fch p.1 p.2 a b) (0, t)) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {U : Set E}, IsOpen U → ∀ {M : ℕ} (f : E → JetAlgebra M),
    JetHolomorphicOn M f U → ∀ {z : E}, z ∈ U →
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (0, z)) ∧
  (∀ (aux raw : ℂ → CoordinateFields.MetricField) (d : ℂ → MPt → ℂ) (x : MPt),
    (∀ ε y, raw ε y = ((d ε y ^ 2)⁻¹ : ℂ) • aux ε y) →
    AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (0, x) →
    d 0 x ≠ 0 →
    (∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => raw p.1 p.2 a b) (0, x)) →
    ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => aux p.1 p.2 a b) (0, x))

end ProjectiveTwistorEinsteinGerms.Cards
