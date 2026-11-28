module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_ray_ode_defs_v1

/-!
# Near-flat parametric holomorphic ODE and analytic trial ray (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Metric Filter Matrix
open scoped Topology

/-- Bundles `ft9_param_ode_near_flat_cpt` and `ft9_ray_analytic`. -/
def T_5_ft9_ode_v1 : Prop :=
  (∀ {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ)
      (x0 : ℂ → ι → ℂ) (v c : ι → ℂ) {R0 r0 r ρ : ℝ},
    0 < R0 → r < r0 → 0 < ρ →
    DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R0 ×ˢ ball c r0) →
    (∀ y ∈ ball c r0, F 0 y = v) →
    DifferentiableOn ℂ x0 (ball (0 : ℂ) R0) →
    ‖x0 0 - c‖ + ρ * ‖v‖ < r →
    ∃ R : ℝ, 0 < R ∧ ∃ x : ℂ → ℂ → ι → ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (x ε) (F ε (x ε t)) t ∧ x ε t ∈ ball c r) ∧
  (∀ (aux : ℂ → CoordinateFields.MetricField) (g : ℂ → MPt → K5Dir → ℂ)
      (θ : K5Dir) (x0 : ℂ → MPt) (c : MPt) (m0 : Matrix FixedTangent.Index FixedTangent.Index ℂ)
      (ℓ : MPt →L[ℂ] ℂ) {R0 r0 r ρ : ℝ},
    0 < R0 → r < r0 → 0 < ρ →
    DifferentiableOn ℂ (fun q : ℂ × MPt => g q.1 q.2 θ) (ball (0 : ℂ) R0 ×ˢ ball c r0) →
    (∀ a b : FixedTangent.Index,
      DifferentiableOn ℂ (fun q : ℂ × MPt => aux q.1 q.2 a b) (ball (0 : ℂ) R0 ×ˢ ball c r0)) →
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2).det ≠ 0) →
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2)ᵀ = aux q.1 q.2) →
    (∀ y ∈ ball c r0, aux 0 y = m0) →
    (∀ y ∈ ball c r0, fderiv ℂ (fun y' => g 0 y' θ) y = ℓ) →
    DifferentiableOn ℂ x0 (ball (0 : ℂ) R0) →
    ‖x0 0 - c‖ + ρ * ‖m0⁻¹ *ᵥ fun j => ℓ (Pi.single j 1)‖ < r →
    ∃ R : ℝ, 0 < R ∧ ∃ x : ℂ → ℂ → MPt,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (x ε) (ft9RayFieldOf (aux ε) (g ε) θ (x ε t)) t ∧ x ε t ∈ ball c r ∧
        ∀ w : MPt, metricPair (aux ε (x ε t)) (deriv (x ε) t) w =
          fderiv ℂ (fun y => g ε y θ) (x ε t) w)

end ProjectiveTwistorEinsteinGerms.Cards
