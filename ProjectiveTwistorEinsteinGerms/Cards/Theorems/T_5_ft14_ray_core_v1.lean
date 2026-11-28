module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_ray_ode_defs_v1

/-!
# Canonical ray selection: parametric ODE, uniqueness, selection, and start (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Metric Filter Matrix
open scoped Topology

/-- Bundles `ft10_ode_unique`, `ft11_sel_eq`, `ft11_sel_param`, `ft11_ray_start_analytic`,
`ft11_sel_ray_of_build`, and `ft14_rayField_diff`. -/
def T_5_ft14_ray_core_v1 : Prop :=
  (∀ {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) {V : Set (ι → ℂ)},
    IsOpen V → DifferentiableOn ℂ G V → ∀ {ρ : ℝ} (x y : ℂ → ι → ℂ),
    (∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt x (G (x t)) t ∧ x t ∈ V) →
    (∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt y (G (y t)) t ∧ y t ∈ V) →
    x 0 = y 0 →
    ∀ t ∈ ball (0 : ℂ) ρ, x t = y t) ∧
  (∀ {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) (x0 : ι → ℂ) {ρ : ℝ} {V : Set (ι → ℂ)},
    IsOpen V → DifferentiableOn ℂ G V → ∀ (x : ℂ → ι → ℂ),
    x 0 = x0 →
    (∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt x (G (x t)) t ∧ x t ∈ V) →
    ∀ t ∈ ball (0 : ℂ) ρ, ft11Sel G x0 ρ t = x t) ∧
  (∀ {ι : Type} [Fintype ι] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
      [FiniteDimensional ℂ Q]
      (F : ℂ × Q → (ι → ℂ) → ι → ℂ) (x0 : ℂ × Q → ι → ℂ) (ρ : Q → ℝ) (c : ι → ℂ) (z0 : Q)
      {R0 r0 r ρbar : ℝ},
    0 < R0 → r < r0 → 0 < ρbar →
    DifferentiableOn ℂ (fun q : (ℂ × Q) × (ι → ℂ) => F q.1 q.2)
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) →
    (∀ z ∈ ball z0 R0, ∀ y ∈ ball c r0, F (0, z) y = F (0, z) c) →
    DifferentiableOn ℂ x0 (ball (0 : ℂ) R0 ×ˢ ball z0 R0) →
    ‖x0 (0, z0) - c‖ + ρbar * ‖F (0, z0) c‖ < r →
    (∀ z ∈ ball z0 R0, ρ z ≤ ρbar) →
    ∃ R : ℝ, 0 < R ∧ R ≤ R0 ∧ ∃ X : ℂ × Q → ℂ → ι → ℂ,
      AnalyticOnNhd ℂ (fun p : (ℂ × Q) × ℂ => X p.1 p.2)
        ((ball (0 : ℂ) R ×ˢ ball z0 R) ×ˢ ball (0 : ℂ) ρbar) ∧
      ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, X q 0 = x0 q ∧ ∀ t ∈ ball (0 : ℂ) ρbar,
        HasDerivAt (X q) (F q (X q t)) t ∧ X q t ∈ ball c r ∧
        (t ∈ ball (0 : ℂ) (ρ q.2) → ft11Sel (F q) (x0 q) (ρ q.2) t = X q t)) ∧
  (∀ (L : RawSourceOpticalLift) (i : K5Chart) (x0 : ℂ × P9Pt → MPt) (ρ : P9Pt → ℝ) (z0 : P9Pt),
    FT11RayStartHyp L i x0 ρ z0 →
    0 < ρ z0 ∧ ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) 0 = x0 (0, z0) ∧
    (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
      ft11Sel (ft11RayField L i (v.1, v.2.1)) (x0 (v.1, v.2.1)) (ρ v.2.1) v.2.2 b)
      ((0 : ℂ), z0, (0 : ℂ))) ∧
    ∀ t ∈ ball (0 : ℂ) (ρ z0), ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × ℂ =>
      ft11Sel (ft11RayField L i (v.1, z0)) (x0 (v.1, z0)) (ρ z0) v.2 b) ((0 : ℂ), t)) ∧
  (∀ (aux : ℂ → CoordinateFields.MetricField) (g : ℂ → MPt → K5Dir → ℂ) (θ : K5Dir)
      (x0 : ℂ → MPt) (c : MPt) (m0 : Matrix Index Index ℂ) (ℓ : MPt →L[ℂ] ℂ)
      {R0 r0 r ρ : ℝ},
    0 < R0 → r < r0 → 0 < ρ →
    DifferentiableOn ℂ (fun q : ℂ × MPt => g q.1 q.2 θ) (ball (0 : ℂ) R0 ×ˢ ball c r0) →
    (∀ a b : Index,
      DifferentiableOn ℂ (fun q : ℂ × MPt => aux q.1 q.2 a b) (ball (0 : ℂ) R0 ×ˢ ball c r0)) →
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2).det ≠ 0) →
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2)ᵀ = aux q.1 q.2) →
    (∀ y ∈ ball c r0, aux 0 y = m0) →
    (∀ y ∈ ball c r0, fderiv ℂ (fun y' => g 0 y' θ) y = ℓ) →
    DifferentiableOn ℂ x0 (ball (0 : ℂ) R0) →
    ‖x0 0 - c‖ + 2 * ρ * ‖m0⁻¹ *ᵥ fun j => ℓ (Pi.single j 1)‖ < r →
    ∃ R : ℝ, 0 < R ∧ R ≤ R0 ∧
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
        ft11Sel (ft9RayFieldOf (aux p.1) (g p.1) θ) (x0 p.1) (2 * ρ) p.2)
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) 0 = x0 ε ∧
        ∀ t ∈ ball (0 : ℂ) ρ,
          ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t ∈ ball c r0 ∧
          ∀ w : MPt,
            metricPair (aux ε (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t))
              (deriv (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ)) t) w =
            fderiv ℂ (fun y => g ε y θ)
              (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t) w) ∧
  (∀ (L : RawSourceOpticalLift) (i : K5Chart) (z0 : P9Pt) (c : MPt) {R0 r0 : ℝ},
    DifferentiableOn ℂ (fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) →
    (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => L.auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) R0 ×ˢ ball c r0)) →
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric q.1 q.2).det ≠ 0) →
    DifferentiableOn ℂ (fun q : (ℂ × P9Pt) × MPt => ft11RayField L i q.1 q.2)
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0))

end ProjectiveTwistorEinsteinGerms.Cards
