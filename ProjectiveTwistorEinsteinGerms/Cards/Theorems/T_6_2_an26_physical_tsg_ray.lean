module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Physical tangent-sky graph along a ray for labels of norm < 5/4 (Section 6.2, block AN26)

discharges all local incidence, contact, chart-membership, and nondegeneracy hypotheses of
`T_6_2_an23_physical_tsg` along a physical ray using the pointwise ray bounds (`‖η u‖ < R/5`,
`a u ≠ 0`, `‖q u‖ < 5/4`, `‖-a u * u‖ < T`) on an open domain `D`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1238–1256 (Prop. 5.3).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The physical tangent-sky graph along a canonical ray with velocity label `an49Lab` on an open
domain where labels have norm `< 5/4`. -/
def T_6_2_an26_physical_tsg_ray : Prop :=
  ∀ {ι : Type} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ R K T : ℝ}, IsHitFlowData g F γ ρ R K T →
    ∀ (e : ι ≃ Bool × Bool) (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitTransition F γ T R e φ₀ →
    ∀ (i : ι) (w₀ : Fin 5 → ℂ), w₀ ∈ canonChart R (e i) →
    ∀ (H : ℂ → Matrix Index Index ℂ),
    (∀ t : ℂ, ‖t‖ < T →
      (H t).col (0, 0) = deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t) * H t =
        Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) ∧
      ∀ a : Index, HasDerivAt (fun s => (H s).col a)
        (-christoffelAction g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t)
          (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t) ((H t).col a)) t) →
    ∀ (T' : ℝ), 0 < T' → T' ≤ T → ∀ (Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    IsNormalizedScreenJacobiPair T'
      (fun t => opticalScreenCurvature g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t)
        (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t) (fun l => (H t).col (1, l)))
      Y V Z W →
    ∀ (D : Set ℂ), IsOpen D → (∀ u ∈ D, ‖u‖ < T') →
    DifferentiableOn ℂ (an49Lab F γ (e i) w₀) D →
    (∀ u ∈ D, (Y u).det ≠ 0) →
    DifferentiableOn ℂ (fun u => (Y u)⁻¹ * Z u) D →
    (∀ u ∈ D, (matDeriv 1 (fun s => (Y s)⁻¹ * Z s) u).det ≠ 0) →
    (∀ u ∈ D, ‖γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u‖ < R / 5 ∧
      an28Amp F γ (e i) w₀ u ≠ 0 ∧ ‖(an49Lab F γ (e i) w₀ u).1‖ < 5 / 4 ∧
      ‖(an49Lab F γ (e i) w₀ u).2‖ < 5 / 4 ∧ ‖-an28Amp F γ (e i) w₀ u * u‖ < T) →
    ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
      IsTangentSkyGraph (fun i j => hitOverlap F γ T R (e i) (e j)) φ₀ (hilbertForm g F e)
        (skyFamily F γ T R e) i w₀ (e i).1 (e i).2
        (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) (an49Lab F γ (e i) w₀) ef fr D
        (fun u => (Y u)⁻¹ * Z u)

end ProjectiveTwistorEinsteinGerms.Cards
