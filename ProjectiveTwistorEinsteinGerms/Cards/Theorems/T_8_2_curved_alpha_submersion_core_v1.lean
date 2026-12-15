module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_2_curved_chiral_cotangent_v1

/-!
# Theorem 8.2 Block CL-C1a: Radial Frame Uniqueness, Geodesic `H`-Constancy, and Curved Alpha-Submersion

Core geometric lemma card factored out of `T_8_2_curved_alpha_submersion_v1` to keep each card's
standalone compiled export compact (`< 32 MiB`):

1. **Radial frame uniqueness**: any two analytic radial orthonormal frames `E, F` on `B(0, ρ)` and
   `B(0, R)` agree on `B(0, min ρ R)`.
2. **Geodesic constancy of `H`**: along any short null geodesic connecting two points in `B(0, r_s)`
   for a self-dual metric with small frame connection, the short-leaf quotient map `H` is constant
   across the `ℙ¹` chart atlas of `Z_+(h)`.
3. **Curved alpha-submersion**: on the open hit-chart neighborhood
   `V_sub i = {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5/4 ∧ ‖w 4‖ < 5/4}`, the explicit map
   `ρ₊ = curvedAlphaSubmersion (Equiv.refl _) H` is an `IsAlphaSubmersion` from `Z_ray(h)` onto
   `Z_+(h)` (`dρ₊` surjective and `ker dρ₊ ⊆ ker α`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology

def T_8_2_curved_alpha_submersion_core_v1 : Prop :=
  -- (1) Radial frame uniqueness on B(0, min ρ R)
  (∀ (Λ : ℂ) (h : MetricField) (ρ R : ℝ) (E F : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ →
    0 < R →
    IsRadialFrameOn h ρ E →
    IsRadialFrameOn h R F →
    ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x) ∧
  -- (2) Constancy of the short-leaf quotient map H along short null geodesics
  (∀ (h : MetricField) (ρ : ℝ) (E F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T R₀ r R₀' : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ)),
    IsRadialFrameOn h ρ E →
    IsHitFlowData h F γ ρ₀ R K T →
    (∀ x ∈ ball (0 : Point) (min ρ R), E x = F x) →
    IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ →
    (∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E x m)) →
    (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀' → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0) →
    ∀ (r_s : ℝ), 0 < r_s → r_s ≤ 1 / 100 →
    11 * r_s < min ρ (min R (min R₀ (min R₀' (r / 3)))) →
    3 * r_s < T →
    (∀ y ∈ ball (0 : Point) (11 * r_s), ∀ m i j : Index,
      ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000) →
    ∀ {x₀ x₁ : Point} {c d : Bool × Bool} {z w : ℂ × ℂ} {s_hit τ : ℂ},
    ‖x₀‖ < r_s → ‖x₁‖ < r_s →
    ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
    ‖w.1‖ < 5 / 4 → ‖w.2‖ < 5 / 4 →
    s_hit ≠ 0 → ‖τ‖ < T →
    γ x₀ ((F x₀).mulVec (nullDir c z)) τ = x₁ →
    deriv (γ x₀ ((F x₀).mulVec (nullDir c z))) τ = s_hit • (F x₁).mulVec (nullDir d w) →
    AtlasSame O3 φ3 (!c.2, H (!c.2) (x₀, -z.2)) (!d.2, H (!d.2) (x₁, -w.2)) ∧
    (d.2 = c.2 → H (!c.2) (x₀, -z.2) = H (!c.2) (x₁, -w.2))) ∧
  -- (3) IsAlphaSubmersion for ρ₊ = curvedAlphaSubmersion (Equiv.refl _) H
  (∀ (h : MetricField) (ρ : ℝ) (E F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T R₀ r R₀' : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ)),
    IsRadialFrameOn h ρ E →
    IsHitFlowData h F γ ρ₀ R K T →
    (∀ x ∈ ball (0 : Point) (min ρ R), E x = F x) →
    IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ →
    (∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E x m)) →
    (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀' → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0) →
    ∀ (r_s : ℝ), 0 < r_s → r_s ≤ 1 / 100 →
    11 * r_s < min ρ (min R (min R₀ (min R₀' (r / 3)))) →
    3 * r_s < T →
    (∀ y ∈ ball (0 : Point) (11 * r_s), ∀ m i j : Index,
      ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000) →
    IsHitTransition F γ T R (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)) →
    let e := Equiv.refl (Bool × Bool)
    let U5 := fun i => canonChart R (e i)
    let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
    let φ5 := hitTransition F γ T R e
    let α5 := hilbertForm h F e
    let V_sub : (Bool × Bool) → Set (Fin 5 → ℂ) :=
      fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
    let ρPlus := curvedAlphaSubmersion e H
    IsAlphaSubmersion U5 O5 φ5 α5 U3 O3 φ3 V_sub ρPlus)

end ProjectiveTwistorEinsteinGerms.Cards

end
