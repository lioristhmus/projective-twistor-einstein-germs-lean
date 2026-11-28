module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

/-!
# Physical tangent-sky graph from Jacobi frame and incidence (Section 6.2, block AN23)

given the parallel null frame `H`, normalized screen Jacobi pair `Y, V, Z, W`, and local incidence,
contact, and regularity hypotheses along the physical ray, the tangent space to the physical sky is
the graph of `u ↦ (Y u)⁻¹ * Z u` in a symplectic contact frame (`IsTangentSkyGraph`).

Manuscript: `source/paper-v1.0/manuscript.md`, Prop. 5.3 L881, L899–913.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Identification of the physical tangent sky with the Jacobi graph `Y⁻¹ * Z` under local
incidence, contact, and regularity hypotheses. -/
def T_6_2_an23_physical_tsg : Prop :=
  ∀ {ι : Type} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ R K T : ℝ}, IsHitFlowData g F γ ρ R K T →
    ∀ {r Tm : ℝ}, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ (e : ι ≃ Bool × Bool) (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitTransition F γ Tm r e φ₀ →
    ∀ (i : ι) (w₀ : Fin 5 → ℂ), w₀ ∈ canonChart R (e i) →
    AnalyticAt ℂ (canonDir F (e i)) w₀ →
    canonDir F (e i) w₀ (p1Hat (e i).1, p1Hat (e i).2) ≠ 0 →
    (F (hitBase (e i) w₀)).det ≠ 0 →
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
    ∀ (a b : Bool) (lab : ℂ → ℂ × ℂ),
    DifferentiableOn ℂ (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) D →
    DifferentiableOn ℂ lab D →
    (∀ u ∈ D, (Y u).det ≠ 0) →
    DifferentiableOn ℂ (fun u => (Y u)⁻¹ * Z u) D →
    (∀ u ∈ D, (matDeriv 1 (fun s => (Y s)⁻¹ * Z s) u).det ≠ 0) →
    (∀ u ∈ D, AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
        (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b (lab u)) i ∧
      atlasCoord φ₀ (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b
        (lab u)) i = w₀) →
    (∀ u ∈ D, ‖γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u‖ < r / 5) →
    (∀ u ∈ D,
      (F (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u)).mulVec (nullDir (a, b) (lab u)) ≠ 0) →
    (∀ u ∈ D, ∀ t, hilbertForm g F e i w₀
      (fderiv ℂ (fun w' => atlasCoord φ₀
          (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b w') i)
        (lab u) t) = 0) →
    ∀ (ξ : Fin 5 → ℂ), hilbertForm g F e i w₀ ξ ≠ 0 →
    ∀ (p : Index),
    (∀ u ∈ D, deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) u p ≠ 0) →
    (∀ᶠ w' in 𝓝 w₀, ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T →
      γ (hitBase (e i) w') (canonDir F (e i) w') t p =
        γ (hitBase (e i) w') (canonDir F (e i) w') t' p → t = t') →
    (∀ u ∈ D, DifferentiableAt ℂ (fun ζ => atlasCoord φ₀
      (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b ζ) i) (lab u)) →
    (∀ u ∈ D, ∀ᶠ ζ in 𝓝 (lab u), ∃ τ : ℂ, ‖τ‖ < T ∧
      γ (hitBase (e i) (atlasCoord φ₀
          (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b ζ) i))
        (canonDir F (e i) (atlasCoord φ₀
          (skyFamily F γ Tm r e (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) a b ζ) i)) τ =
        γ (hitBase (e i) w₀) (canonDir F (e i) w₀) u) →
    ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
      IsTangentSkyGraph (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ₀ (hilbertForm g F e)
        (skyFamily F γ Tm r e) i w₀ a b (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) lab ef fr D
        (fun u => (Y u)⁻¹ * Z u)

end ProjectiveTwistorEinsteinGerms.Cards
