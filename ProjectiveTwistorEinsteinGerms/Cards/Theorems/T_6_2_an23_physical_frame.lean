module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_cauchy_screen_coordinate

/-!
# Physical symplectic Jacobi frame at a hit-chart cut (Section 6.2, block AN23)

at a hit-chart point `w₀` with parallel null frame `H` and normalized screen Jacobi pair `Y, V, Z, W`,
there exist contact vectors `ef, fr : Fin 2 → (Fin 5 → ℂ)` with standard symplectic table (`μ = -1`)
for `formDeriv (hilbertForm g F e i) w₀` whose screen variation coordinates along the physical ray
are the columns of `-Z` and `Y`.

Manuscript: `source/paper-v1.0/manuscript.md`, Prop. 5.3 L893–907.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Existence of the symplectic contact frame at a hit-chart cut whose geodesic variations project
to the columns of `-Z` and `Y` along the physical ray. -/
def T_6_2_an23_physical_frame : Prop :=
  ∀ {ι : Type} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ R K T : ℝ}, IsHitFlowData g F γ ρ R K T →
    ∀ (e : ι ≃ Bool × Bool) (i : ι) (w₀ : Fin 5 → ℂ), w₀ ∈ canonChart R (e i) →
    DifferentiableAt ℂ (canonDir F (e i)) w₀ →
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
    ∃ ef fr : Fin 2 → (Fin 5 → ℂ), ∀ k l : Fin 2,
      hilbertForm g F e i w₀ (ef k) = 0 ∧ hilbertForm g F e i w₀ (fr k) = 0 ∧
      formDeriv (hilbertForm g F e i) w₀ (ef k) (ef l) = 0 ∧
      formDeriv (hilbertForm g F e i) w₀ (fr k) (fr l) = 0 ∧
      formDeriv (hilbertForm g F e i) w₀ (ef k) (fr l) = (if k = l then -1 else 0) ∧
      ∀ t : ℂ, ‖t‖ < T' →
        cauchyScreenCoordinate (H t)
          (fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2)
            (hitBase (e i) w₀, canonDir F (e i) w₀, t)
            (hitBase (e i) (fr k), fderiv ℂ (canonDir F (e i)) w₀ (fr k), 0)) =
          (fun m => Y t m k) ∧
        cauchyScreenCoordinate (H t)
          (fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2)
            (hitBase (e i) w₀, canonDir F (e i) w₀, t)
            (hitBase (e i) (ef k), fderiv ℂ (canonDir F (e i)) w₀ (ef k), 0)) =
          (fun m => -Z t m k)

end ProjectiveTwistorEinsteinGerms.Cards
