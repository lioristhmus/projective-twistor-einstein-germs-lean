module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families

/-!
# Theorem E.1 (Stage 4a): §E.5 Ideal Filtration Preservation, Flat Minkowski Non-Vacuity,
# Analytic Ball Identity Theorem, and Cauchy Derivative Bound

Helper theorem card supporting `T_e_5_filtration_families` (`Stage 4c`). Bundles:
1. §E.5 ideal filtration preservation (`P_Z : I_ℓ^n → m^n`, `K_Z : m^n → I_ℓ^n`, finite-jet
   determination, `e1CoboundaryCochain : I_ℓ^n → I_ℓ^n`, and `iteratedFDeriv`/ray-derivative
   vanishing implications);
2. Explicit flat Minkowski non-vacuity (`IsMarkedNormalEinsteinOn`, `IsRadialFrameOn`,
   `IsE2ShortLeafData`, `IsHoloShortLeafFamily`, `t_a = 1`, `lam_Z z = (z 2)⁻¹`, and
   `e1CurvedContour2Chart = residueFlatContourMinus`);
3. Self-contained analytic identity theorem on `ball (0 : Point) R` and Cauchy `fderiv` bound
   on `Point`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Stage 4a helper theorem: §E.5 filtration preservation, flat Minkowski model non-vacuity,
analytic ball identity theorem on `Point`, and Cauchy `fderiv` bound on `Point`. -/
def T_e_5_filtration_flat : Prop :=
  -- (1) §E.5 Filtration preservation & finite-jet determination
  (∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
      (R₀ r ε : ℝ)
      (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
      (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (H : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E → R₀ ≤ ρ →
    IsE2ShortLeafData g E R₀ r ε U O φ H Γ →
    (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ b (O false true) →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
      e1FieldVanishes n (e1CurvedContour2Chart g E H Γ b)) ∧
    (∀ (n : ℕ) (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
      e1FieldVanishes n ψ →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
        (e1PenroseInverse g E φ Γ ψ)) ∧
    (∀ (n : ℕ) (ρ' : ℝ) (ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ),
      R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ₁ → IsNegMasslessOn g E ρ' ψ₂ →
      e1FieldVanishes (n + 1) (fun x B => ψ₁ x B - ψ₂ x B) →
      e1LineNormalVanishesOn (n + 1) {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}
        (fun z => e1PenroseInverse g E φ Γ ψ₁ z - e1PenroseInverse g E φ Γ ψ₂ z)) ∧
    (∀ (n : ℕ) (b : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ b (O false true) →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} b →
      ∀ a : Bool, e1LineNormalVanishesOn n (ball (0 : ℂ) (11 / 10 : ℝ))
        (e1CoboundaryCochain g E H Γ b a)) ∧
    (∀ (n : ℕ) (r_a : ℝ) (f : Point → ℂ), 0 < r_a → AnalyticOnNhd ℂ f (ball (0 : Point) r_a) →
      ((∀ k < n, iteratedFDeriv ℂ k f 0 = 0) → e1SpatialVanishes n f) ∧
      (e1SpatialVanishes n f → ∀ v : Point, ∀ k < n,
        iteratedDeriv k (fun t : ℂ => f (t • v)) 0 = 0)) ∧
    (∀ (n : ℕ) (S : Set ℂ) (f : (Fin 3 → ℂ) → ℂ), IsOpen S →
      (∀ ζ ∈ S, AnalyticAt ℂ f ![0, 0, ζ]) →
      e1LineNormalVanishesOn n S f →
      ∀ ζ ∈ S, ∀ w : Fin 2 → ℂ, ∀ k < n,
        iteratedDeriv k (fun t : ℂ => f ![t * w 0, t * w 1, ζ]) 0 = 0)) ∧
  -- (2) Flat Minkowski non-vacuity and exact coincidence with `residueFlatContourMinus`
  (IsMarkedNormalEinsteinOn 0 e1FlatMetric 6 ∧
    IsRadialFrameOn e1FlatMetric 6 e1FlatFrame ∧
    IsE2ShortLeafData e1FlatMetric e1FlatFrame 6 1 (1 / 8 : ℝ)
      e1FlatU e1FlatO e1FlatPhi e1FlatH e1FlatGamma ∧
    IsHoloShortLeafFamily (Set.univ : Set ℂ) (fun _ => 0) (fun _ => e1FlatMetric) 6
      (fun _ => e1FlatFrame) 6 1 (1 / 8 : ℝ)
      (fun _ => e1FlatU) (fun _ => e1FlatO) e1FlatU (e1FlatO false true)
      (fun _ => e1FlatPhi) (fun _ => e1FlatH) (fun _ => e1FlatGamma) ∧
    (∀ a lam z, e1ParallelFactor1 e1FlatMetric e1FlatFrame e1FlatGamma a lam z = 1 ∧
      e1ParallelFactor6 e1FlatMetric e1FlatFrame e1FlatGamma a lam z = 1) ∧
    (∀ z, e1QuotientLineTrans e1FlatMetric e1FlatFrame e1FlatPhi e1FlatGamma z = (z 2)⁻¹) ∧
    (∀ (b : (Fin 3 → ℂ) → ℂ) (x : Point) (B : Fin 4 → SpinIndex),
      e1CurvedContour2Chart e1FlatMetric e1FlatFrame e1FlatH e1FlatGamma b x B =
        residueFlatContourMinus (fun q => b ![q.1 0, q.1 1, q.2]) (fun A A' => x (A, A')) B)) ∧
  -- (3) Analytic ball identity theorem on `Point`
  (∀ (R r₀ : ℝ) (f : Point → ℂ), 0 < r₀ → r₀ ≤ R →
    AnalyticOnNhd ℂ f (ball (0 : Point) R) →
    (∀ x ∈ ball (0 : Point) r₀, f x = 0) →
    ∀ x ∈ ball (0 : Point) R, f x = 0) ∧
  -- (4) Cauchy `fderiv` bound on `Point`
  (∀ (f : Point → ℂ) (r R M₀ : ℝ), r < R → 0 ≤ M₀ →
    AnalyticOnNhd ℂ f (ball (0 : Point) R) →
    (∀ y ∈ ball (0 : Point) R, ‖f y‖ ≤ M₀) →
    ∀ x ∈ closedBall (0 : Point) r, ‖fderiv ℂ f x‖ ≤ (4 / (R - r)) * M₀)

end ProjectiveTwistorEinsteinGerms.Cards
