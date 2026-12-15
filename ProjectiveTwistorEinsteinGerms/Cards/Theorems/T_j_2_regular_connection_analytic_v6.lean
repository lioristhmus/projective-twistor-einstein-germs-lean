module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_regular_lt_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Analytic normal spin connection before testing the infinity form.
Its lower-left block uses the full Schouten endomorphism. -/
def T_j_2_regular_connection_analytic_v6 : Prop :=
  (∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (y v : Point) (a : ℂ),
    j2RegularLTConnV6 g F y (a • v) = a • j2RegularLTConnV6 g F y v) ∧
  (∀ {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ} {y : Point},
    ‖y‖ < ρ →
    (∀ z : Point, ‖z‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) z) ∧
      (∀ a b, g z a b = g z b a) ∧ (g z).det ≠ 0) →
    IsRadialFrameOn g ρ F → ∀ v : Point,
    let ω := j6FrameConn g F y v
    SpinConnectionAlgebra.EtaSkew ω ∧
    SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.alpha ω) ∧
    SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.beta ω) ∧
    ω = SpinConnectionAlgebra.tensorSum
      (SpinConnectionAlgebra.alpha ω) (SpinConnectionAlgebra.beta ω) ∧
    (j2RegularLTConnV6 g F y v).trace = 0) ∧
  ∀ {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ},
    ((∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) ∧ g 0 = metric) →
    0 < ρ → IsRadialFrameOn g ρ F →
    (∀ p q : Index, AnalyticAt ℂ (fun z : Point × Point => j6FrameConn g F z.1 z.2 p q) (0, 0)) ∧
    ∀ i j : Fin 4, AnalyticAt ℂ (fun p : Point × Point => j2RegularLTConnV6 g F p.1 p.2 i j) (0, 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
