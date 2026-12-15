module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_regular_lt_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Two initialized ODEs on the same shrunken flow. For a factored null
initial vector the original two spinors stay parallel and their product
is the velocity in the moving frame, without any Ricci hypothesis. -/
def T_j_2_regular_ode_data_v6 : Prop :=
  ∀ {gE : MetricField} (_hg0 : ((∀ i j, AnalyticAt ℂ (fun x => gE x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, gE x i j = gE x j i) ∧ gE 0 = metric))
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T r_cap T_cap : ℝ}
    (_hRpos : 0 < R) (_h3RT : 3 * R ≤ T) (_hRρ : R < ρ₀) (_hKpos : 0 < K)
    (_hrcap : 0 < r_cap) (_hTcap : 0 < T_cap)
    (_hgReg : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => gE x a b) y) ∧
      (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0)
    (_hFam : ∀ r Tm : ℝ, 0 < r → r ≤ R → Tm ≤ T →
      IsRadialFrameOn gE r F ∧ IsGeodesicFlowOn gE r K Tm γ ∧
      (∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        ‖(F y).mulVec (nullDir d z)‖ < K) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀))
    (_hγAn : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T))
    (_hFClose : ∀ y : Point, ‖y‖ < R → ∀ a b : Index,
      ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
      ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100)
    (_hγVel : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
      metricPair (gE (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (gE x) k k)
    (_hHitData : IsHitFlowData gE F γ ρ₀ R K T),
    ∃ (r_loc T_loc : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      0 < r_loc ∧ r_loc ≤ min R r_cap ∧ r_loc < R ∧ 3 * r_loc ≤ T_loc ∧
      0 < T_loc ∧ T_loc ≤ min T T_cap ∧
      IsRadialFrameOn gE R F ∧
      (∀ y : Point, ‖y‖ < R →
        (∀ a b, AnalyticAt ℂ (fun x => gE x a b) y) ∧
        (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0) ∧
      IsHitFlowData gE F γ R r_loc K T_loc ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r_loc K T_loc)) ∧
      (∀ x k : Point, ‖x‖ < r_loc → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
          (fun t => j2RegularLTConnV6 gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t)) ∧
      (∀ (x k : Point) (κ₀ π₀ : Fin 2 → ℂ),
        ‖x‖ < r_loc → ‖k‖ < K → k = (F x).mulVec (spinCovector κ₀ π₀) →
        ∃ κ π : ℂ → Fin 2 → ℂ,
          J2IsSpinorParallelOn (Metric.ball (0 : ℂ) T_loc)
            (fun t => SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)))
            (fun t => SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))) κ π ∧
          κ 0 = κ₀ ∧ π 0 = π₀ ∧
          ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
            (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t) = spinCovector (κ t) (π t))

end ProjectiveTwistorEinsteinGerms.Cards

end
