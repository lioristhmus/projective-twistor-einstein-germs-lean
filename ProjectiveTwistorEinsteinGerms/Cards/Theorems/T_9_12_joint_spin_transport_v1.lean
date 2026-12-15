module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Both initialized transports along a prescribed jointly analytic curve
have common analytic matrix representatives on an open time star containing
the entire segment. On each admissible slice they give the actual spin
transport for any velocity of that curve on the closed real interval.
No regularity of the connection or of the choice of transport is assumed. -/
def T_9_12_joint_spin_transport_v1 : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (p : P) (g : P → MetricField) (E : P → Point → Matrix Index Index ℂ)
    (c : P × ℂ → Point),
    (∀ t ∈ Icc (0 : ℝ) 1,
      let x := c (p,(t : ℂ))
      AnalyticAt ℂ c (p,(t : ℂ)) ∧ (g p x).det ≠ 0 ∧ (E p x).det ≠ 0 ∧
      ∀ i j, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 i j) (p,x) ∧
        AnalyticAt ℂ (fun y : P × Point => E y.1 y.2 i j) (p,x)) →
    ∃ (Ω : Set (P × ℂ)) (U V : P × ℂ → SpinConnectionAlgebra.SpinMatrix),
      IsOpen Ω ∧ (p,1) ∈ Ω ∧
      (∀ y ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, (y.1, (t : ℂ) * y.2) ∈ Ω) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun y => U y i j) Ω ∧
        AnalyticOnNhd ℂ (fun y => V y i j) Ω) ∧
      ∀ q, (q,1) ∈ Ω → ∀ (Λ : ℂ) (r : ℝ) (v : ℝ → Point),
        IsMarkedNormalEinsteinOn Λ (g q) r → IsRadialFrameOn (g q) r (E q) →
        (∀ t ∈ Icc (0 : ℝ) 1, c (q,(t : ℂ)) ∈ Metric.ball (0 : Point) r ∧
          HasDerivWithinAt (fun s : ℝ => c (q,(s : ℂ))) (v t) (Icc (0 : ℝ) 1) t) →
        ∃ S, IsSpinTransportAlong (g q) (E q) (fun s => c (q,(s : ℂ))) v S ∧
          ∀ t ∈ Icc (0 : ℝ) 1, (S t).1.val = U (q,(t : ℂ)) ∧ (S t).2.val = V (q,(t : ℂ))

end ProjectiveTwistorEinsteinGerms.Cards
end
