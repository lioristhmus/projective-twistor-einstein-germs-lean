module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_regular_lt_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- In the recovered presentation the very same transport used for
the simultaneous output diagram is the unique initialized transport
for the unshortened Schouten block. Each change of hit chart on this
smaller neighborhood is its value inside the ODE disk. -/
def T_j_6_admitted_regular_transport_v6 : Prop :=
  ∀ (Λ : ℂ) (gE : MetricField) (ω : Point → ℂ),
  IsMarkedEinsteinGerm Λ gE →
  (∀ᶠ x in 𝓝 (0 : Point), j2SelectedCovV6 gE ω x = i3InfinityCov (Λ / 6)) →
  ∀ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      IsHitFlowData gE F γ ρ₀ r K Tm →
      IsRadialFrameOn gE ρ₀ F →
      IsHitTransition F γ Tm r e φ →
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn Λ gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6)) →
      let Φ := j2SelectedCovV6 gE ω
      ∃ d : ℝ, 0 < d ∧ d ≤ r ∧
        (∀ (i : Bool × Bool) w, w ∈ canonChart d i →
          let x := hitBase i w
          let k := canonDir F i w
          let D := Metric.ball (0 : ℂ) (2 * d)
          let Γ := fun t => j2RegularLTConnV6 gE F (γ x k t) (deriv (γ x k) t)
          Φ x = i3InfinityCov (Λ / 6) ∧
          J2IsRayMatrixODEOn D Γ (P_LT x k) ∧
          (∀ H, J2IsRayMatrixODEOn D Γ H → Set.EqOn H (P_LT x k) D) ∧
          ∀ t ∈ D, (P_LT x k t).det = 1 ∧
            Φ (γ x k t) = j3PullbackTwoForm (P_LT x k t) (Φ x)) ∧
        ∀ i j w, w ∈ O_hit i j → w ∈ canonChart d i → φ i j w ∈ canonChart d j →
          let τ := hitTime F γ Tm e φ i j w
          τ ∈ Metric.ball (0 : ℂ) (2 * d) ∧
          T_LT i j w = P_LT (hitBase i w) (canonDir F i w) τ ∧
          Φ (hitBase j (φ i j w)) = j3PullbackTwoForm (T_LT i j w) (Φ (hitBase i w))

end ProjectiveTwistorEinsteinGerms.Cards

end
