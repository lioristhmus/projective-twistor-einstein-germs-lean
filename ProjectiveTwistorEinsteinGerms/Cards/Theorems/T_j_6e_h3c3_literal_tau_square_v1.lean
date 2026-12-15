module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The two literal ambient arrows of H3c(1b), before constructing their S2
lifts. The radius is chosen after the given target τ₂ and before the source
objects, τ₁, the base map, and both h_CanRf choices. Same base and full spin
give germ equality on the original source and target, without substituting
a different fixed-mark or moving arrow. -/
def T_j_6e_h3c3_literal_tau_square_v1 : Prop :=
  ∀ {Λ : ℂ} {ι12 ι22 κT : Type} [Fintype κT]
    (Q12 : CalibratedAffineTuple ι12) (Q22 : CalibratedAffineTuple ι22)
    (τ₂ : CalibratedAffineHom ι12 ι22)
    (ST : RayTuple κT) (gT hN : MetricField) (ρ ρRay : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
    IsCalibratedAffineObject Λ Q12 → IsCalibratedAffineObject Λ Q22 →
    IsCalibratedAffineComparison Q12 Q22 τ₂ → τ₂.base = id →
    0 < ρ →
    j6eCalPullbackAdm Λ Q12 gT hN ρ E φ ψ →
    j6eCalPullbackAdm Λ Q22 gT hN ρ E φ ψ →
    IsRayObjectT Λ ST → RayRecoversT ST gT →
    IsRayPullbackAdmissible Λ ST gT hN ρRay E φ ψ →
    ∃ δ > 0, δ ≤ ρ ∧
      ∀ {ι11 ι21 κS : Type} [Fintype κS]
        (Q11 : CalibratedAffineTuple ι11) (Q21 : CalibratedAffineTuple ι21)
        (τ₁ : CalibratedAffineHom ι11 ι21)
        (SS : RayTuple κS) (gS : MetricField),
        IsCalibratedAffineObject Λ Q11 → IsCalibratedAffineObject Λ Q21 →
        IsCalibratedAffineComparison Q11 Q21 τ₁ → τ₁.base = id →
        CalibratedAffineRecovers Q11 gS → IsRayObjectT Λ SS → RayRecoversT SS gS →
        ∀ (h₁ : CalibratedAffineHom ι11 ι12) (h₂ : CalibratedAffineHom ι21 ι22)
          (F : MPt → MPt) (s : FullSpinGroup.Spin) (ρ₁ : ℝ),
          h₁.base = F → h₂.base = F →
          ψ (F 0) ∈ Metric.ball (0 : Point) δ →
          IsCalibratedAffinePhysicalArrow Q11 Q12 ρ₁ E φ ψ h₁ s →
          IsCalibratedAffinePhysicalArrow Q21 Q22 ρ E φ ψ h₂ s →
          let h_top := h4CompAffHom Q12 h₁ τ₂
          let h_bot := h4CompAffHom Q21 τ₁ h₂
          h_top.base = F ∧ h_bot.base = F ∧
          IsCalibratedAffinePhysicalArrow Q11 Q22 ρ E φ ψ h_top s ∧
          IsCalibratedAffinePhysicalArrow Q11 Q22 ρ E φ ψ h_bot s ∧
          CalibratedAffinePhysicalArrowGermEq Q11 Q22 (h_top, s) (h_bot, s)

end ProjectiveTwistorEinsteinGerms.Cards
end
