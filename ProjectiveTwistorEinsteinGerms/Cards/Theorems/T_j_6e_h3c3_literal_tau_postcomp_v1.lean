module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Postcompose with the *given* fixed-mark calibrated arrow τ. A compatible
auxiliary inverse is constructed for this τ; the physical arrow in the
conclusion is the literal chart composition with τ, not an alternative
representative. The neighborhood is chosen before the source and arrow. -/
def T_j_6e_h3c3_literal_tau_postcomp_v1 : Prop :=
  ∀ {Λ : ℂ} {ι κ : Type} (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (τ : CalibratedAffineHom ι κ)
    (g hN : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
    IsCalibratedAffineObject Λ C → IsCalibratedAffineObject Λ D →
    IsCalibratedAffineComparison C D τ → τ.base = id →
    j6eCalPullbackAdm Λ C g hN ρ E φ ψ →
    j6eCalPullbackAdm Λ D g hN ρ E φ ψ →
    ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧
      ∀ {ι₁ : Type} {C₁ : CalibratedAffineTuple ι₁} {ρ' : ℝ}
        {h : CalibratedAffineHom ι₁ ι} {s : FullSpinGroup.Spin},
        IsCalibratedAffineObject Λ C₁ →
        ρ' ≤ ρ →
        IsCalibratedAffinePhysicalArrow C₁ C ρ' E φ ψ h s →
        h.base 0 ∈ W →
        (h4CompAffHom C h τ).base = h.base ∧
        IsCalibratedAffinePhysicalArrow C₁ D ρ' E φ ψ (h4CompAffHom C h τ) s

end ProjectiveTwistorEinsteinGerms.Cards
end
