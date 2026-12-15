module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Once the literal composite of the two chosen canonical arrows has been proved
physical with the original full spin, obtain the two exact affine germ clauses.
The physicality of this literal composite is an explicit obligation, not proved here. -/
def T_j_6e_h3d_finish_affine_prefix_from_literal_canonical_comp_v1 : Prop :=
  ∀ {Λ : ℂ} {κ₃ : Type} [Fintype κ₃] {Q₃ : IndependentOperatorTuple κ₃}
    {g₃ hN₃ : MetricField} {R : ℝ} {E₃ : Point → Matrix Index Index ℂ}
    {φ₃ ψ₃ : Point → Point},
    IsIndependentOperatorObjectV2 Λ Q₃ →
    CalibratedAffineRecovers (opToCalibratedAffine Q₃) g₃ →
    IsMarkedEinsteinGerm Λ g₃ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₃) g₃ hN₃ R E₃ φ₃ ψ₃ →
    ∃ ε > 0,
      ∀ {ι₁ ι₃ κ₁ κ₂ : Type} [Fintype ι₁]
        (O₁ : IndependentOperatorTuple ι₁) (O₃ : IndependentOperatorTuple ι₃)
        (Q₁ : IndependentOperatorTuple κ₁) (Q₂ : IndependentOperatorTuple κ₂)
        (g₁ : MetricField) (hβ₁ : CalibratedAffineHom ι₁ κ₁)
        (hβ₃ : CalibratedAffineHom ι₃ κ₃) (fg : CalibratedAffineHom ι₁ ι₃)
        (hf : CalibratedAffineHom κ₁ κ₂) (hg : CalibratedAffineHom κ₂ κ₃)
        (K : FullSpinGroup.Spin),
        let C_O₁ := opToCalibratedAffine O₁
        let C_O₃ := opToCalibratedAffine O₃
        let C_Q₁ := opToCalibratedAffine Q₁
        let C_Q₂ := opToCalibratedAffine Q₂
        let C_Q₃ := opToCalibratedAffine Q₃
        let hCan := h4CompAffHom C_Q₂ hf hg
        let hTop := h4CompAffHom C_O₃ fg hβ₃
        let hBot := h4CompAffHom C_Q₁ hβ₁ hCan
        IsIndependentOperatorObjectV2 Λ O₁ →
        CalibratedAffineRecovers C_O₁ g₁ →
        IsMarkedEinsteinGerm Λ g₁ →
        IsCalibratedAffineObject Λ C_O₁ → IsCalibratedAffineObject Λ C_Q₁ →
        IsCalibratedAffineObject Λ C_Q₃ →
        IsCalibratedAffineComparison C_O₁ C_Q₁ hβ₁ →
        hβ₁.base = id → hβ₃.base = id →
        hCan.base = fg.base →
        IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₃ R E₃ φ₃ ψ₃ hCan K →
        IsCalibratedAffinePhysicalArrow C_O₁ C_Q₃ R E₃ φ₃ ψ₃ hTop K →
        ψ₃ (fg.base 0) ∈ Metric.ball (0 : Point) ε →
        CalibratedAffinePhysicalArrowGermEq C_Q₁ C_Q₃ (hCan, K) (hCan, K) ∧
        CalibratedAffinePhysicalArrowGermEq C_O₁ C_Q₃ (hTop, K) (hBot, K)

end ProjectiveTwistorEinsteinGerms.Cards

end
