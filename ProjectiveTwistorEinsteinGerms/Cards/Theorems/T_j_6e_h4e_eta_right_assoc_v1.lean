module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Theorem J.6 / S4 Helper H3b1a: Moving Right-Associativity of `h4CompAffHom`
(`T_j_6e_h4e_eta_right_assoc_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY `D_j_6e_shared_beta_v1`;
single public proposition; `set_option autoImplicit false`) factoring out moving right-associativity
of `h4CompAffHom` for `(h12, h23, h34)` where the first arrow is a fixed-mark comparison, `h23` is a moving physical arrow,
and `h34.base = id` covers `C₃.Q (h23.base 0)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Moving right-associativity of `h4CompAffHom` for `(h12, h23, h34)`. -/
def T_j_6e_h4e_eta_right_assoc_v1 : Prop :=
  ∀ {Λ : ℂ} {ι₁ ι₂ ι₃ ι₄ : Type}
    {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂}
    {C₃ : CalibratedAffineTuple ι₃} {C₄ : CalibratedAffineTuple ι₄}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    {h34 : CalibratedAffineHom ι₃ ι₄}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin},
    IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
    IsCalibratedAffineObject Λ C₃ → IsCalibratedAffineObject Λ C₄ →
    IsCalibratedAffineComparison C₁ C₂ h12 →
    IsCalibratedAffinePhysicalArrow C₂ C₃ ρ E φ ψ h23 s →
    h34.base = id → IsCalibratedAffineComparison C₃ C₄ h34 →
    (∀ a b z j, AtlasInChart C₃.O (C₃.Q (h23.base 0) a b z) j →
      atlasCoord C₃.phi (C₃.Q (h23.base 0) a b z) j ∈ h34.Vsrc j) →
    CalibratedAffineComparisonGermEq C₁ C₄
      (h4CompAffHom C₂ h12 (h4CompAffHom C₃ h23 h34))
      (h4CompAffHom C₃ (h4CompAffHom C₂ h12 h23) h34)

end ProjectiveTwistorEinsteinGerms.Cards

end
