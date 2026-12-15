module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2c: Fixed-Mark `J6eFixedMarkLegComp` and `J6eFixedMarkLegSquare` Builder
(`T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) exposing the reusable fixed-mark S2 leg-composition and commuting-square
builders for H2, H3, and H4:

1. **`J6eFixedMarkLegComp` builder**: given valid fixed-mark legs `L₁ : O₁ ↔ O₂`, `L₂ : O₂ ↔ O₃`,
   and `L₃ : O₁ ↔ O₃` lifting calibrated-affine comparisons `(h₁, g₁)`, `(h₂, g₂)`, `(h₃, g₃)`
   with `h₃.base =ᶠ[𝓝 0] (h₂.base ∘ h₁.base)` (or germ-equivalent `h₃ ≃ h₂ ∘ h₁`), constructs a
   complete `J6eFixedMarkLegComp Λ O₁ O₂ O₃ old₁ old₃ L₁ L₂ L₃` equating the bridged S2 composite
   `L₂.cTo ∘ L₁.cTo` with `L₃.cTo` on a common finite refinement via `j6eUniqueCompIsoWithShadow`.
2. **`J6eFixedMarkLegSquare` builder**: given four valid fixed-mark legs `L_top : O₁ ↔ O₂`,
   `L_bot : Q₁ ↔ Q₂`, `L_left : O₁ ↔ Q₁`, `L_right : O₂ ↔ Q₂` lifting calibrated-affine
   comparisons whose base maps satisfy `(h_right.base ∘ h_top.base) =ᶠ[𝓝 0] (h_bot.base ∘ h_left.base)`,
   constructs a complete `J6eFixedMarkLegSquare Λ O₁ O₂ Q₁ Q₂ old₁ oldQ₂ L_top L_bot L_left L_right`
   equating both bridged S2 composite paths via `j6eUniqueCompIsoWithShadow`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2c: reusable fixed-mark S2 leg-composition (`J6eFixedMarkLegComp`) and
commuting-square (`J6eFixedMarkLegSquare`) builders across all `Λ : ℂ`. -/
def T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1 : Prop :=
  -- (1) Fixed-mark leg composition `J6eFixedMarkLegComp` for `L₂ ∘ L₁ ≃ L₃`.
  (∀ (Λ : ℂ) {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃]
      (O₁ : IndependentOperatorTuple ι₁)
      (O₂ : IndependentOperatorTuple ι₂)
      (O₃ : IndependentOperatorTuple ι₃)
      (h₁ : CalibratedAffineHom ι₁ ι₂) (g₁ : CalibratedAffineHom ι₂ ι₁)
      (h₂ : CalibratedAffineHom ι₂ ι₃) (g₂ : CalibratedAffineHom ι₃ ι₂)
      (h₃ : CalibratedAffineHom ι₁ ι₃) (g₃ : CalibratedAffineHom ι₃ ι₁)
      (old₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
      (old₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
      (old₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ 0)
      (L₁ : J6eFixedMarkLegData Λ O₁ O₂)
      (L₂ : J6eFixedMarkLegData Λ O₂ O₃)
      (L₃ : J6eFixedMarkLegData Λ O₁ O₃),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ O₃ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) h₁ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₁) g₁ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₃) h₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₃) (opToCalibratedAffine O₂) g₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₃) h₃ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₃) (opToCalibratedAffine O₁) g₃ →
      (fun u => h₂.base (h₁.base u)) =ᶠ[𝓝 (0 : MPt)] h₃.base →
      IsValidJ6eFixedMarkLegData Λ O₁ O₂ h₁ g₁ old₁ old₂ L₁ →
      IsValidJ6eFixedMarkLegData Λ O₂ O₃ h₂ g₂ old₂ old₃ L₂ →
      IsValidJ6eFixedMarkLegData Λ O₁ O₃ h₃ g₃ old₁ old₃ L₃ →
      J6eFixedMarkLegComp Λ O₁ O₂ O₃ old₁ old₃ L₁ L₂ L₃) ∧
  -- (2) Fixed-mark commuting square `J6eFixedMarkLegSquare` for `L_right ∘ L_top ≃ L_bot ∘ L_left`.
  (∀ (Λ : ℂ) {ι₁ ι₂ κ₁ κ₂ α₁ α₂ β₁ β₂ : Type}
      [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
      (O₁ : IndependentOperatorTuple ι₁) (O₂ : IndependentOperatorTuple ι₂)
      (Q₁ : IndependentOperatorTuple κ₁) (Q₂ : IndependentOperatorTuple κ₂)
      (h_top : CalibratedAffineHom ι₁ ι₂) (g_top : CalibratedAffineHom ι₂ ι₁)
      (h_bot : CalibratedAffineHom κ₁ κ₂) (g_bot : CalibratedAffineHom κ₂ κ₁)
      (h_left : CalibratedAffineHom ι₁ κ₁) (g_left : CalibratedAffineHom κ₁ ι₁)
      (h_right : CalibratedAffineHom ι₂ κ₂) (g_right : CalibratedAffineHom κ₂ ι₂)
      (old₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
      (old₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
      (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
      (oldQ₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂ 0)
      (L_top : J6eFixedMarkLegData Λ O₁ O₂)
      (L_bot : J6eFixedMarkLegData Λ Q₁ Q₂)
      (L_left : J6eFixedMarkLegData Λ O₁ Q₁)
      (L_right : J6eFixedMarkLegData Λ O₂ Q₂),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ Q₁ →
      IsIndependentOperatorObjectV2 Λ Q₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) h_top →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₁) g_top →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁) (opToCalibratedAffine Q₂) h_bot →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂) (opToCalibratedAffine Q₁) g_bot →
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine Q₁) h_left →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁) (opToCalibratedAffine O₁) g_left →
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine Q₂) h_right →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂) (opToCalibratedAffine O₂) g_right →
      (fun u => h_right.base (h_top.base u)) =ᶠ[𝓝 (0 : MPt)] (fun u => h_bot.base (h_left.base u)) →
      IsValidJ6eFixedMarkLegData Λ O₁ O₂ h_top g_top old₁ old₂ L_top →
      IsValidJ6eFixedMarkLegData Λ Q₁ Q₂ h_bot g_bot oldQ₁ oldQ₂ L_bot →
      IsValidJ6eFixedMarkLegData Λ O₁ Q₁ h_left g_left old₁ oldQ₁ L_left →
      IsValidJ6eFixedMarkLegData Λ O₂ Q₂ h_right g_right old₂ oldQ₂ L_right →
      J6eFixedMarkLegSquare Λ O₁ O₂ Q₁ Q₂ old₁ oldQ₂ L_top L_bot L_left L_right)

end ProjectiveTwistorEinsteinGerms.Cards

end
