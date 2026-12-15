module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The spin-pair quotient is compact. Every Hausdorff realization by continuous
spin charts covering the target and identifying exactly the inversion-related
representatives is canonically homeomorphic to it, with the specified chart maps. -/
def T_4_2_spin_sky_compact_homeomorph : Prop :=
  IsCompact (Set.univ : Set SkySpinPoint) ∧
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (f : Bool → Bool → ℂ × ℂ → Y),
      (∀ a b, Continuous (f a b)) → (∀ y, ∃ a b z, f a b z = y) →
      (∀ a b z a' b' z', f a b z = f a' b' z' ↔ P1P1Same a b z a' b' z') →
      ∃ h : SkySpinPoint ≃ₜ Y, ∀ a b z, h (skySpinChart a b z) = f a b z
end ProjectiveTwistorEinsteinGerms.Cards
