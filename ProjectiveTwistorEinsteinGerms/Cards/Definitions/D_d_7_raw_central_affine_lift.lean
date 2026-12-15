module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy
public import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The original affine torsor with its specified dual-contact translation line.
The shift is read in the target frame of each ambient chart transition. -/
structure RawAffineCocycle {ι : Type} (seed : RawCentralContactSeed ι) where
  shift : ι → ι → (Fin 5 → ℂ) → ℂ
  holomorphic : ∀ i j, DifferentiableOn ℂ (shift i j) (seed.O i j)
  diagonal : ∀ i z, z ∈ seed.U i → shift i i z = 0
  cocycle : ∀ i j k z, z ∈ seed.O i j → seed.phi i j z ∈ seed.O j k →
    shift i k z = (seed.c j k (seed.phi i j z))⁻¹ * shift i j z + shift j k (seed.phi i j z)

theorem RawCentralContactSeed.contactMultiplier_ne_zero {ι : Type}
    (seed : RawCentralContactSeed ι) (i j : ι) (z : Fin 5 → ℂ)
    (hz : z ∈ seed.O i j) : seed.c i j z ≠ 0 := by
  have hBase := (seed.atlas.2.1 i j).2 hz
  have hBack := seed.atlas.2.2.2.2.1 i j hz
  have hMul := seed.contact.1.2.2 i j i z hz hBack
  rw [seed.contact.1.2.1 i z hBase] at hMul
  intro hZero
  rw [hZero, mul_zero] at hMul
  exact zero_ne_one hMul

/-- The actual affine point map on the ambient overlap. -/
def RawAffineCocycle.transition {ι : Type} {seed : RawCentralContactSeed ι}
    (A : RawAffineCocycle seed) (i j : ι) (p : {z // z ∈ seed.O i j} × ℂ) : (Fin 5 → ℂ) × ℂ :=
  p57AffineMap (fun z : {z // z ∈ seed.O i j} => seed.phi i j z.val)
    (fun z => Units.mk0 (seed.c i j z.val) (seed.contactMultiplier_ne_zero i j z.val z.property))
    (fun z => A.shift i j z.val) p

/-- A lift of the same compact sky into the original affine torsor, in all its
visible ambient chart coordinates. The zero extension fixes unused entries. -/
structure RawAffineCocycle.IsCentralLift {ι : Type} {seed : RawCentralContactSeed ι}
    (A : RawAffineCocycle seed) (τ : Bool → Bool → (ℂ × ℂ) → ι → ℂ) : Prop where
  off : ∀ a b z i, ¬ AtlasInChart seed.O (seed.sky a b z) i → τ a b z i = 0
  holomorphic : ∀ a b i, DifferentiableOn ℂ (fun z => τ a b z i)
    {z | AtlasInChart seed.O (seed.sky a b z) i}
  first : ∀ b z i, z.1 ≠ 0 → AtlasInChart seed.O (seed.sky false b z) i →
    τ false b z i = τ true b (z.1⁻¹,z.2) i
  second : ∀ a z i, z.2 ≠ 0 → AtlasInChart seed.O (seed.sky a false z) i →
    τ a false z i = τ a true (z.1,z.2⁻¹) i
  overlap : ∀ a b z i j, AtlasInChart seed.O (seed.sky a b z) i →
    AtlasInChart seed.O (seed.sky a b z) j →
    ∃ h : atlasCoord seed.phi (seed.sky a b z) i ∈ seed.O i j,
      A.transition i j (⟨atlasCoord seed.phi (seed.sky a b z) i,h⟩, τ a b z i) =
        (atlasCoord seed.phi (seed.sky a b z) j, τ a b z j)

end ProjectiveTwistorEinsteinGerms.Cards
