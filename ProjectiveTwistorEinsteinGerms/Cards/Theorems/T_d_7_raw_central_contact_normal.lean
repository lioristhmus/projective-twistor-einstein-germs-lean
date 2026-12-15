module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The central Legendrian sky's contact normal sequence in every visible chart
and its naturality under the actual ambient and angular chart changes. -/
def T_d_7_raw_central_contact_normal : Prop :=
  ∀ (ι : Type) (seed : RawCentralContactSeed ι),
    (∀ (a b : Bool) (z : ℂ × ℂ) (A : ι), AtlasInChart seed.O (seed.sky a b z) A →
      let q := fun y => atlasCoord seed.phi (seed.sky a b y) A
      let d := (fderiv ℂ q z).toLinearMap
      let N := (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
      (∀ v, DifferentiableAt ℂ (fun y => seed.alpha A (q y) v) z) ∧
      (∀ v t, DifferentiableAt ℂ (fun y => formDeriv (seed.alpha A) (q y) v
        (fderiv ℂ q y t)) z) ∧
      ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧
        (∀ v, out ((LinearMap.range d).mkQ v) = seed.alpha A (q z) v) ∧
        ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ),
          (∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t,
            identify ⟨_, h⟩ t = formDeriv (seed.alpha A) (q z) v (d t)) ∧
          let incl := out.ker.subtype.comp identify.symm.toLinearMap
          Function.Injective incl ∧ LinearMap.range incl = out.ker) ∧
    (∀ (a b a' b' : Bool) (z z' : ℂ × ℂ) (A B : ι),
      P1P1Same a b z a' b' z' →
      AtlasInChart seed.O (seed.sky a b z) A → AtlasInChart seed.O (seed.sky a' b' z') B →
      let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
      let q := fun y => atlasCoord seed.phi (seed.sky a b y) A
      let q' := fun y => atlasCoord seed.phi (seed.sky a' b' y) B
      let d := fderiv ℂ (seed.phi A B) (q z)
      let T₁ := skyTangentRange seed.phi seed.sky a b z A
      let T₂ := skyTangentRange seed.phi seed.sky a' b' z' B
      h z = z' ∧ q z ∈ seed.O A B ∧ seed.phi A B (q z) = q' z' ∧
        (∀ t, fderiv ℂ q' z' (fderiv ℂ h z t) = d (fderiv ℂ q z t)) ∧
        (∃ normal : ((Fin 5 → ℂ) ⧸ T₁) →ₗ[ℂ] ((Fin 5 → ℂ) ⧸ T₂),
          ∀ v, normal (T₁.mkQ v) = T₂.mkQ (d v)) ∧
        (∀ v, seed.alpha B (q' z') (d v) = seed.c A B (q z) * seed.alpha A (q z) v) ∧
        ∀ v, seed.alpha A (q z) v = 0 → ∀ t,
          formDeriv (seed.alpha B) (q' z') (d v) (fderiv ℂ q' z' (fderiv ℂ h z t)) =
            seed.c A B (q z) * formDeriv (seed.alpha A) (q z) v (fderiv ℂ q z t))

end ProjectiveTwistorEinsteinGerms.Cards
