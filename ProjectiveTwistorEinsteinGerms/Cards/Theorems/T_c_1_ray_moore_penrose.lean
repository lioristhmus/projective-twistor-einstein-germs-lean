module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

open FixedTangent MvPolynomial
open scoped Matrix

def T_c_1_ray_moore_penrose.{u} : Prop :=
  ∀ (lower : C1HomogeneousPartial),
    (∀ (m : ℕ) (k : Index → ℂ) (a : Index) (_ha : k a = 1) (b : d5Hom m),
      wRayD k (appendixCRayMoorePenrose lower m k b).1 = ((m : ℂ) + 1) • b.1) ∧
    (∀ (m : ℕ) {X : Type u} [TopologicalSpace X] (k : X → Index → ℂ) (a : Index)
    (_ka : ∀ q, k q a = 1) (_hk : ∀ i, Continuous (fun q => k q i))
    (b : X → d5Hom m) (_hb : ∀ e : Index →₀ ℕ, Continuous (fun q => (b q).1.coeff e))
    (e : Index →₀ ℕ),
      Continuous (fun q => (appendixCRayMoorePenrose lower m (k q) (b q)).1.coeff e)) ∧
    (∀ (m : ℕ) (k : Index → ℂ) (a : Index) (_ha : k a = 1)
    (c : ℂ) (_hc : c ≠ 0),
      let D := appendixCNormalizedRayMatrix lower m k
      (c • Dᴴ) * (D * (c • Dᴴ))⁻¹ = Dᴴ * (D * Dᴴ)⁻¹)

end

end ProjectiveTwistorEinsteinGerms.Cards
