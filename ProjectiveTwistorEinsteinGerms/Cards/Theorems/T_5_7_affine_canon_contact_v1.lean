module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

/-!
# Canonical Contact Comparison for Independent Calibrated Affine Objects (`T_5_7_affine_canon_contact_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving that every independently admitted
calibrated affine object `C : CalibratedAffineTuple ι` (`IsCalibratedAffineObject Λ C`) recovering
metric germ `g` admits a fixed-mark contact biholomorphism `(V, W, f, bk)` over `id` onto any
canonical ray object `S'` of `g` (`IsCanonicalRayOf Λ g S'`), carrying every nearby complete sky
`C.Q x` onto `S'.Q x` in both directions while preserving the ordered rulings.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_5_7_affine_canon_contact_v1 : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
    IsCalibratedAffineObject Λ C →
    ∀ (g : MetricField), CalibratedAffineRecovers C g →
    ∀ (κ : Type) (S' : RayTuple κ),
      IsRayObjectT Λ S' → IsCanonicalRayOf Λ g S' →
      match S' with
      | (U', O', phi', alpha', _, Q', _, _, _, _, _) =>
        ∃ (V : ι → Set (Fin 5 → ℂ)) (W : κ → Set (Fin 5 → ℂ))
          (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (bk : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)),
          IsAtlasNbhd C.U C.O C.phi V {p | ∃ a b z, p = C.Q 0 a b z} ∧
          IsAtlasNbhd U' O' phi' W {q | ∃ a b z, q = Q' 0 a b z} ∧
          IsAtlasMapOn C.O C.phi O' phi' V f ∧ IsAtlasMapOn O' phi' C.O C.phi W bk ∧
          (∀ p q, AtlasMapsTo C.O C.phi O' phi' V f p q ↔ AtlasMapsTo O' phi' C.O C.phi W bk q p) ∧
          (∀ i y j, y ∈ V i → AtlasInChart O' (f (i, y)) j →
            ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, alpha' j (atlasCoord phi' (f (i, y)) j)
              (fderiv ℂ (fun u => atlasCoord phi' (f (i, u)) j) y v) = μ * C.alpha i y v) ∧
          ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
            let S := fun (a b : Bool) (z : ℂ × ℂ) =>
              Q' x (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)
            (∀ a b z,
              AtlasMapsTo C.O C.phi O' phi' V f (C.Q x a b z) (S a b z) ∧
              AtlasMapsTo O' phi' C.O C.phi W bk (S a b z) (C.Q x a b z)) ∧
            ∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
              P1P1Same (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2) d.1 d.2 w ∧
              AtlasMapsTo C.O C.phi O' phi' V f (C.Q x a b z) (Q' x d.1 d.2 w) ∧
              AtlasMapsTo O' phi' C.O C.phi W bk (Q' x d.1 d.2 w) (C.Q x a b z)

end ProjectiveTwistorEinsteinGerms.Cards

end
