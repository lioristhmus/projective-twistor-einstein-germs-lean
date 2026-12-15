module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

/-!
# Canonical Affine Lift Recognition over `id` (`T_5_7_affine_canon_lift_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving the canonical recognition step
for Proposition 5.7: every independently admitted calibrated affine object `C : CalibratedAffineTuple ι`
(`IsCalibratedAffineObject Λ C`) recovering `g` admits a calibrated affine comparison over `id`
to any calibrated affine realization `C'` of a canonical ray object `S'` of `g`
(`IsCanonicalRayOf Λ g S'`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_5_7_affine_canon_lift_v1 : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι), IsCalibratedAffineObject Λ C →
    ∀ (g : MetricField), CalibratedAffineRecovers C g →
    ∀ (κ : Type), Fintype κ → ∀ (S' : RayTuple κ), IsRayObjectT Λ S' → IsCanonicalRayOf Λ g S' →
      ∀ (C' : CalibratedAffineTuple κ), IsCalibratedAffineObject Λ C' → CalibratedAffineRecovers C' g →
        match S' with
        | (U', O', phi', alpha', c', Q', _, _, _, _, _) =>
          (∀ j, C'.U j ⊆ U' j) →
          (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O' (Q' 0 ab1 ab2 z0) j →
            atlasCoord phi' (Q' 0 ab1 ab2 z0) j ∈ C'.U j) →
          C'.O = (fun i j => O' i j ∩ C'.U i ∩ (phi' i j) ⁻¹' C'.U j) →
          C'.phi = phi' → C'.alpha = alpha' → C'.c = c' →
          (∀ ab1 ab2 z, C'.Q 0 ab1 ab2 z = Q' 0 ab1 ab2 z) →
          (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O' phi' (C'.Q x ab1 ab2 z) (Q' x ab1 ab2 z)) →
          ∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C C' h ∧ h.base = id

end ProjectiveTwistorEinsteinGerms.Cards

end
