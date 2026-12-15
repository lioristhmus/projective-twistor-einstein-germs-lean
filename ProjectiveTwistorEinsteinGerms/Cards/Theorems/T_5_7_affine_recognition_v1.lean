module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

/-!
# Independent Recognition, Groupoid Structure, and Full Faithfulness on `ℭ_Λ` (`T_5_7_affine_recognition_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving the intrinsic category-theoretic
properties of the independent calibrated affine domain `ℭ_Λ` (Definition 5.6 / Proposition 5.7):

1. **Canonical recognition over `id`:** every independently admitted `C : CalibratedAffineTuple ι`
   (`IsCalibratedAffineObject Λ C`) recovering `g` admits a calibrated affine comparison over `id`
   to any calibrated affine realization `C'` of a canonical ray object `S'` of `g`
   (`IsCanonicalRayOf Λ g S'`).
2. **Groupoid laws on `ℭ_Λ`:** identity `idCalibratedAffineHom C`, composition of comparisons
   (`h13.base = h23.base ∘ h12.base`), and inversion of comparisons (exact `id` when `h12.base = id`).
3. **Full faithfulness at the fixed mark on `ℭ_Λ`:**
   - every calibrated affine comparison `h : C1 → C2` induces `IsFixedMarkIsometryVia h.base g1 g2`;
   - every `IsFixedMarkIsometryVia F g1 g2` lifts to a calibrated affine comparison `h : C1 → C2`
     with `h.base =ᶠ[𝓝 0] F`;
   - germ uniqueness: two comparisons `h1, h2 : C1 → C2` with `h1.base =ᶠ[𝓝 0] h2.base` satisfy
     `CalibratedAffineComparisonGermEq C1 C2 h1 h2`.
4. **Equivalence relation:** `CalibratedAffineComparisonGermEq C1 C2` is reflexive, symmetric, and
   transitive on valid calibrated affine comparisons.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_5_7_affine_recognition_v1 : Prop :=
  -- (1) Canonical recognition over `id` into any calibrated affine realization of a canonical ray object
  (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι), IsCalibratedAffineObject Λ C →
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
          ∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C C' h ∧ h.base = id) ∧
  -- (2) Groupoid laws on `ℭ_Λ`: identity, composition, and inversion
  ((∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C → IsCalibratedAffineComparison C C (idCalibratedAffineHom C)) ∧
    (∀ (Λ : ℂ) (ι κ μ : Type)
        (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ) (C3 : CalibratedAffineTuple μ),
      IsCalibratedAffineObject Λ C1 → IsCalibratedAffineObject Λ C2 → IsCalibratedAffineObject Λ C3 →
      ∀ (h12 : CalibratedAffineHom ι κ) (h23 : CalibratedAffineHom κ μ),
        IsCalibratedAffineComparison C1 C2 h12 → IsCalibratedAffineComparison C2 C3 h23 →
        ∃ h13 : CalibratedAffineHom ι μ,
          IsCalibratedAffineComparison C1 C3 h13 ∧ h13.base = h23.base ∘ h12.base ∧
          (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ),
            y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j →
            let w := atlasCoord C2.phi (h12.f (i, y)) j
            w ∈ h23.Vsrc j →
            y ∈ h13.Vsrc i ∧
            AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, w)) ∧
            ∀ (k : μ), AtlasInChart C3.O (h23.f (j, w)) k →
              AtlasInChart C3.O (h13.f (i, y)) k ∧
              h13.unit i k y = h23.unit j k w * h12.unit i j y ∧
              h13.shift i k y = (h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w)) ∧
    (∀ (Λ : ℂ) (ι κ : Type) (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ),
      IsCalibratedAffineObject Λ C1 → IsCalibratedAffineObject Λ C2 →
      ∀ h12 : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C1 C2 h12 →
        ∃ h21 : CalibratedAffineHom κ ι,
          IsCalibratedAffineComparison C2 C1 h21 ∧
          (fun x => h21.base (h12.base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
          (fun y => h12.base (h21.base y)) =ᶠ[𝓝 (0 : MPt)] id ∧
          (h12.base = id → h21.base = id) ∧
          h21.Vsrc = h12.Vtgt ∧ h21.Vtgt = h12.Vsrc ∧
          h21.f = h12.fInv ∧ h21.fInv = h12.f ∧
          (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ),
            y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j →
            let y' := atlasCoord C2.phi (h12.f (i, y)) j
            y' ∈ h12.Vtgt j →
            AtlasSame C1.O C1.phi (h21.f (j, y')) (i, y) ∧
            h21.unit j i y' * h12.unit i j y = 1 ∧
            (h21.unit j i y')⁻¹ * h12.shift i j y + h21.shift j i y' = 0))) ∧
  -- (3) Full faithfulness at the fixed mark on `ℭ_Λ`
  (∀ (Λ : ℂ) (ι κ : Type) (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ),
    IsCalibratedAffineObject Λ C1 → IsCalibratedAffineObject Λ C2 →
    ∀ (g1 g2 : MetricField), CalibratedAffineRecovers C1 g1 → CalibratedAffineRecovers C2 g2 →
      (∀ h : CalibratedAffineHom ι κ,
        IsCalibratedAffineComparison C1 C2 h → IsFixedMarkIsometryVia h.base g1 g2) ∧
      (∀ F : MPt → MPt, IsFixedMarkIsometryVia F g1 g2 →
        ∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C1 C2 h ∧ h.base =ᶠ[𝓝 (0 : MPt)] F) ∧
      (∀ h1 h2 : CalibratedAffineHom ι κ,
        IsCalibratedAffineComparison C1 C2 h1 → IsCalibratedAffineComparison C1 C2 h2 →
        h1.base =ᶠ[𝓝 (0 : MPt)] h2.base → CalibratedAffineComparisonGermEq C1 C2 h1 h2)) ∧
  -- (4) Equivalence relation properties of `CalibratedAffineComparisonGermEq`
  (∀ (Λ : ℂ) (ι κ : Type) (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ),
    IsCalibratedAffineObject Λ C1 → IsCalibratedAffineObject Λ C2 →
      (∀ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C1 C2 h →
        CalibratedAffineComparisonGermEq C1 C2 h h) ∧
      (∀ h1 h2 : CalibratedAffineHom ι κ,
        IsCalibratedAffineComparison C1 C2 h1 → IsCalibratedAffineComparison C1 C2 h2 →
        CalibratedAffineComparisonGermEq C1 C2 h1 h2 → CalibratedAffineComparisonGermEq C1 C2 h2 h1) ∧
      (∀ h1 h2 h3 : CalibratedAffineHom ι κ,
        IsCalibratedAffineComparison C1 C2 h1 → IsCalibratedAffineComparison C1 C2 h2 →
        IsCalibratedAffineComparison C1 C2 h3 →
        CalibratedAffineComparisonGermEq C1 C2 h1 h2 →
        CalibratedAffineComparisonGermEq C1 C2 h2 h3 →
        CalibratedAffineComparisonGermEq C1 C2 h1 h3))

end ProjectiveTwistorEinsteinGerms.Cards

end
