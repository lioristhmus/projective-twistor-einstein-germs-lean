module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block C1a: Calibrated-Affine Open-Subchart Restriction, Compact Avoidance, and Comparison Composition (`T_h_4c1a_cal_restrict_and_comp_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out the
calibrated-affine atlas open-subchart restriction, compact sky-avoidance neighborhood, and
`h4CompAffHom` comparison-composition theorems used by Blocks C1b and C1.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block C1a: (1) open-subchart restriction of any calibrated affine object along
`ref : κ → ι` and open subsets `U' a ⊆ C.U (ref a)` covering `C.Q 0` with mutually inverse
`IsCalibratedAffineComparison`s over `id`; (2) compact sky-avoidance neighborhood in an atlas;
(3) composition of mutually inverse calibrated-affine comparisons over `id`. -/
def T_h_4c1a_cal_restrict_and_comp_v1 : Prop :=
  -- (1) Open-subchart restriction of a calibrated affine object and comparison C ↔ C'.
  (∀ (Lam : ℂ) (ι κ : Type) [Nonempty κ]
      (C : CalibratedAffineTuple ι) (ref : κ → ι) (U' : κ → Set P9Pt),
      IsCalibratedAffineObject Lam C →
      (∀ a, IsOpen (U' a)) →
      (∀ a, U' a ⊆ C.U (ref a)) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ a : κ, AtlasInChart C.O (C.Q 0 ab1 ab2 z) (ref a) ∧
          atlasCoord C.phi (C.Q 0 ab1 ab2 z) (ref a) ∈ U' a) →
      ∃ (C' : CalibratedAffineTuple κ)
        (h_to : CalibratedAffineHom ι κ) (h_from : CalibratedAffineHom κ ι)
        (W_cov : Set MPt),
        IsCalibratedAffineObject Lam C' ∧
        (h4IsDarbouxCalibratedAffine C → h4IsDarbouxCalibratedAffine C') ∧
        C'.U = U' ∧
        (∀ a b, C'.O a b = {y ∈ C.O (ref a) (ref b) | y ∈ U' a ∧ C.phi (ref a) (ref b) y ∈ U' b}) ∧
        (∀ a b, C'.phi a b = C.phi (ref a) (ref b)) ∧
        (∀ a, C'.alpha a = C.alpha (ref a)) ∧
        (∀ a b, C'.c a b = C.c (ref a) (ref b)) ∧
        (∀ a b, C'.a a b = C.a (ref a) (ref b)) ∧
        (∀ x ab1 ab2 z a, C'.tau x ab1 ab2 z a = C.tau x ab1 ab2 z (ref a)) ∧
        C'.e0 = C.e0 ∧ C'.beta0 = C.beta0 ∧
        W_cov ∈ 𝓝 (0 : MPt) ∧ IsOpen W_cov ∧
        (∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          (∃ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ∧
            AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
          (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
            AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
          (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
            AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
              atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a)) ∧
        (∀ (x : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ),
          (∃ a : κ, AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
            atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a) →
          (∃ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ∧
            AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
          (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
            AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
              atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a) ∧
          (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
            AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z))) ∧
        h_to.base = id ∧ h_from.base = id ∧
        (∀ i, h_to.Vsrc i = {y ∈ C.U i | ∃ a : κ, y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a}) ∧
        (∀ i a y, h_to.unit i a y = C.c i (ref a) y ∧ h_to.shift i a y = C.a i (ref a) y) ∧
        (∀ (p : ι × P9Pt) (q : κ × P9Pt),
          AtlasMapsTo C.O C.phi C'.O C'.phi h_to.Vsrc h_to.f p q ↔
            ∃ a y, y ∈ U' a ∧ AtlasSame C.O C.phi p (ref a, y) ∧ AtlasSame C'.O C'.phi (a, y) q) ∧
        IsCalibratedAffineComparison C C' h_to ∧
        IsCalibratedAffineComparison C' C h_from ∧
        CalibratedAffineComparisonGermEq C C
          (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C' C'
          (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C')) ∧
  -- (2) Compact avoidance neighborhood along a holomorphic sky family in an atlas.
  (∀ (ι : Type) (U : ι → Set P9Pt) (O : ι → ι → Set P9Pt)
      (phi : ι → ι → P9Pt → P9Pt) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt)
      (W_hol : Set MPt) (x0 : MPt) (ab1 ab2 : Bool)
      (K_z : Set (ℂ × ℂ)) (i : ι) (B : Set P9Pt),
      IsHoloAtlas 5 U O phi → IsOpen W_hol → x0 ∈ W_hol →
      IsAtlasHolOn O phi (W_hol ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 ab1 ab2 y.2) →
      IsCompact K_z → IsCompact B → B ⊆ U i →
      (∀ y ∈ B, ∀ z ∈ K_z, ¬ AtlasSame O phi (i, y) (Q x0 ab1 ab2 z)) →
      ∃ W : Set MPt, W ∈ 𝓝 x0 ∧ IsOpen W ∧ W ⊆ W_hol ∧
        ∀ x ∈ W, ∀ y ∈ B, ∀ z ∈ K_z, ¬ AtlasSame O phi (i, y) (Q x ab1 ab2 z)) ∧
  -- (3) Composition of mutually inverse calibrated-affine comparisons over id.
  (∀ (Lam : ℂ) (ι₁ ι₂ ι₃ : Type)
      (C1 : CalibratedAffineTuple ι₁) (C2 : CalibratedAffineTuple ι₂) (C3 : CalibratedAffineTuple ι₃)
      (h12 : CalibratedAffineHom ι₁ ι₂) (h21 : CalibratedAffineHom ι₂ ι₁)
      (h23 : CalibratedAffineHom ι₂ ι₃) (h32 : CalibratedAffineHom ι₃ ι₂),
      IsCalibratedAffineObject Lam C1 →
      IsCalibratedAffineObject Lam C2 →
      IsCalibratedAffineObject Lam C3 →
      h12.base = id → h21.base = id → h23.base = id → h32.base = id →
      IsCalibratedAffineComparison C1 C2 h12 →
      IsCalibratedAffineComparison C2 C1 h21 →
      IsCalibratedAffineComparison C2 C3 h23 →
      IsCalibratedAffineComparison C3 C2 h32 →
      CalibratedAffineComparisonGermEq C1 C1 (h4CompAffHom C2 h12 h21) (idCalibratedAffineHom C1) →
      CalibratedAffineComparisonGermEq C2 C2 (h4CompAffHom C1 h21 h12) (idCalibratedAffineHom C2) →
      CalibratedAffineComparisonGermEq C2 C2 (h4CompAffHom C3 h23 h32) (idCalibratedAffineHom C2) →
      CalibratedAffineComparisonGermEq C3 C3 (h4CompAffHom C2 h32 h23) (idCalibratedAffineHom C3) →
      let h13 := h4CompAffHom C2 h12 h23
      let h31 := h4CompAffHom C2 h32 h21
      h13.base = id ∧ h31.base = id ∧
      IsCalibratedAffineComparison C1 C3 h13 ∧
      IsCalibratedAffineComparison C3 C1 h31 ∧
      CalibratedAffineComparisonGermEq C1 C1 (h4CompAffHom C3 h13 h31) (idCalibratedAffineHom C1) ∧
      CalibratedAffineComparisonGermEq C3 C3 (h4CompAffHom C1 h31 h13) (idCalibratedAffineHom C3))

end ProjectiveTwistorEinsteinGerms.Cards

end
