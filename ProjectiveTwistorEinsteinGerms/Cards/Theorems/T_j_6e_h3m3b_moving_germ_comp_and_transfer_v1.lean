module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3m3b: Moving Refinement Germ-Composition Transitivity,
Congruence, and Source-`id` 2-Isomorphism Transfer (`T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`, single public `Prop`,
`set_option autoImplicit false`, zero division by `Λ`) exposing three moving germ-calculus
and operator-equivalence transfer primitives for `h3m3`:

1. **Moving 2-step refinement germ-composition transitivity**: if `hM ≃ h_to2M ∘ hO ∘ h_from1M`
   and `hF ≃ h_to2FM ∘ hM ∘ h_from1FM` along a 2-step finite refinement tower, then
   `hF ≃ h_to2F ∘ hO ∘ h_from1F`.
2. **Moving refinement-conjugation congruence**: if `h1 ≃ h2 : O1 → O2`, then
   `h_to2 ∘ h1 ∘ h_from1 ≃ h_to2 ∘ h2 ∘ h_from1`.
3. **Source-`id` 2-isomorphism transfer**: transfers `OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C`
   across a source-only `id` refinement `(O1_C, O2_C) → (O1_E, O2_C)` onto restricted arrows
   `h1_E, h2_E`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3m3b: moving 2-step refinement germ-composition transitivity, moving
refinement-conjugation congruence, and source-`id` `OpPhysicalHomEquivV2` transfer. -/
def T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1 : Prop :=
  -- (1) Moving 2-step refinement germ-composition transitivity.
  (∀ {Lam : ℂ} {ι κ αM βM αF βF : Type} [Fintype αM] [Fintype βM] [Fintype αF] [Fintype βF]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1M : IndependentOperatorTuple αM} {O2M : IndependentOperatorTuple βM}
      {O1F : IndependentOperatorTuple αF} {O2F : IndependentOperatorTuple βF}
      {r1M : αM → ι} {r2M : βM → κ} {p1 : αF → αM} {p2 : βF → βM}
      {h_from1M : CalibratedAffineHom αM ι} {h_to2M : CalibratedAffineHom κ βM}
      {h_from1FM : CalibratedAffineHom αF αM} {h_to2FM : CalibratedAffineHom βM βF}
      {h_from1F : CalibratedAffineHom αF ι} {h_to2F : CalibratedAffineHom κ βF}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {hO : CalibratedAffineHom ι κ} {hM : CalibratedAffineHom αM βM} {hF : CalibratedAffineHom αF βF}
      {s : FullSpinGroup.Spin},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1M → IsIndependentOperatorObjectV2 Lam O2M →
      IsIndependentOperatorObjectV2 Lam O1F → IsIndependentOperatorObjectV2 Lam O2F →
      IsOpFiniteRefinementV2 O1 O1M r1M → IsOpFiniteRefinementV2 O2 O2M r2M →
      IsOpFiniteRefinementV2 O1M O1F p1 → IsOpFiniteRefinementV2 O2M O2F p2 →
      IsOpFiniteRefinementV2 O1 O1F (r1M ∘ p1) → IsOpFiniteRefinementV2 O2 O2F (r2M ∘ p2) →
      h4HasLocalSkyModuleDataV1 O2 (hO.base 0) →
      h4HasLocalSkyModuleDataV1 O2M (hO.base 0) →
      h4HasLocalSkyModuleDataV1 O2F (hO.base 0) →
      h4IsOpRefinementNear O2 O2M r2M (hO.base 0) →
      h4IsOpRefinementNear O2M O2F p2 (hO.base 0) →
      h4IsOpRefinementNear O2 O2F (r2M ∘ p2) (hO.base 0) →
      h_from1M.base = id → h_from1M.Vsrc = O1M.UY → h_from1M.f = (fun p => (r1M p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1M) (opToCalibratedAffine O1) h_from1M →
      h_to2M.base = id → h_to2M.Vtgt = O2M.UY → h_to2M.fInv = (fun p => (r2M p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2M) h_to2M →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (hO.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (hO.base 0) a b z) j ∈ h_to2M.Vsrc j) →
      h_from1FM.base = id → h_from1FM.Vsrc = O1F.UY → h_from1FM.f = (fun p => (p1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1F) (opToCalibratedAffine O1M) h_from1FM →
      h_to2FM.base = id → h_to2FM.Vtgt = O2F.UY → h_to2FM.fInv = (fun p => (p2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O2M) (opToCalibratedAffine O2F) h_to2FM →
      (∀ a b z j, AtlasInChart O2M.OY (O2M.Q (hO.base 0) a b z) j →
        atlasCoord O2M.phiY (O2M.Q (hO.base 0) a b z) j ∈ h_to2FM.Vsrc j) →
      h_from1F.base = id → h_from1F.Vsrc = O1F.UY → h_from1F.f = (fun p => ((r1M ∘ p1) p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1F) (opToCalibratedAffine O1) h_from1F →
      h_to2F.base = id → h_to2F.Vtgt = O2F.UY → h_to2F.fInv = (fun p => ((r2M ∘ p2) p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2F) h_to2F →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (hO.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (hO.base 0) a b z) j ∈ h_to2F.Vsrc j) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho E phi psi hO s →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1M) (opToCalibratedAffine O2M)
        rho E phi psi hM s →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1F) (opToCalibratedAffine O2F)
        rho E phi psi hF s →
      (∀ a b z i, AtlasInChart O1M.OY (O1M.Q 0 a b z) i →
        atlasCoord O1M.phiY (O1M.Q 0 a b z) i ∈ hM.Vsrc i) →
      (∀ a b z j, AtlasInChart O2M.OY (O2M.Q (hO.base 0) a b z) j →
        atlasCoord O2M.phiY (O2M.Q (hO.base 0) a b z) j ∈ hM.Vtgt j) →
      (∀ a b z i, AtlasInChart O1F.OY (O1F.Q 0 a b z) i →
        atlasCoord O1F.phiY (O1F.Q 0 a b z) i ∈ hF.Vsrc i) →
      (∀ a b z j, AtlasInChart O2F.OY (O2F.Q (hO.base 0) a b z) j →
        atlasCoord O2F.phiY (O2F.Q (hO.base 0) a b z) j ∈ hF.Vtgt j) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1M) (opToCalibratedAffine O2M) hM
        (h4CompAffHom (opToCalibratedAffine O2)
          (h4CompAffHom (opToCalibratedAffine O1) h_from1M hO) h_to2M) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1F) (opToCalibratedAffine O2F) hF
        (h4CompAffHom (opToCalibratedAffine O2M)
          (h4CompAffHom (opToCalibratedAffine O1M) h_from1FM hM) h_to2FM) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1F) (opToCalibratedAffine O2F) hF
        (h4CompAffHom (opToCalibratedAffine O2)
          (h4CompAffHom (opToCalibratedAffine O1) h_from1F hO) h_to2F)) ∧
  -- (2) Moving refinement-conjugation congruence.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {r1 : α → ι} {r2 : β → κ}
      {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h1 h2 : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' r1 → IsOpFiniteRefinementV2 O2 O2' r2 →
      h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (r1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 →
      h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (r2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2 →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (h1.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (h1.base 0) a b z) j ∈ h_to2.Vsrc j) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho E phi psi h1 s →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho E phi psi h2 s →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2 →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
        (h4CompAffHom (opToCalibratedAffine O2)
          (h4CompAffHom (opToCalibratedAffine O1) h_from1 h1) h_to2)
        (h4CompAffHom (opToCalibratedAffine O2)
          (h4CompAffHom (opToCalibratedAffine O1) h_from1 h2) h_to2)) ∧
  -- (3) Source-id 2-isomorphism transfer.
  (∀ {Lam : ℂ} {m n : ℕ}
      {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)}
      {h1_E h2_E : CalibratedAffineHom (Fin m) (Fin n)},
      IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O1_E →
      IsIndependentOperatorObjectV2 Lam O2_C →
      IsOpFiniteRefinementV2 O1_C O1_E id →
      h4HasLocalSkyModuleDataV1 O2_C (c1_C.affHom.base 0) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
        rho E phi psi c1_C.affHom c1_C.spin →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
        rho E phi psi c2_C.affHom c2_C.spin →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
        rho E phi psi h1_E c1_C.spin →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
        rho E phi psi h2_E c2_C.spin →
      h1_E.base = c1_C.affHom.base →
      (∀ a, h1_E.Vsrc a ⊆ O1_E.UY a ∩ c1_C.affHom.Vsrc a) →
      (∀ b, h1_E.Vtgt b ⊆ O2_C.UY b ∩ c1_C.affHom.Vtgt b) →
      (∀ b w, w ∈ h1_E.Vtgt b →
        AtlasSame O1_C.OY O1_C.phiY (c1_C.affHom.fInv (b, w)) (h1_E.fInv (b, w))) →
      (∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY h1_E.Vsrc h1_E.f p q →
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1_C.affHom.Vsrc c1_C.affHom.f p q) →
      (∀ a b, h1_E.unit a b = c1_C.affHom.unit a b) →
      h2_E.base = c2_C.affHom.base →
      (∀ a, h2_E.Vsrc a ⊆ O1_E.UY a ∩ c2_C.affHom.Vsrc a) →
      (∀ b, h2_E.Vtgt b ⊆ O2_C.UY b ∩ c2_C.affHom.Vtgt b) →
      (∀ b w, w ∈ h2_E.Vtgt b →
        AtlasSame O1_C.OY O1_C.phiY (c2_C.affHom.fInv (b, w)) (h2_E.fInv (b, w))) →
      (∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY h2_E.Vsrc h2_E.f p q →
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2_C.affHom.Vsrc c2_C.affHom.f p q) →
      (∀ a b, h2_E.unit a b = c2_C.affHom.unit a b) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C) h1_E h2_E →
      OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C →
      OpPhysicalHomEquivV2 O1_E O2_C { c1_C with affHom := h1_E } { c2_C with affHom := h2_E })

end ProjectiveTwistorEinsteinGerms.Cards

end
