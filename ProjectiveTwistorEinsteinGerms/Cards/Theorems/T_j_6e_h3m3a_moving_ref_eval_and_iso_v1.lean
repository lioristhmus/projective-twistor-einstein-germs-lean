module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3m3a: Moving Refinement Evaluation, Source-`id` Transfer,
and Same-`(kOp, TOp, FMod)` 2-Isomorphism (`T_j_6e_h3m3a_moving_ref_eval_and_iso_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`, single public `Prop`,
`set_option autoImplicit false`, zero division by `Λ`) exposing four reusable moving
operator-refinement primitives for `h3m3` and downstream S4 H3 sub-cards:

1. **Moving intermediate refinement near `x2`**: lifts `h4IsOpRefinementNear O O_A rA x2` and
   `h4IsOpRefinementNear O O_C (rA ∘ pA) x2` to `h4IsOpRefinementNear O_A O_C pA x2` via `h_toA`.
2. **Moving refinement-composition evaluation**: evaluates `h.fInv` and `h.unit` at any point
   where `h` agrees as a germ with `h_to2 ∘ h_O ∘ h_from1`.
3. **Source-`id` refinement domain & module transfer**: transfers `opCompDtgt`, `opCompDov`,
   `opCompD3`, `OpCompModPair`, and `opCompModDovV2` across a source-only `id` refinement
   `(O1_C, O2_C) → (O1_E, O2_C)`.
4. **Same-`(kOp, TOp, FMod)` moving 2-isomorphism**: builds `OpPhysicalHomEquivV2 O1 O2 cA cB`
   (with `P = f1ZOne`) whenever `cA, cB` share `kOp`, `TOp`, `FMod`, `spin` and have germ-equal
   moving affine arrows at `x2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3m3a: moving intermediate refinement near `x2`, refinement-composition `fInv`/`unit`
evaluation, source-`id` domain/module transfer, and same-`(kOp, TOp, FMod)` 2-isomorphism. -/
def T_j_6e_h3m3a_moving_ref_eval_and_iso_v1 : Prop :=
  -- (1) Moving intermediate refinement near x2.
  (∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
      {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α}
      {O_C : IndependentOperatorTuple β}
      {rA : α → ι} {pA : β → α} {h_toA : CalibratedAffineHom ι α} {x2 : MPt},
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 Lam O_A →
      IsIndependentOperatorObjectV2 Lam O_C →
      IsOpFiniteRefinementV2 O_A O_C pA →
      h4HasLocalSkyModuleDataV1 O_A x2 →
      h4HasLocalSkyModuleDataV1 O_C x2 →
      h4IsOpRefinementNear O O_A rA x2 →
      h4IsOpRefinementNear O O_C (rA ∘ pA) x2 →
      h_toA.Vtgt = O_A.UY →
      h_toA.fInv = (fun p => (rA p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O_A) h_toA →
      h4IsOpRefinementNear O_A O_C pA x2) ∧
  -- (2) Moving refinement-composition fInv and unit evaluation.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {r1 : α → ι} {r2 : β → κ}
      {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h_O : CalibratedAffineHom ι κ} {h : CalibratedAffineHom α β} {s : FullSpinGroup.Spin},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' r1 → IsOpFiniteRefinementV2 O2 O2' r2 →
      h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (r1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 →
      h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (r2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho E phi psi h_O s →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2')
        rho E phi psi h s →
      ∀ {W : α → Set P9Pt},
        (∀ p q, AtlasIn O1'.OY O1'.phiY W p →
          (AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h.Vsrc h.f p q ↔
            AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY
              (h4CompAffHom (opToCalibratedAffine O2)
                (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).Vsrc
              (h4CompAffHom (opToCalibratedAffine O2)
                (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).f p q)) →
        (∀ i1 i2 j y1 y2, y1 ∈ h.Vsrc i1 →
          y2 ∈ (h4CompAffHom (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).Vsrc i2 →
          AtlasIn O1'.OY O1'.phiY W (i1, y1) → AtlasSame O1'.OY O1'.phiY (i1, y1) (i2, y2) →
          AtlasInChart O2'.OY (h.f (i1, y1)) j →
          AtlasInChart O2'.OY ((h4CompAffHom (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).f (i2, y2)) j →
          (h4CompAffHom (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).unit i2 j y2 *
            O1'.cY i1 i2 y1 = h.unit i1 j y1) →
        ∀ {a : α} {b : β} {y w : P9Pt} {i0 : ι} {y0 : P9Pt},
          y ∈ h.Vsrc a → w ∈ h.Vtgt b → w ∈ h_to2.Vsrc (r2 b) →
          AtlasIn O1'.OY O1'.phiY W (a, y) →
          y0 ∈ h_O.Vsrc i0 → AtlasSame O1.OY O1.phiY (r1 a, y) (i0, y0) →
          (AtlasSame O1'.OY O1'.phiY (h.fInv (b, w)) (a, y) ↔
            AtlasSame O2.OY O2.phiY (h_O.f (i0, y0)) (r2 b, w)) ∧
          (AtlasSame O2.OY O2.phiY (h_O.f (i0, y0)) (r2 b, w) →
            h.unit a b y = h_O.unit i0 (r2 b) y0 * O1.cY (r1 a) i0 y)) ∧
  -- (3) Source-id refinement domain and module transfer.
  (∀ {Lam : ℂ} {m n : ℕ}
      {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {cC : OpPhysicalComparison (Fin m) (Fin n)} {hE : CalibratedAffineHom (Fin m) (Fin n)},
      IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O1_E →
      IsIndependentOperatorObjectV2 Lam O2_C →
      IsOpFiniteRefinementV2 O1_C O1_E id →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
        rho E phi psi cC.affHom cC.spin →
      hE.base = cC.affHom.base →
      (∀ a, hE.Vsrc a ⊆ O1_E.UY a ∩ cC.affHom.Vsrc a) →
      (∀ b, hE.Vtgt b ⊆ O2_C.UY b ∩ cC.affHom.Vtgt b) →
      (∀ b w, w ∈ hE.Vtgt b →
        AtlasSame O1_C.OY O1_C.phiY (cC.affHom.fInv (b, w)) (hE.fInv (b, w))) →
      (∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f p q →
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f p q) →
      (∀ a b, hE.unit a b = cC.affHom.unit a b) →
      (∀ a b q, q ∈ opCompDtgt O1_E O2_C hE a b →
        q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧
        opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q) ∧
      (∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_C hE a1 a2 b1 b2 →
        q ∈ opCompDov O1_C O2_C cC.affHom a1 a2 b1 b2) ∧
      (∀ a1 a2 a3 b1 b2 b3 q, q ∈ opCompD3 O1_E O2_C hE a1 a2 a3 b1 b2 b3 →
        q ∈ opCompD3 O1_C O2_C cC.affHom a1 a2 a3 b1 b2 b3) ∧
      (∀ a b Ws Wt, OpCompModPair O1_E O2_C hE a b Ws Wt →
        OpCompModPair O1_C O2_C cC.affHom a b Ws Wt) ∧
      (∀ a1 a2 b1 b2, opCompModDovV2 O1_E O2_C hE a1 a2 b1 b2 ⊆
        opCompModDovV2 O1_C O2_C cC.affHom a1 a2 b1 b2)) ∧
  -- (4) Same-(kOp, TOp, FMod, spin) moving 2-isomorphism.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {cA cB : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => cA.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (cA.affHom.base 0) →
      cB.affHom.base 0 = cA.affHom.base 0 → cB.spin = cA.spin →
      cB.kOp = cA.kOp → cB.TOp = cA.TOp → cB.FMod = cA.FMod →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cA Cs Ct →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho E phi psi cB.affHom cB.spin →
      (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
        atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ cB.affHom.Vsrc i) →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (cA.affHom.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) a b z) j ∈ cB.affHom.Vtgt j) →
      (∀ a b z, ∃ a' b' z', AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY cB.affHom.Vtgt cB.affHom.fInv
        (O2.Q (cA.affHom.base 0) a b z) (O1.Q 0 a' b' z')) →
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        cA.affHom cB.affHom →
      OpPhysicalHomEquivV2 O1 O2 cA cB)

end ProjectiveTwistorEinsteinGerms.Cards

end
