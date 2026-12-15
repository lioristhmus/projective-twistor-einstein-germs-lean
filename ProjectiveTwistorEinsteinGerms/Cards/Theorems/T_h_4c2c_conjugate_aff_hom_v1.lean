module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-b2a: Common-Refinement Conjugated Calibrated-Affine Arrow
(`T_h_4c2c_conjugate_aff_hom_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing the
common-refinement conjugated calibrated-affine physical arrow `h' : O1_C → O2_C` induced from a
comparison `c2 : O1_B → O2_B` and transition maps `p1B : Fin m → γ`, `p2B : Fin n → δ` across
an independently admitted pair `(O1, O2)` (for ALL `Lam : ℂ` including `Lam = 0`, zero
`h4HasOrder0SymbolLaw`, zero raw `opModGen0`):
- `h'.base = c2.affHom.base` and `IsCalibratedAffinePhysicalArrow ... h' c2.spin`;
- full source/target sky coverage on `O1_C.Q 0` and `O2_C.Q (c2.affHom.base 0)`;
- exact conjugated chart formulas for `h'.f`, `h'.fInv`, `h'.unit`, and `opCompPhaseMap`;
- exact `CalibratedAffineComparisonGermEq` with `h_from1C ∘ h2_O ∘ h_to2C`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c Helper 1D2b-b2a: common-refinement conjugated calibrated-affine
physical arrow with exact contact-unit, phase-intertwining, and germ-equivalence formulas. -/
def T_h_4c2c_conjugate_aff_hom_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {h_from1B : CalibratedAffineHom γ ι} {h_to2B : CalibratedAffineHom κ δ}
    {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h2_O : CalibratedAffineHom ι κ} {c2 : OpPhysicalComparison γ δ},
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
    IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
    IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
    IsOpFiniteRefinementV2 O1 O1_C r1C → IsOpFiniteRefinementV2 O2 O2_C r2C →
    h4HasLocalSkyModuleDataV1 O2 (c2.affHom.base 0) →
    h4HasLocalSkyModuleDataV1 O2_B (c2.affHom.base 0) →
    h4HasLocalSkyModuleDataV1 O2_C (c2.affHom.base 0) →
    h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0) →
    h4IsOpRefinementNear O2 O2_C r2C (c2.affHom.base 0) →
    (∀ᶠ x in 𝓝 (c2.affHom.base 0), h4MovingAffineClockAtV1 O2 x) →
    h_from1B.base = id → h_from1B.Vsrc = O1_B.UY → h_from1B.f = (fun p => (r1B p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O1) h_from1B →
    h_to2B.base = id → h_to2B.Vtgt = O2_B.UY → h_to2B.fInv = (fun p => (r2B p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_B) h_to2B →
    (∀ a b z j, AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) a b z) j ∈ h_to2B.Vsrc j) →
    h_from1C.base = id → h_from1C.Vsrc = O1_C.UY → h_from1C.f = (fun p => (r1C p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C →
    h_to2C.base = id → h_to2C.Vtgt = O2_C.UY → h_to2C.fInv = (fun p => (r2C p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C →
    (∀ a b z j, AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) a b z) j ∈ h_to2C.Vsrc j) →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2_O c2.spin →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi c2.affHom c2.spin →
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (c2.affHom, c2.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1B h2_O) h_to2B, c2.spin) →
    (∀ a b z, ∃ a' b' z', AtlasMapsTo O2_B.OY O2_B.phiY O1_B.OY O1_B.phiY c2.affHom.Vtgt c2.affHom.fInv
      (O2_B.Q (c2.affHom.base 0) a b z) (O1_B.Q 0 a' b' z')) →
    (∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a))) →
    (∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b))) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q x a b z) u →
      AtlasInChart O1_B.OY (O1_B.Q x a b z) (p1B u)) →
    (∀ᶠ x in 𝓝 (c2.affHom.base 0), ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v)) →
    (∀ a b z j, AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) a b z) j →
      atlasCoord O2_B.phiY (O2_B.Q (c2.affHom.base 0) a b z) j ∈ c2.affHom.Vtgt j) →
    (∀ a, O1_C.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (O1_C.UOp a) (O1_B.UOp (p1B a))) →
    (∀ b, O2_C.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (O2_C.UOp b) (O2_B.UOp (p2B b))) →
    let x2 := c2.affHom.base 0
    ∃ h' : CalibratedAffineHom (Fin m) (Fin n),
      h'.base = c2.affHom.base ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h' c2.spin ∧
      (∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u ∈ h'.Vsrc u) ∧
      (∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x2 a b z) v → atlasCoord O2_C.phiY (O2_C.Q x2 a b z) v ∈ h'.Vtgt v) ∧
      (∀ u v y, y ∈ h'.Vsrc u → AtlasInChart O2_C.OY (h'.f (u, y)) v →
        let y1B := O1.phiY (r1C u) (r1B (p1B u)) y
        AtlasInChart O2_B.OY (c2.affHom.f (p1B u, y1B)) (p2B v) ∧
        let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
        atlasCoord O2_C.phiY (h'.f (u, y)) v = O2.phiY (r2B (p2B v)) (r2C v) y2B ∧
        h'.unit u v y = O2.cY (r2B (p2B v)) (r2C v) y2B * c2.affHom.unit (p1B u) (p2B v) y1B * O1.cY (r1C u) (r1B (p1B u)) y) ∧
      (∀ u v y2, y2 ∈ h'.Vtgt v → AtlasInChart O1_C.OY (h'.fInv (v, y2)) u →
        let y2B := O2.phiY (r2C v) (r2B (p2B v)) y2
        y2B ∈ c2.affHom.Vtgt (p2B v) ∧ AtlasInChart O1_B.OY (c2.affHom.fInv (p2B v, y2B)) (p1B u) ∧
        atlasCoord O1_C.phiY (h'.fInv (v, y2)) u =
          O1.phiY (r1B (p1B u)) (r1C u) (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, y2B)) (p1B u)) ∧
        atlasCoord O1_C.phiY (h'.fInv (v, y2)) u ∈ h'.Vsrc u) ∧
      (∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
          (opCompDtgt O1_C O2_C h' u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
        ∀ q ∈ opCompDtgt O1_C O2_C h' u v,
          opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
            (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
            f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
              (opCompPhaseMap O1_C h' u v q) ∧
          opCompPhaseMap O1_C h' u v q =
            f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
              (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
                (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q))) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
        h' (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1C h2_O) h_to2C)

end ProjectiveTwistorEinsteinGerms.Cards

end
