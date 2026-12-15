module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-b2b1: Common-Refinement Conjugated Operator Maps
(`T_h_4c2c_common_refinement_op_conjugation_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing Clauses
(1)–(3) of `IsOpPhysicalComparisonV2` (sheaf-local `kOp2`, normalized unitary `TOp2` with
overlap descent, and triple associator descent) for the conjugated comparison on a common
refinement `(O1_C, O2_C)` induced from `c2 : O1_B → O2_B` via `O1.phiOp`/`O2.phiOp` (for ALL
`Lam : ℂ` including `Lam = 0`, zero `h4HasOrder0SymbolLaw`, zero raw `opModGen0`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c Helper 1D2b-b2b1: conjugated operator maps `kOp2` and normalized
unitaries `TOp2` on a common refinement `(O1_C, O2_C)` obeying Clauses (1)–(3). -/
def T_h_4c2c_common_refinement_op_conjugation_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {α₂ β₂ : Type} [Fintype α₂] [Fintype β₂]
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt},
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
    IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
    IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
    IsOpFiniteRefinementV2 O1 O1_C r1C → IsOpFiniteRefinementV2 O2 O2_C r2C →
    IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C c2.spin →
    (∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a))) →
    (∀ a, O1_C.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (O1_C.UOp a) (O1_B.UOp (p1B a))) →
    (∀ b, O2_C.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (O2_C.UOp b) (O2_B.UOp (p2B b))) →
    (∀ a1 a2, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.OOp a1 a2) (O1_B.OOp (p1B a1) (p1B a2) ∩
        O1.O3Op (r1B (p1B a1)) (r1C a1) (r1C a2) ∩ O1.O3Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2))) →
    (∀ a1 a2 a3, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.O3Op a1 a2 a3) (O1_B.O3Op (p1B a1) (p1B a2) (p1B a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1C a1) (r1C a2) (r1C a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2) (r1C a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1B (p1B a3)) (r1C a3))) →
    (∀ b1 b2, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.OOp b1 b2) (O2_B.OOp (p2B b1) (p2B b2)) ∧
      O2_C.OOp b1 b2 ⊆ O2.O3Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) ∩ O2.O3Op (r2C b1) (r2C b2) (r2B (p2B b2))) →
    (∀ b1 b2 b3, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.O3Op b1 b2 b3) (O2_B.O3Op (p2B b1) (p2B b2) (p2B b3)) ∧
      O2_C.O3Op b1 b2 b3 ⊆ O2.O4Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) (r2B (p2B b3)) ∩
        O2.O4Op (r2C b1) (r2C b2) (r2B (p2B b2)) (r2B (p2B b3)) ∩
        O2.O4Op (r2C b1) (r2C b2) (r2C b3) (r2B (p2B b3))) →
    (∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q))) →
    (∀ u v y2, y2 ∈ h2C.Vtgt v → AtlasInChart O1_C.OY (h2C.fInv (v, y2)) u →
      atlasCoord O1_C.phiY (h2C.fInv (v, y2)) u ∈ h2C.Vsrc u) →
    let kOp2 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b =>
      O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘ O1.phiOp (r1B (p1B a)) (r1C a)
    let TOp2 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
      let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
        (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
      let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
        (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
      f1ZProd 0 0 (O2.phiOp (r2C b1) (r2B (p2B b1)) (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
        (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2)))) dT
    (∀ i j, f1IsSheafLocalOpMap (O1_C.UOp i) (opCompDtgt O1_C O2_C h2C i j)
      (kOp2 i j) (opCompPhaseMap O1_C h2C i j)) ∧
    (∀ i1 i2 j1 j2,
      let Dov := opCompDov O1_C O2_C h2C i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp2 i1 i2 j1 j2) ∧ f1FirstUnitClass Dov (TOp2 i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp2 i1 i2 j1 j2)) (TOp2 i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp2 i1 i2 j1 j2) (f1ZAdjoint 0 (TOp2 i1 i2 j1 j2))) f1ZOne ∧
      ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O1_C.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1_C h2C i2 j2
          (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp2 i1 j1 (O1_C.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp2 i1 i2 j1 j2) (O2_C.phiOp j1 j2 (kOp2 i2 j2 P)))
              (f1ZAdjoint 0 (TOp2 i1 i2 j1 j2)))) ∧
    (∀ i1 i2 i3 j1 j2 j3,
      let D3 := opCompD3 O1_C O2_C h2C i1 i2 i3 j1 j2 j3
      f1ZEqOn D3 (f1ZProd 0 0 (f1ZProd 0 0 (TOp2 i1 i2 j1 j2) (O2_C.phiOp j1 j2 (TOp2 i2 i3 j2 j3)))
          (O2_C.COp j1 j2 j3))
        (f1ZProd 0 0 (kOp2 i1 j1 (O1_C.COp i1 i2 i3)) (TOp2 i1 i3 j1 j3)))

end ProjectiveTwistorEinsteinGerms.Cards

end
