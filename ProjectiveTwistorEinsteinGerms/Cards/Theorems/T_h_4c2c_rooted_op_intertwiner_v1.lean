module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block C2c: Operator Intertwiner, Overlap Descent, Exact Counit Uniqueness, and
Equivalence Relation for Arbitrary Operator Comparisons (`T_h_4c2c_rooted_op_intertwiner_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out the
framing-independent operator half of H.4 physical Hom faithfulness with ZERO `h4HasOrder0SymbolLaw`
hypothesis and ZERO raw `opModGen0` frame assumption (manuscript H.4 L4756):

1. **Operator intertwiner & overlap descent**: given any two `OpPhysicalComparison` tuples `c1, c2`
   between independent operator objects `O1, O2` whose underlying calibrated affine full-spin arrows
   agree as germs, there exist a sky-covering conic open germ neighborhood `W_op i j` (on which
   `opCompPhaseMap`, preimage coordinates, and contact units coincide) and normalized unitaries
   `P i j` intertwining `c2.kOp = Ad(P) ∘ c1.kOp` and descending across pairwise overlaps
   `c2.TOp * O2.phiOp(P) = P * c1.TOp`.
2. **Exact counit uniqueness**: any two normalized comparison isomorphisms `P, P'` between
   `c1` and `c2` agree on a sky-covering conic open germ neighborhood `W_eq i j`.
3. **Equivalence relation**: `OpPhysicalHomEquivV2` is reflexive, symmetric, and transitive on
   arbitrary comparisons satisfying the framing-independent operator/module clauses (hence in
   particular on `IsRootedOpPhysicalComparisonV1`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c: framing-independent operator intertwiner & overlap descent, exact
normalized-unitary counit uniqueness, and reflexivity/symmetry/transitivity of
`OpPhysicalHomEquivV2`. -/
def T_h_4c2c_rooted_op_intertwiner_v1 : Prop :=
  -- (1) Operator intertwiner `P i j` and overlap descent `c2.TOp * O2.phiOp(P) = P * c1.TOp`.
  (∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
      (c1 c2 : OpPhysicalComparison ι κ),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c1.affHom c1.spin →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c2.affHom c2.spin →
      (∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
        AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1' ab2' z') j →
        ∀ t' : ℂ, t' ≠ 0 →
          f1ContactToPhase
            (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1' ab2' z') j) t' ∈ O2.UOp j) →
      (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
        (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j)) →
      (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c2.affHom i j)
        (c2.kOp i j) (opCompPhaseMap O1 c2.affHom i j)) →
      (∀ i1 i2 j1 j2,
        let Dov := opCompDov O1 O2 c1.affHom i1 i2 j1 j2
        f1ZIsAnalytic 0 Dov (c1.TOp i1 i2 j1 j2) ∧
        f1FirstUnitClass Dov (c1.TOp i1 i2 j1 j2) ∧
        f1ZEqOn Dov
          (f1ZProd 0 0 (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2)) (c1.TOp i1 i2 j1 j2)) f1ZOne ∧
        f1ZEqOn Dov
          (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2))) f1ZOne ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
          Set.MapsTo (fun q =>
            opCompPhaseMap O1 c1.affHom i2 j2
              (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (c1.kOp i1 j1 (O1.phiOp i1 i2 A))
              (f1ZProd m 0
                (f1ZProd 0 m (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c1.kOp i2 j2 A)))
                (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2)))) →
      (∀ i1 i2 j1 j2,
        let Dov := opCompDov O1 O2 c2.affHom i1 i2 j1 j2
        f1ZIsAnalytic 0 Dov (c2.TOp i1 i2 j1 j2) ∧
        f1FirstUnitClass Dov (c2.TOp i1 i2 j1 j2) ∧
        f1ZEqOn Dov
          (f1ZProd 0 0 (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2)) (c2.TOp i1 i2 j1 j2)) f1ZOne ∧
        f1ZEqOn Dov
          (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2))) f1ZOne ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
          Set.MapsTo (fun q =>
            opCompPhaseMap O1 c2.affHom i2 j2
              (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (c2.kOp i1 j1 (O1.phiOp i1 i2 A))
              (f1ZProd m 0
                (f1ZProd 0 m (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c2.kOp i2 j2 A)))
                (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2)))) →
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        (c1.affHom, c1.spin) (c2.affHom, c2.spin) →
      ∃ (W_op : ι → κ → Set F1PhasePt) (P : ι → κ → F1ZSym),
        (∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) ∧
          W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
          (∀ q ∈ W_op i j,
            opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q) ∧
          (∀ q ∈ W_op i j,
            let y' := f1PhaseToContact q
            let y1 := atlasCoord O1.phiY (c1.affHom.fInv (j, y')) i
            let y2 := atlasCoord O1.phiY (c2.affHom.fInv (j, y')) i
            y2 = y1 ∧ c2.affHom.unit i j y1 = c1.affHom.unit i j y1)) ∧
        (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
          t' ≠ 0 →
          let p := O1.Q 0 ab1 ab2 z
          let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
          AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
          atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i →
          atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
          atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j →
          atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
          f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_op i j) ∧
        (∀ i j,
          f1ZIsAnalytic 0 (W_op i j) (P i j) ∧
          f1FirstUnitClass (W_op i j) (P i j) ∧
          f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne ∧
          f1ZEqOn (W_op i j) (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne ∧
          ∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
            Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (c2.kOp i j A)
                (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j)))) ∧
        (∀ i1 i2 j1 j2,
          let W_ov : Set F1PhasePt :=
            {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 |
              q ∈ W_op i1 j1 ∧
              f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
          f1ZEqOn W_ov
            (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2)))
            (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)))) ∧
  -- (2) Exact normalized-unitary counit uniqueness on a sky-covering conic open neighborhood.
  (∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
      (c1 c2 : OpPhysicalComparison ι κ) (P P' : ι → κ → F1ZSym),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c1.affHom c1.spin →
      (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
        (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j)) →
      OpNormalizedCompIsoV2 O1 O2 c1 c2 P →
      OpNormalizedCompIsoV2 O1 O2 c1 c2 P' →
      ∃ W_eq : ι → κ → Set F1PhasePt,
        (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
          W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
          f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
        (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
          t' ≠ 0 →
          let p := O1.Q 0 ab1 ab2 z
          let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
          AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
          atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i →
          atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
          atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j →
          atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
          f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_eq i j)) ∧
  -- (3) Reflexivity, symmetry, and transitivity of `OpPhysicalHomEquivV2`.
  ((∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
      (c : OpPhysicalComparison ι κ),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c.affHom c.spin →
      OpIsLocallyStandardModuleAtV2 O2 (c.affHom.base 0) →
      (∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
        AtlasInChart O2.OY (O2.Q (c.affHom.base 0) ab1' ab2' z') j →
        ∀ t' : ℂ, t' ≠ 0 →
          f1ContactToPhase
            (atlasCoord O2.phiY (O2.Q (c.affHom.base 0) ab1' ab2' z') j) t' ∈ O2.UOp j) →
      (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c.affHom i j)
        (c.kOp i j) (opCompPhaseMap O1 c.affHom i j)) →
      (∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c.affHom i1 i2 j1 j2) (c.TOp i1 i2 j1 j2)) →
      (∀ i j W_src W_tgt, OpCompModPair O1 O2 c.affHom i j W_src W_tgt →
        ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c.FMod i j v)) →
      OpPhysicalHomEquivV2 O1 O2 c c) ∧
   (∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
      (c1 c2 : OpPhysicalComparison ι κ),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c1.affHom c1.spin →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c2.affHom c2.spin →
      OpIsLocallyStandardModuleAtV2 O2 (c1.affHom.base 0) →
      (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
        (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j)) →
      (∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c1.affHom i1 i2 j1 j2) (c1.TOp i1 i2 j1 j2)) →
      (∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c2.affHom i1 i2 j1 j2) (c2.TOp i1 i2 j1 j2)) →
      (∀ i j W_src W_tgt, OpCompModPair O1 O2 c1.affHom i j W_src W_tgt →
        ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c1.FMod i j v)) →
      (∀ i j W_src W_tgt, OpCompModPair O1 O2 c2.affHom i j W_src W_tgt →
        ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v)) →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
   (∀ {Lam : ℂ} {ι κ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
      (c1 c2 c3 : OpPhysicalComparison ι κ),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c1.affHom c1.spin →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c2.affHom c2.spin →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c3.affHom c3.spin →
      OpIsLocallyStandardModuleAtV2 O2 (c1.affHom.base 0) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
        AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
        atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ c2.affHom.Vsrc i) →
      (∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
        AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) ab1' ab2' z') j →
        atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) ab1' ab2' z') j ∈ c2.affHom.Vtgt j ∧
        ∀ t' : ℂ, t' ≠ 0 →
          f1ContactToPhase
            (atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) ab1' ab2' z') j) t' ∈ O2.UOp j) →
      (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
        (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j)) →
      (∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c1.affHom i1 i2 j1 j2) (c1.TOp i1 i2 j1 j2)) →
      (∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c2.affHom i1 i2 j1 j2) (c2.TOp i1 i2 j1 j2)) →
      (∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c3.affHom i1 i2 j1 j2) (c3.TOp i1 i2 j1 j2)) →
      (∀ i j W_src W_tgt, OpCompModPair O1 O2 c1.affHom i j W_src W_tgt →
        ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c1.FMod i j v)) →
      (∀ i j W_src W_tgt, OpCompModPair O1 O2 c2.affHom i j W_src W_tgt →
        ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v)) →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      OpPhysicalHomEquivV2 O1 O2 c2 c3 →
      OpPhysicalHomEquivV2 O1 O2 c1 c3))

end ProjectiveTwistorEinsteinGerms.Cards

end
