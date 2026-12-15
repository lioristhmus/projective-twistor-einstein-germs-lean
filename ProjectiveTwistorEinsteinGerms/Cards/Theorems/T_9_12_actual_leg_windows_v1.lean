module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Select the actual forward and reverse windows through each original angular
point. Keep *every* original root reading it. Each of the two normalized
isomorphisms is evaluated on its own full diagonal with its own middle label. -/
def T_9_12_actual_leg_windows_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0}
    {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0}
    (L : J6eFixedMarkLegData Lam O1 O2),
  IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
  IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT L →
  let CO₁' := opToCalibratedAffine L.srcObj
  let CO₂' := opToCalibratedAffine L.tgtObj
  h.base 0 = 0 ∧ g.base 0 = 0 ∧
  j6eRefRootSliceAnchoredTo L.srcRef oldS L.N1 ∧
  j6eRefRootSliceAnchoredTo L.tgtRef oldT L.N2 ∧
  ∃ (hTo0 : L.cTo.affHom.base 0 = 0) (hFrom0 : L.cFrom.affHom.base 0 = 0),
    IsRootedOpPhysicalComparisonV1 L.srcObj L.tgtObj 1 (fun _ => 1) id id
      L.cTo L.N1 (hTo0.symm ▸ L.N2) ∧
    IsRootedOpPhysicalComparisonV1 L.tgtObj L.srcObj 1 (fun _ => 1) id id
      L.cFrom L.N2 (hFrom0.symm ▸ L.N1) ∧
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := L.cTo.affHom) (k := L.cTo.kOp)
        L.N1 (hTo0.symm ▸ L.N2),
      h4GluedSliceWindowSlitMarkComparisonV1 R L.cTo.FMod) ∧
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := L.cFrom.affHom) (k := L.cFrom.kOp)
        L.N2 (hFrom0.symm ▸ L.N1),
      h4GluedSliceWindowSlitMarkComparisonV1 R L.cFrom.FMod) ∧
    -- Explicit literal roundtrip normalized 2-isomorphisms on refined (R, S)
    ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
      (outer : Fin p → Fin L.m) (mid : Fin p → Fin L.n)
      (W : Fin L.m → Set P9Pt) (Z : Fin L.n → Set P9Pt)
      (P Q : Fin L.m → Fin L.n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
      (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
      let cR : OpPhysicalComparison (Fin p) (Fin p) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
          fun a b q => L.cFrom.kOp (mid b) (outer b) (L.cTo.kOp (outer a) (mid b) q), TR,
          fun a b v => L.cFrom.FMod (mid b) (outer b) (L.cTo.FMod (outer a) (mid b) v)⟩
      let cS : OpPhysicalComparison (Fin p) (Fin p) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
          fun a b q => L.cTo.kOp (outer b) (mid b) (L.cFrom.kOp (mid a) (outer b) q), TS,
          fun a b v => L.cTo.FMod (outer b) (mid b) (L.cFrom.FMod (mid a) (outer b) v)⟩
      IsOpFiniteRefinementV2 L.srcObj R outer ∧ IsOpFiniteRefinementV2 L.tgtObj S mid ∧
      IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
      IsAtlasNbhd CO₁'.U CO₁'.O CO₁'.phi W {q | ∃ a b z, q = CO₁'.Q 0 a b z} ∧
      IsAtlasNbhd CO₂'.U CO₂'.O CO₂'.phi Z {q | ∃ a b z, q = CO₂'.Q 0 a b z} ∧
      (∀ b c,
        h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 L.srcObj L.tgtObj L.cTo.affHom L.cFrom.affHom W b c ∩
            opCompPhaseMap L.tgtObj L.cFrom.affHom c b ⁻¹'
              h4RoundtripPhaseSideV1 L.tgtObj L.srcObj L.cFrom.affHom L.cTo.affHom Z c b)
          (L.cFrom.kOp c b ∘ L.cTo.kOp b c) (P b c) ∧
        h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 L.tgtObj L.srcObj L.cFrom.affHom L.cTo.affHom Z c b ∩
            opCompPhaseMap L.srcObj L.cTo.affHom b c ⁻¹'
              h4RoundtripPhaseSideV1 L.srcObj L.tgtObj L.cTo.affHom L.cFrom.affHom W b c)
          (L.cTo.kOp b c ∘ L.cFrom.kOp c b) (Q b c)) ∧
      OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
      OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
      (∀ a b, UR a b = f1ZProd 0 0
        (L.cFrom.kOp (mid b) (outer b) (f1ZProd 0 0
          (f1ZAdjoint 0 (L.tgtObj.COp (mid b) (mid b) (mid b)))
          (f1ZAdjoint 0 (L.cTo.TOp (outer b) (outer a) (mid b) (mid b)))))
        (P (outer b) (mid b))) ∧
      (∀ a b, US a b = f1ZProd 0 0
        (L.cTo.kOp (outer b) (mid b) (f1ZProd 0 0
          (f1ZAdjoint 0 (L.srcObj.COp (outer b) (outer b) (outer b)))
          (f1ZAdjoint 0 (L.cFrom.TOp (mid b) (mid a) (outer b) (outer b)))))
        (Q (outer b) (mid b))) ∧
      j3RelativeLTMatrix (h4IdOpComparison R 1) cR = 1 ∧
      j3RelativeLTMatrix (h4IdOpComparison S 1) cS = 1 ∧
      ∀ (s t : Bool) (z : ℂ × ℂ), ∃ (a b : Fin p) (u v : ℂ × ℂ),
        let i := outer a
        let j := mid b
        P1P1Same s t z (L.srcObj.modPatch i).1 (L.srcObj.modPatch i).2 u ∧
        h912ActualLabelV1 L.srcObj R outer i a u u ∧
        h912ActualLabelV1 L.tgtObj S mid j b v v ∧
        h912ActualPhasePairV1 L.srcObj L.tgtObj L.cTo L.cFrom W Z i j u v ∧
        h912ActualModuleArrowV1 L.srcObj L.tgtObj L.cTo L.N1 (hTo0.symm ▸ L.N2) i j u v ∧
        h912ActualModuleArrowV1 L.tgtObj L.srcObj L.cFrom L.N2 (hFrom0.symm ▸ L.N1) j i v u ∧
        h912ActualIdentityV1 R cR UR a u ∧ h912ActualIdentityV1 S cS US b v ∧
        (∃ (c : α₀) (q : H3ModQ), 0 ∈ oldS.atlas.X c ∧ q ∈ oldS.atlas.V c ∧
          P1P1Same s t z (O1.modPatch (oldS.atlas.index c)).1
            (O1.modPatch (oldS.atlas.index c)).2 (q 0,q 1) ∧
          h912ActualLabelV1 O1 L.srcObj L.srcRef (oldS.atlas.index c) i (q 0,q 1) u) ∧
        (∀ (c : α₀) (q : H3ModQ), 0 ∈ oldS.atlas.X c → q ∈ oldS.atlas.V c →
          P1P1Same s t z (O1.modPatch (oldS.atlas.index c)).1
            (O1.modPatch (oldS.atlas.index c)).2 (q 0,q 1) →
          h912ActualLabelV1 O1 L.srcObj L.srcRef (oldS.atlas.index c) i (q 0,q 1) u) ∧
        (∃ (d : β₀) (w : H3ModQ), 0 ∈ oldT.atlas.X d ∧ w ∈ oldT.atlas.V d ∧
          P1P1Same (L.tgtObj.modPatch j).1 (L.tgtObj.modPatch j).2 v (O2.modPatch (oldT.atlas.index d)).1
            (O2.modPatch (oldT.atlas.index d)).2 (w 0,w 1) ∧
          h912ActualLabelV1 O2 L.tgtObj L.tgtRef (oldT.atlas.index d) j (w 0,w 1) v) ∧
        (∀ (d : β₀) (w : H3ModQ), 0 ∈ oldT.atlas.X d → w ∈ oldT.atlas.V d →
          P1P1Same (L.tgtObj.modPatch j).1 (L.tgtObj.modPatch j).2 v (O2.modPatch (oldT.atlas.index d)).1
            (O2.modPatch (oldT.atlas.index d)).2 (w 0,w 1) →
          h912ActualLabelV1 O2 L.tgtObj L.tgtRef (oldT.atlas.index d) j (w 0,w 1) v)

end ProjectiveTwistorEinsteinGerms.Cards

end
