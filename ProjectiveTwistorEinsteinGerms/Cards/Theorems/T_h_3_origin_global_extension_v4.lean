module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- After constructing Q from the compact sky, read the affine
calibration on that Q. Produce one supported presentation with all
moving actions, all transitions and all triples, with the two
base-identity comparisons. On its one initial fibre give actual
rooted comparisons in both directions, restricted from the supplied
single module, using the same operator maps as the comparisons. -/
def T_h_3_origin_global_extension_v4 : Prop :=
  ∀ {ι : Type} (O₀ : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 0 O₀ → OpIsLocallyStandardModuleAtV2 O₀ 0 →
    ∀ (Lam : ℂ) (lift : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
      let O1 := { O₀ with tau := lift }
      let C := opToCalibratedAffine O1
      IsCalibratedAffineObject Lam C →
      ∃ (N : ℕ) (O2 : IndependentOperatorTuple (Fin N))
        (h : CalibratedAffineHom ι (Fin N)) (g : CalibratedAffineHom (Fin N) ι),
        let D := opToCalibratedAffine O2
        IsIndependentOperatorObjectV2 Lam O2 ∧ h4HasOrder0SymbolLaw O2 ∧
        h4IsDarbouxCalibratedAffine D ∧ O2.e0 = C.e0 ∧ O2.beta0 = C.beta0 ∧
        h.base = id ∧ g.base = id ∧
        IsCalibratedAffineComparison C D h ∧ IsCalibratedAffineComparison D C g ∧
        CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq D D (h4CompAffHom C g h) (idCalibratedAffineHom D) ∧
        (let rt := fun (_ : MPt) i (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ O2.modDom 0 i
         ∃ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin N)
             (fun _ : MPt => O2) (fun _ => (0 : MPt)) rt,
           h4RootSliceStandardAtV1 Ct ∧ Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 ∧
           ∀ {α : Type} [Fintype α] {rs : MPt → ι → H3ModQ → Prop}
             (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs),
             h4RootSliceStandardAtV1 Cs →
             (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i ![q.1,q.2]) →
             Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
           ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → (Fin N))
             (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
             (R1 : H3OriginRefinementV4 Lam O1 ref1 U1) (R2 : H3OriginRefinementV4 Lam O2 ref2 U2)
             (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
             (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
             (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
             (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
             let C' := opToCalibratedAffine R1.object
             let D' := opToCalibratedAffine R2.object
             IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
             h4c2cIsQuantizedOperatorArrow R1.object R2.object 1 (fun _ => 1) id id hTo 1 kTo ∧
             h4c2cIsQuantizedOperatorArrow R2.object R1.object 1 (fun _ => 1) id id hFrom 1 kFrom ∧
             h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
             h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
             hTo.base = h.base ∧ hFrom.base = g.base ∧
             CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
               (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
             CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
               (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
             CalibratedAffineComparisonGermEq C' C'
               (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
             CalibratedAffineComparisonGermEq D' D'
               (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D') ∧
             ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
               (α' β' : Type) (fa : Fintype α') (fb : Fintype β'),
               letI := fa
               letI := fb
               let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
               let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
               ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
                 (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
                 (old1 : α' → α) (old2 : β' → (Fin N)),
                 let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
                   hTo0.symm ▸ N2
                 let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
                   hFrom0.symm ▸ N1
                 (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                 (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                 (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
                 (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
                 (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                 h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
                 IsCalibratedAffineComparison C' D' hTo ∧ IsCalibratedAffineComparison D' C' hFrom ∧
                 h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto ∧
                 h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom)

end ProjectiveTwistorEinsteinGerms.Cards
end
