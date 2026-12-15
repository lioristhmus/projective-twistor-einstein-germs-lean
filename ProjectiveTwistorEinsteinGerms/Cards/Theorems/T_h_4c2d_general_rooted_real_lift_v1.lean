module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1

/-!
# Appendix H.4 Helper Card 2C-b: Unconditional General Rooted Real-Structure Lift (`T_h_4c2d_general_rooted_real_lift_v1`)

Pure theorem-statement card (imports only registered `D_*` definitions) proving Part 2 of
Appendix H.4 Card 2C for every real cosmological constant `Λ : ℝ` (including `Λ = 0`, with zero
division by `Λ`, zero `h4HasOrder0SymbolLaw`, and zero raw `opModGen0` in hypotheses):

1. **(2b) General rooted lift on any `(O, C0)`**: for any real `Λ : ℝ`, any independently admitted
   `IsIndependentOperatorObjectV2 (Λ : ℂ) O`, any calibrated-affine reality involution
   `IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff`, and any sky-covering
   standard fixed-slice projective root atlas `C0`, unconditional existence of a symmetric finite
   refinement `(n, R, ref)` with involutive `chartSwap`, antilinearly conjugate `(Cbar, C)` root
   atlases, global `IsRootedOpRealStructureV1 R ...` lifting `J_aff`, full `Fin n × Fin n`-indexed
   `IsRootedOpPhysicalComparisonV1 (conjOpTuple R) R` extension (`spin = 1`), and strict `s ≠ 1`
   framing rigidity.
2. **(2c) Zero-`C0` direct-quantizer lift & `IsLorentzRealRecordPair` corollary**: starting solely
   from an abstract `IsCalibratedAffineObject (Λ : ℂ) C_aff` with `IsCalibratedAffineRealityInvolution`
   (or from a recovered Lorentz-real metric germ pair `IsLorentzRealRecordPair`), unconditional
   existence of the symmetric finite refinement `R` with global `IsRootedOpRealStructureV1` and
   full `IsRootedOpPhysicalComparisonV1` extension.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Helper 2C-b: unconditional global lift of calibrated-affine reality involutions and
Lorentz-real record pairs to `IsRootedOpRealStructureV1` on symmetric finite refinements for
every real `Λ : ℝ` (including `Λ = 0`). -/
def T_h_4c2d_general_rooted_real_lift_v1 : Prop :=
  -- (2b) Unconditional global existence lift on any rooted `(O, C0)` for any real `Λ : ℝ`.
  (∀ {Λ : ℝ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
      {J_aff : CalibratedAffineHom ι ι} {r0 : MPt → ι → H3ModQ → Prop}
      (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff →
      h4RootSliceStandardAtV1 C0 →
      (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ),
        P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
        (chartSwap : Fin n → Fin n)
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
        (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
        (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
        (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
        (comp_R : OpPhysicalComparison (Fin n) (Fin n))
        (γ : Type) (fγ : Fintype γ),
        letI := fγ
        let Rbar := conjOpTuple R
        let keep : MPt → Fin n → H3ModQ → Prop :=
          fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
        let keepBar : MPt → Fin n → H3ModQ → Prop :=
          fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
        ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar)
            (fun _ => (0 : MPt)) keepBar)
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R)
            (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep)
          (old : γ → α),
          (∀ a : γ, (0 : MPt) ∈ C0.X (old a)) ∧
          (conjCalibratedAffineHom J_aff_R).base 0 = 0 ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
          IsOpFiniteRefinementV2 O R ref ∧
          (∀ i, chartSwap (chartSwap i) = i) ∧
          h_to.base = id ∧ h_from.base = id ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧
          IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
            (h4CompAffHom (opToCalibratedAffine R) h_to h_from)
            (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R)
            (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
            (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R)
            (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
            (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O))
              (h4CompAffHom (opToCalibratedAffine O) h_from J_aff)
              (conjCalibratedAffineHom h_to)) ∧
          h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
          (∀ a : γ, Cbar.index a = C.index a ∧ C0.index (old a) = ref (C.index a) ∧
            Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧
            Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V a}) ∧
          Cbar.flat 0 ((false, false), false) f1CalibratedConePt = Rbar.coneFrame 0 ∧
          C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
            Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          (∀ (a : γ) (q : H3ModQ),
            (Cbar.line a).frame.line (0, q) 1 =
              star ((C.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
          (∀ (a : γ) (s : MPt) (v : OpModSec),
            Cbar.standard a s v = opModSecConj (C.standard a 0 (opModSecConj v))) ∧
          IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
          comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧
          comp_R.spin = 1 ∧
          (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
          (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
          (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
            IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R
              Cbar (h_eq.symm ▸ C)) ∧
          (∀ s : ℂ, s ≠ 1 →
            ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp
              (fun i v => opModSmul s (jMod i v)) Cbar C)) ∧
  -- (2c) Zero-`C0` direct-quantizer lift & source-side `IsLorentzRealRecordPair` corollary.
  ((∀ {Λ : ℝ} {ι : Type} {C_aff : CalibratedAffineTuple ι} {J_aff : CalibratedAffineHom ι ι},
      IsCalibratedAffineObject (Λ : ℂ) C_aff →
      IsCalibratedAffineRealityInvolution C_aff J_aff →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (chartSwap : Fin n → Fin n)
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
        (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
        (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
        (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
        (comp_R : OpPhysicalComparison (Fin n) (Fin n))
        (γ : Type) (fγ : Fintype γ),
        letI := fγ
        let Rbar := conjOpTuple R
        let keep : MPt → Fin n → H3ModQ → Prop :=
          fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
        let keepBar : MPt → Fin n → H3ModQ → Prop :=
          fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
        ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar)
            (fun _ => (0 : MPt)) keepBar)
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R)
            (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep),
          IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
          (∀ i, chartSwap (chartSwap i) = i) ∧
          h_to.base = id ∧ h_from.base = id ∧
          IsCalibratedAffineComparison C_aff (opToCalibratedAffine R) h_to ∧
          IsCalibratedAffineComparison (opToCalibratedAffine R) C_aff h_from ∧
          CalibratedAffineComparisonGermEq C_aff C_aff
            (h4CompAffHom (opToCalibratedAffine R) h_to h_from) (idCalibratedAffineHom C_aff) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R)
            (h4CompAffHom C_aff h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R)
            (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
            (h4CompAffHom (conjCalibratedAffineTuple C_aff)
              (h4CompAffHom C_aff h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
          h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
          (∀ a : γ, Cbar.index a = C.index a ∧ Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧
            Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V a}) ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
            Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
          comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
          (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
          (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
          (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
            IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R
              Cbar (h_eq.symm ▸ C))) ∧
    (∀ {Λ : ℝ} {ι : Type} {O : IndependentOperatorTuple ι} {g : MetricField},
      IsIndependentOperatorObjectV2 (Λ : ℂ) O →
      CalibratedAffineRecovers (opToCalibratedAffine O) g →
      IsLorentzRealRecordPair (Λ : ℂ)
        (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) →
      ∃ J_aff : CalibratedAffineHom ι ι,
        IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff ∧
        (∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (chartSwap : Fin n → Fin n)
          (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
          (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
          (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
          (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
          (comp_R : OpPhysicalComparison (Fin n) (Fin n))
          (γ : Type) (fγ : Fintype γ),
          letI := fγ
          let Rbar := conjOpTuple R
          let keep : MPt → Fin n → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
          let keepBar : MPt → Fin n → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
          ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar)
              (fun _ => (0 : MPt)) keepBar)
            (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R)
              (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep),
            IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧
            IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧
            IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
            IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
            comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
            (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
              IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R
                Cbar (h_eq.symm ▸ C))) ∧
        (∀ {α : Type} [Fintype α] {r0 : MPt → ι → H3ModQ → Prop}
          (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
          h4RootSliceStandardAtV1 C0 →
          (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ),
            P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) →
          ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
            (chartSwap : Fin n → Fin n) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
            (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
            (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
            (comp_R : OpPhysicalComparison (Fin n) (Fin n))
            (γ : Type) (fγ : Fintype γ),
            letI := fγ
            let Rbar := conjOpTuple R
            let keep : MPt → Fin n → H3ModQ → Prop :=
              fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
            let keepBar : MPt → Fin n → H3ModQ → Prop :=
              fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
            ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar)
                (fun _ => (0 : MPt)) keepBar)
              (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R)
                (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep),
              IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsOpFiniteRefinementV2 O R ref ∧
              IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
              comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
              (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
                IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R
                  Cbar (h_eq.symm ▸ C)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
