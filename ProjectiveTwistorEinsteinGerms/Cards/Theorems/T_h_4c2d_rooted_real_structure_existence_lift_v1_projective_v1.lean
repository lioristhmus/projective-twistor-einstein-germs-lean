module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

/-!
# Appendix H.4 Block C2d: Rooted Real-Structure Inhabitation, Global Existence Lift,
Global Transport, Moving-Point Real Composition, and Passive-Family Compatibility
(`T_h_4c2d_rooted_real_structure_existence_lift_v1`)

Pure statement card (imports ONLY registered `D_*` cards; zero `T_*`/`C_*`/`S_*` imports; pure
rooted predicates, zero `h4HasOrder0SymbolLaw`, zero raw `opModGen0`, zero division by `Λ`;
manuscript Theorem H.4 L4705 & L4760, Theorem 9.10 L1970 & L1976, Theorem G.5 L4508–4535):

1. **Inhabitation on `O_flat` (`Λ = 0`):** Explicitly constructs antilinearly conjugate standard
   slit-projective root calibration atlases `(Cbar_flat, C_flat)` and inhabits
   `IsRootedOpRealStructureV1` directly on `O_flat` (`chartSwap (a, b) = (b, a)`), together with
   its full `P1P1Chart × P1P1Chart` `IsRootedOpPhysicalComparisonV1` extension (`spin = 1`) and
   strict `s ≠ 1` framing rigidity.
2. **Antilinear conjugation functor & unconditional global existence lift:**
   - `IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O)`
     and explicit antilinearly conjugate root calibration atlas `C0bar` on `conjOpTuple O`
     (including `h1GermAngularReadV1` reading conjugation);
   - For ANY real `Λ : ℝ` (including `Λ = 0`), ANY `IsIndependentOperatorObjectV2 (Λ : ℂ) O` with
     `IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff` and sky-covering standard
     root atlas `C0`: constructs a symmetric finite refinement `R : IndependentOperatorTuple (Fin n)`
     with involutive `chartSwap`, antilinearly conjugate `(Cbar, C)` restricting `C0`, global
     `IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C` lifting `J_aff`, full
     `Fin n × Fin n`-indexed `IsRootedOpPhysicalComparisonV1 (conjOpTuple R) R` extension (`spin = 1`),
     and strict `s ≠ 1` framing rigidity;
   - Zero-`C0` direct-quantizer and source-side `IsLorentzRealRecordPair` corollaries.
3. **Global transport, moving-point real-compatible composition, and passive-family compatibility:**
   - Global transport of `IsRootedOpRealStructureV1` across fixed-mark inverse equivalences onto a
     symmetric finite refinement `R2` lifting the transported reality involution `J_aff2`, with
     strict `s ≠ 1` framing rigidity and gauge-uniqueness up to `RootedOpRealNormalizedIsoV1`
     (including sky-covering `P`-uniqueness);
   - Moving-point composition closure of `IsRealCompatibleOpComparisonV1` for arbitrary
     `IsCalibratedAffinePhysicalArrow` comparisons (no `base 0 = 0` or `HasFDerivAt base id 0`
     assumption, preserving central Spin `(-1, -1) ≠ 1` and `¬ OpPhysicalHomEquivV2 c13 c13_cent`);
   - Pointwise / bounded-family real-structure lift over a general passive holomorphic base `B`
     (with gauge-uniqueness and cross-fiber real-compatible faithfulness) and directly on
     `H1BoundedIndependentFamilyRelativeV1` fibers.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2d: inhabitation of `IsRootedOpRealStructureV1` on `O_flat` (`Λ = 0`),
antilinear conjugation functor, unconditional global existence lift from any
`IsCalibratedAffineRealityInvolution` / `IsLorentzRealRecordPair`, global transport & gauge-uniqueness,
moving-point real-compatible composition (retaining central Spin `(-1, -1)`), and passive-parameter /
bounded-family real-structure compatibility. -/
def T_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1 : Prop :=
  -- (1) Inhabitation of `IsRootedOpRealStructureV1` on `O_flat` (`Λ = 0`) with explicit
  --     antilinearly conjugate `(Cbar_flat, C_flat)`, full `P1P1Chart × P1P1Chart` rooted
  --     comparison extension (`spin = 1`), and strict `s ≠ 1` framing rigidity.
  (∃ (O_flat : IndependentOperatorTuple P1P1Chart)
      (J_aff : CalibratedAffineHom P1P1Chart P1P1Chart)
      (JOp : P1P1Chart → F1ZSym → F1ZSym)
      (TOp : P1P1Chart → P1P1Chart → F1ZSym)
      (ZOp : P1P1Chart → F1ZSym)
      (jMod : P1P1Chart → OpModSec → OpModSec)
      (comp_flat : OpPhysicalComparison P1P1Chart P1P1Chart),
      let Obar := conjOpTuple O_flat
      let chartSwap : P1P1Chart → P1P1Chart := fun p => (p.2, p.1)
      let keep : MPt → P1P1Chart → H3ModQ → Prop :=
        fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_flat.modDom 0 i
      let keepBar : MPt → P1P1Chart → H3ModQ → Prop :=
        fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Obar.modDom 0 i
      ∃ (Cbar_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => Obar)
          (fun _ => (0 : MPt)) keepBar)
        (C_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => O_flat)
          (fun _ => (conjCalibratedAffineHom J_aff).base 0) keep),
        (conjCalibratedAffineHom J_aff).base 0 = 0 ∧
        IsIndependentOperatorObjectV2 0 O_flat ∧
        IsIndependentOperatorObjectV2 0 Obar ∧
        h4RootSliceStandardAtV1 Cbar_flat ∧ h4RootSliceStandardAtV1 C_flat ∧
        (∀ a : P1P1Chart, Cbar_flat.index a = a ∧ C_flat.index a = a ∧
          Cbar_flat.X a = Set.univ ∧ C_flat.X a = Set.univ ∧
          Cbar_flat.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_flat.V a}) ∧
        Cbar_flat.flat 0 ((false, false), false) f1CalibratedConePt = Obar.coneFrame 0 ∧
        C_flat.flat 0 ((false, false), false) f1CalibratedConePt = O_flat.coneFrame 0 ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
          Cbar_flat.flat 0 I z = star (C_flat.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (∀ (a : P1P1Chart) (q : H3ModQ),
          (Cbar_flat.line a).frame.line (0, q) 1 =
            star ((C_flat.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (a : P1P1Chart) (s : MPt) (v : OpModSec),
          Cbar_flat.standard a s v = opModSecConj (C_flat.standard a 0 (opModSecConj v))) ∧
        IsRootedOpRealStructureV1 O_flat J_aff chartSwap JOp TOp ZOp jMod Cbar_flat C_flat ∧
        comp_flat.affHom = conjCalibratedAffineHom J_aff ∧
        comp_flat.spin = 1 ∧
        (∀ i, comp_flat.kOp i (chartSwap i) = JOp i ∧ comp_flat.FMod i (chartSwap i) = jMod i) ∧
        (∀ i j, comp_flat.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
        (∀ h_eq : comp_flat.affHom.base 0 = (conjCalibratedAffineHom J_aff).base 0,
          IsRootedOpPhysicalComparisonV1 Obar O_flat 1 (fun _ => 1) id id comp_flat
            Cbar_flat (h_eq.symm ▸ C_flat)) ∧
        (∀ s : ℂ, s ≠ 1 →
          ¬ IsRootedOpRealStructureV1 O_flat J_aff chartSwap JOp TOp ZOp
            (fun i v => opModSmul s (jMod i v)) Cbar_flat C_flat)) ∧
  -- (2) Antilinear conjugation functor, unconditional global existence lift on any rooted
  --     `(O, C0)` (for any real `Λ : ℝ`, incl. `Λ = 0`), zero-`C0` direct-quantizer lift,
  --     and source-side `IsLorentzRealRecordPair` corollary.
  (-- (2a) Antilinear conjugation functor on `IsIndependentOperatorObjectV2` and root atlases.
   (∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι},
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O)) ∧
   (∀ {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
      {r0 : MPt → ι → H3ModQ → Prop}
      (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
      h4RootSliceStandardAtV1 C0 →
      (∀ a : α, (0 : MPt) ∈ C0.X a) →
      let Obar := conjOpTuple O
      let r0bar : MPt → ι → H3ModQ → Prop :=
        fun _ i q => r0 0 i ![star (q 1), star (q 0)]
      ∃ C0bar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => Obar) (fun _ => (0 : MPt)) r0bar,
        h4RootSliceStandardAtV1 C0bar ∧
        (∀ a : α, C0bar.index a = C0.index a ∧ C0bar.X a = Set.univ ∧
          C0bar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C0.V a}) ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
          C0bar.flat 0 I z = star (C0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
          C0bar.flat 0 ((false, false), false) f1CalibratedConePt = Obar.coneFrame 0) ∧
        (∀ (a : α) (q : H3ModQ),
          (C0bar.line a).frame.line (0, q) 1 =
            star ((C0.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (a : α) (s : MPt) (v : OpModSec),
          C0bar.standard a s v = opModSecConj (C0.standard a 0 (opModSecConj v))) ∧
        (∀ (a : α) (s : MPt) (hs : s ∈ C0bar.X a) (p : (ℂ × ℂ) × ℂ)
          (hp : p ∈ h1SymbolCone (C0bar.V a))
          (v : H1RootGermRepV1 Obar 0 (C0bar.index a) p),
          v.W ⊆ h1SymbolCone (C0bar.V a) →
          h1GermAngularReadV1 (C0bar.line a) s hs p hp (Quot.mk _ v) =
            star ((C0.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
              opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2)))) ∧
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
                  Cbar (h_eq.symm ▸ C)))))) ∧
  -- (3) Global transport of `IsRootedOpRealStructureV1` with gauge-uniqueness, moving-point
  --     composition of `IsRealCompatibleOpComparisonV1` (retaining central Spin `(-1, -1)`),
  --     and passive-parameter / `H1BoundedIndependentFamilyRelativeV2` compatibility.
  (-- (3a) Global transport across fixed-mark inverse equivalences onto a symmetric finite
   --      refinement `R2`, lifting `J_aff2` with strict `s ≠ 1` rigidity and gauge-uniqueness up to
   --      `RootedOpRealNormalizedIsoV1` (plus sky-covering `P`-uniqueness).
   (∀ {Λ : ℝ} {ι κ α₁ β₁ β₂ : Type}
      [Fintype α₁] [Fintype β₁] [Fintype β₂]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {J_aff1 : CalibratedAffineHom ι ι} {c1 : ι → ι}
      {JOp1 : ι → F1ZSym → F1ZSym} {TOp1 : ι → ι → F1ZSym}
      {ZOp1 : ι → F1ZSym} {jMod1 : ι → OpModSec → OpModSec}
      {c12 : OpPhysicalComparison ι κ} {c21 : OpPhysicalComparison κ ι}
      {rbar1 r1 : MPt → ι → H3ModQ → Prop} {r2_0 : MPt → κ → H3ModQ → Prop}
      (Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => conjOpTuple O1)
        (fun _ => (0 : MPt)) rbar1)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O1)
        (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r1)
      (C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2) (fun _ => (0 : MPt)) r2_0),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O1 →
      IsIndependentOperatorObjectV2 (Λ : ℂ) O2 →
      IsRootedOpRealStructureV1 O1 J_aff1 c1 JOp1 TOp1 ZOp1 jMod1 Cbar1 C1 →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) c12.affHom →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O1) c21.affHom →
      (fun x => c21.affHom.base (c12.affHom.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      (fun x => c12.affHom.base (c21.affHom.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      h4RootSliceStandardAtV1 C2_0 →
      (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (j : κ) (q : H3ModQ),
        P1P1Same a b z (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1) ∧ r2_0 0 j q) →
      let J_aff2 : CalibratedAffineHom κ κ :=
        h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O1))
          (h4CompAffHom (opToCalibratedAffine O1) c21.affHom J_aff1)
          (conjCalibratedAffineHom c12.affHom)
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J_aff2 ∧
      (IsRealLorentzSpin c12.spin → IsRealCompatibleOpComparisonV1 O1 O2 J_aff1 J_aff2 c12) ∧
      (IsRealLorentzSpin c21.spin → IsRealCompatibleOpComparisonV1 O2 O1 J_aff2 J_aff1 c21) ∧
      ∃ (n : ℕ) (R2 : IndependentOperatorTuple (Fin n)) (ref2 : Fin n → κ)
        (chartSwap2 : Fin n → Fin n)
        (h_to2 : CalibratedAffineHom κ (Fin n)) (h_from2 : CalibratedAffineHom (Fin n) κ)
        (J_aff_R2 : CalibratedAffineHom (Fin n) (Fin n))
        (JOp2 : Fin n → F1ZSym → F1ZSym) (TOp2 : Fin n → Fin n → F1ZSym)
        (ZOp2 : Fin n → F1ZSym) (jMod2 : Fin n → OpModSec → OpModSec)
        (comp_R2 : OpPhysicalComparison (Fin n) (Fin n))
        (γ : Type) (fγ : Fintype γ),
        letI := fγ
        let R2bar := conjOpTuple R2
        let keep2 : MPt → Fin n → H3ModQ → Prop :=
          fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.modDom 0 a
        let keep2Bar : MPt → Fin n → H3ModQ → Prop :=
          fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2bar.modDom 0 a
        ∃ (Cbar_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2bar)
            (fun _ => (0 : MPt)) keep2Bar)
          (C_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2)
            (fun _ => (conjCalibratedAffineHom J_aff_R2).base 0) keep2)
          (old2 : γ → β₂),
          (∀ a : γ, (0 : MPt) ∈ C2_0.X (old2 a)) ∧
          (conjCalibratedAffineHom J_aff_R2).base 0 = 0 ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) R2 ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) R2bar ∧
          IsOpFiniteRefinementV2 O2 R2 ref2 ∧
          (∀ i, chartSwap2 (chartSwap2 i) = i) ∧
          h_to2.base = id ∧ h_from2.base = id ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine R2) h_to2 ∧
          IsCalibratedAffineComparison (opToCalibratedAffine R2) (opToCalibratedAffine O2) h_from2 ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O2) (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine R2) h_to2 h_from2)
            (idCalibratedAffineHom (opToCalibratedAffine O2)) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R2) (opToCalibratedAffine R2)
            (h4CompAffHom (opToCalibratedAffine O2) h_from2 h_to2)
            (idCalibratedAffineHom (opToCalibratedAffine R2)) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R2)
            (conjCalibratedAffineTuple (opToCalibratedAffine R2)) J_aff_R2
            (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O2))
              (h4CompAffHom (opToCalibratedAffine O2) h_from2 J_aff2)
              (conjCalibratedAffineHom h_to2)) ∧
          h4RootSliceStandardAtV1 Cbar_R2 ∧ h4RootSliceStandardAtV1 C_R2 ∧
          (∀ a : γ, Cbar_R2.index a = C_R2.index a ∧ C2_0.index (old2 a) = ref2 (C_R2.index a) ∧
            Cbar_R2.X a = Set.univ ∧ C_R2.X a = Set.univ ∧
            Cbar_R2.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_R2.V a}) ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
            Cbar_R2.flat 0 I z = star (C_R2.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          IsRootedOpRealStructureV1 R2 J_aff_R2 chartSwap2 JOp2 TOp2 ZOp2 jMod2 Cbar_R2 C_R2 ∧
          comp_R2.affHom = conjCalibratedAffineHom J_aff_R2 ∧ comp_R2.spin = 1 ∧
          (∀ i, comp_R2.kOp i (chartSwap2 i) = JOp2 i ∧ comp_R2.FMod i (chartSwap2 i) = jMod2 i) ∧
          (∀ i j, comp_R2.TOp i j (chartSwap2 i) (chartSwap2 j) = TOp2 i j) ∧
          (∀ h_eq : comp_R2.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2).base 0,
            IsRootedOpPhysicalComparisonV1 R2bar R2 1 (fun _ => 1) id id comp_R2
              Cbar_R2 (h_eq.symm ▸ C_R2)) ∧
          (∀ s : ℂ, s ≠ 1 →
            ¬ IsRootedOpRealStructureV1 R2 J_aff_R2 chartSwap2 JOp2 TOp2 ZOp2
              (fun i v => opModSmul s (jMod2 i v)) Cbar_R2 C_R2) ∧
          -- Gauge-uniqueness up to `RootedOpRealNormalizedIsoV1` (with sky-covering `P`-uniqueness).
          (∀ {J_aff_R2' : CalibratedAffineHom (Fin n) (Fin n)}
            {JOp2' : Fin n → F1ZSym → F1ZSym} {TOp2' : Fin n → Fin n → F1ZSym}
            {ZOp2' : Fin n → F1ZSym} {jMod2' : Fin n → OpModSec → OpModSec}
            {comp_R2' : OpPhysicalComparison (Fin n) (Fin n)}
            (C_R2' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2)
              (fun _ => (conjCalibratedAffineHom J_aff_R2').base 0) keep2),
            (∀ h0 : (conjCalibratedAffineHom J_aff_R2).base 0 =
                (conjCalibratedAffineHom J_aff_R2').base 0, h0 ▸ C_R2 = C_R2') →
            IsRootedOpRealStructureV1 R2 J_aff_R2' chartSwap2 JOp2' TOp2' ZOp2' jMod2' Cbar_R2 C_R2' →
            comp_R2'.affHom = conjCalibratedAffineHom J_aff_R2' → comp_R2'.spin = 1 →
            (∀ i, comp_R2'.kOp i (chartSwap2 i) = JOp2' i ∧ comp_R2'.FMod i (chartSwap2 i) = jMod2' i) →
            (∀ i j, comp_R2'.TOp i j (chartSwap2 i) (chartSwap2 j) = TOp2' i j) →
            (∀ h_eq' : comp_R2'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2').base 0,
              IsRootedOpPhysicalComparisonV1 R2bar R2 1 (fun _ => 1) id id comp_R2'
                Cbar_R2 (h_eq'.symm ▸ C_R2')) →
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R2)
              (conjCalibratedAffineTuple (opToCalibratedAffine R2)) J_aff_R2 J_aff_R2' →
            ∃ P : Fin n → F1ZSym,
              RootedOpRealNormalizedIsoV1 R2 chartSwap2 J_aff_R2 J_aff_R2'
                JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' P ∧
              ∀ P' : Fin n → F1ZSym,
                RootedOpRealNormalizedIsoV1 R2 chartSwap2 J_aff_R2 J_aff_R2'
                  JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' P' →
                let J_rev := conjCalibratedAffineHom J_aff_R2
                let J_rev' := conjCalibratedAffineHom J_aff_R2'
                ∃ W_eq : Fin n → Set F1PhasePt,
                  (∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧
                    W_eq i ⊆ opCompDtgt R2bar R2 J_rev i (chartSwap2 i) ∩
                      opCompDtgt R2bar R2 J_rev' i (chartSwap2 i) ∧
                    f1ZEqOn (W_eq i) (P' i) (P i)) ∧
                  (∀ (i : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ)
                      (t' : ℂ), t' ≠ 0 →
                    AtlasInChart R2bar.OY (R2bar.Q 0 ab1 ab2 z) i →
                    AtlasInChart R2.OY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) →
                    atlasCoord R2bar.phiY (R2bar.Q 0 ab1 ab2 z) i ∈ J_rev.Vsrc i →
                    atlasCoord R2bar.phiY (R2bar.Q 0 ab1 ab2 z) i ∈ J_rev'.Vsrc i →
                    atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) ∈ J_rev.Vtgt (chartSwap2 i) →
                    atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) ∈ J_rev'.Vtgt (chartSwap2 i) →
                    AtlasMapsTo R2bar.OY R2bar.phiY R2.OY R2.phiY J_rev.Vsrc J_rev.f
                      (R2bar.Q 0 ab1 ab2 z) (R2.Q 0 ab1' ab2' z') →
                    AtlasMapsTo R2bar.OY R2bar.phiY R2.OY R2.phiY J_rev'.Vsrc J_rev'.f
                      (R2bar.Q 0 ab1 ab2 z) (R2.Q 0 ab1' ab2' z') →
                    f1ContactToPhase (atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i)) t' ∈
                      W_eq i))) ∧
   -- (3b) Moving-point composition closure of `IsRealCompatibleOpComparisonV1` for arbitrary
   --      `IsCalibratedAffinePhysicalArrow` comparisons (no `base 0 = 0` or `HasFDerivAt base id 0`),
   --      preserving central Spin `(-1, -1) ≠ 1`.
   (∀ {Lam : ℂ} {ι κ μ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O3 : IndependentOperatorTuple μ}
      {rho2 rho3 rho13 : ℝ}
      {E2 E3 E13 : Point → Matrix Index Index ℂ}
      {phi2 psi2 phi3 psi3 phi13 psi13 : Point → Point}
      {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ} {J3 : CalibratedAffineHom μ μ}
      {c12 : OpPhysicalComparison ι κ} {c23 : OpPhysicalComparison κ μ}
      {c13 : OpPhysicalComparison ι μ}
      (Ω₂ : Set MPt) (W2 : κ → Set P9Pt),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      let C3 := opToCalibratedAffine O3
      let C2b := conjCalibratedAffineTuple C2
      let C3b := conjCalibratedAffineTuple C3
      let x2 : MPt := c12.affHom.base 0
      let hL23 : CalibratedAffineHom κ μ := h4CompAffHom C3 c23.affHom J3
      let hR23 : CalibratedAffineHom κ μ := h4CompAffHom C2b J2 (conjCalibratedAffineHom c23.affHom)
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      IsCalibratedAffineRealityInvolution C1 J1 →
      IsCalibratedAffineRealityInvolution C2 J2 →
      IsCalibratedAffineRealityInvolution C3 J3 →
      IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 c12.affHom c12.spin →
      IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 c23.affHom c23.spin →
      IsCalibratedAffinePhysicalArrow C1 C3 rho13 E13 phi13 psi13 c13.affHom c13.spin →
      IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c12 →
      IsRealCompatibleOpComparisonV1 O2 O3 J2 J3 c23 →
      c13.spin = c23.spin * c12.spin →
      CalibratedAffineComparisonGermEq C1 C3 c13.affHom (h4CompAffHom C2 c12.affHom c23.affHom) →
      -- Analytic-continuation base domain containing both `0` and displaced `x2 = c12.affHom.base 0`,
      -- displaced-sky atlas neighborhood `W2` covering `C2.Q x2` where `J3 ∘ c23` matches `c23̄ ∘ J2`,
      -- and target displaced-sky coverage of `J3.Vsrc`.
      IsOpen Ω₂ → IsPreconnected Ω₂ → (0 : MPt) ∈ Ω₂ → x2 ∈ Ω₂ →
      AnalyticOnNhd ℂ hL23.base Ω₂ → AnalyticOnNhd ℂ hR23.base Ω₂ →
      IsAtlasNbhd C2.U C2.O C2.phi W2 {p | ∃ ab1 ab2 z, p = C2.Q x2 ab1 ab2 z} →
      (∀ p : κ × P9Pt, AtlasIn C2.O C2.phi W2 p →
        AtlasIn C2.O C2.phi hL23.Vsrc p ∧ AtlasIn C2.O C2.phi hR23.Vsrc p) →
      (∀ (p : κ × P9Pt) (q : μ × P9Pt), AtlasIn C2.O C2.phi W2 p →
        (AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hL23.Vsrc hL23.f p q ↔
          AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hR23.Vsrc hR23.f p q)) →
      (∀ (i i2 : κ) (j : μ) (y y2 : P9Pt),
        y ∈ hL23.Vsrc i → y2 ∈ hR23.Vsrc i2 →
        AtlasIn C2.O C2.phi W2 (i, y) → AtlasSame C2.O C2.phi (i, y) (i2, y2) →
        AtlasInChart C3b.O (hL23.f (i, y)) j → AtlasInChart C3b.O (hR23.f (i2, y2)) j →
        hR23.unit i2 j y2 * C2.c i i2 y = hL23.unit i j y ∧
        (hR23.unit i2 j y2)⁻¹ * C2.a i i2 y + hR23.shift i2 j y2 = hL23.shift i j y) →
      IsAtlasNbhd C3.U C3.O C3.phi J3.Vsrc {p | ∃ ab1 ab2 z, p = C3.Q (c13.affHom.base 0) ab1 ab2 z} →
      let c13_cent : OpPhysicalComparison ι μ := { c13 with spin := FullSpinGroup.central * c13.spin }
      IsRealCompatibleOpComparisonV1 O1 O3 J1 J3 c13 ∧
      IsRealCompatibleOpComparisonV1 O1 O3 J1 J3 c13_cent ∧
      FullSpinGroup.central ≠ 1 ∧
      ¬ OpPhysicalHomEquivV2 O1 O3 c13 c13_cent) ∧
   -- (3c) Pointwise / bounded-family real-structure compatibility over a passive holomorphic base `B`
   --      and directly on `H1BoundedIndependentFamilyRelativeV2` fibers.
   ((∀ {B ι α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
      (S : Set B) (Λ : B → ℝ) (O : B → IndependentOperatorTuple ι)
      {keep : B → ι → H3ModQ → Prop}
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) O (fun _ => (0 : MPt)) keep)
      (J_aff : B → CalibratedAffineHom ι ι),
      (∀ b ∈ S, IsIndependentOperatorObjectV2 (Λ b : ℂ) (O b)) →
      (∀ b ∈ S, IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O b)) (J_aff b)) →
      (∀ b ∈ S, ∀ a : α, b ∈ C.X a → ∀ W : Set H3ModQ, IsOpen W → W ⊆ C.V a →
        (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModIsAnalytic 0 (h1SymbolCone W) (C.standard a b v)) ∧
        (∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModEqOn (h1SymbolCone W) (C.standard a b (opModSmul c v))
            (opModSmul c (C.standard a b v)))) →
      (∀ b ∈ S, ∀ (a' b' : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ),
        P1P1Same a' b' z ((O b).modPatch i).1 ((O b).modPatch i).2 (q 0, q 1) ∧ keep b i q) →
      (∀ b ∈ S,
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
          let keepR : MPt → Fin n → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
          let keepRBar : MPt → Fin n → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
          ∃ (Cbar_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar)
              (fun _ => (0 : MPt)) keepRBar)
            (C_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R)
              (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keepR)
            (old : γ → α),
            IsIndependentOperatorObjectV2 (Λ b : ℂ) R ∧
            IsOpFiniteRefinementV2 (O b) R ref ∧
            (∀ i, chartSwap (chartSwap i) = i) ∧
            h_to.base = id ∧ h_from.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine (O b)) (opToCalibratedAffine R) h_to ∧
            IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine (O b)) h_from ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R)
              (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
              (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O b)))
                (h4CompAffHom (opToCalibratedAffine (O b)) h_from (J_aff b))
                (conjCalibratedAffineHom h_to)) ∧
            (∀ c : γ, C.index (old c) = ref (C_R.index c) ∧ b ∈ C.X (old c)) ∧
            h4RootSliceStandardAtV1 Cbar_R ∧ h4RootSliceStandardAtV1 C_R ∧
            (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
              Cbar_R.flat 0 I z = star (C_R.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
            IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar_R C_R ∧
            comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
            (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
            (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
            (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
              IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R
                Cbar_R (h_eq.symm ▸ C_R)) ∧
            (∀ s : ℂ, s ≠ 1 →
              ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp
                (fun i v => opModSmul s (jMod i v)) Cbar_R C_R) ∧
            (∀ {J_aff_R' : CalibratedAffineHom (Fin n) (Fin n)}
              {JOp' : Fin n → F1ZSym → F1ZSym} {TOp' : Fin n → Fin n → F1ZSym}
              {ZOp' : Fin n → F1ZSym} {jMod' : Fin n → OpModSec → OpModSec}
              {comp_R' : OpPhysicalComparison (Fin n) (Fin n)}
              (C_R' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R)
                (fun _ => (conjCalibratedAffineHom J_aff_R').base 0) keepR),
              (∀ h0 : (conjCalibratedAffineHom J_aff_R).base 0 =
                  (conjCalibratedAffineHom J_aff_R').base 0, h0 ▸ C_R = C_R') →
              IsRootedOpRealStructureV1 R J_aff_R' chartSwap JOp' TOp' ZOp' jMod' Cbar_R C_R' →
              comp_R'.affHom = conjCalibratedAffineHom J_aff_R' → comp_R'.spin = 1 →
              (∀ i, comp_R'.kOp i (chartSwap i) = JOp' i ∧ comp_R'.FMod i (chartSwap i) = jMod' i) →
              (∀ i j, comp_R'.TOp i j (chartSwap i) (chartSwap j) = TOp' i j) →
              (∀ h_eq' : comp_R'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R').base 0,
                IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R'
                  Cbar_R (h_eq'.symm ▸ C_R')) →
              (RootedOpRealEquivV1 R chartSwap J_aff_R J_aff_R' JOp JOp' TOp TOp' ZOp ZOp' jMod jMod' ↔
                CalibratedAffineComparisonGermEq (opToCalibratedAffine R)
                  (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R J_aff_R'))) ∧
      (∀ b₁ ∈ S, ∀ b₂ ∈ S, Λ b₁ = Λ b₂ →
        ∀ {α₁ β₁ : Type} [Fintype α₁] [Fintype β₁]
          {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
          {c1 c2 : OpPhysicalComparison ι ι}
          {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → ι → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O b₁) (fun _ => (0 : MPt)) rs)
          (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O b₂)
            (fun _ => c1.affHom.base 0) rt)
          (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O b₂)
            (fun _ => c2.affHom.base 0) rt),
          h4HasLocalSkyModuleDataV1 (O b₂) (c1.affHom.base 0) →
          h4RootSliceStandardAtV1 Ct1 →
          (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
          IsRootedOpPhysicalComparisonV1 (O b₁) (O b₂) rho E phi psi c1 Cs Ct1 →
          IsRootedOpPhysicalComparisonV1 (O b₁) (O b₂) rho E phi psi c2 Cs Ct2 →
          IsRealCompatibleOpComparisonV1 (O b₁) (O b₂) (J_aff b₁) (J_aff b₂) c1 →
          IsRealCompatibleOpComparisonV1 (O b₁) (O b₂) (J_aff b₁) (J_aff b₂) c2 →
          (OpPhysicalHomEquivV2 (O b₁) (O b₂) c1 c2 ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (O b₁)) (opToCalibratedAffine (O b₂))
              (c1.affHom, c1.spin) (c2.affHom, c2.spin)))) ∧
    (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
      (p : H1PassiveParameterV1 k) (Λ_r : ℝ),
      p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
      L p.1 p.2 = (Λ_r : ℂ) →
      (∀ J_p : CalibratedAffineHom ι ι,
        IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p →
        ∃ (n : ℕ) (R_p : IndependentOperatorTuple (Fin n)) (ref_p : Fin n → ι)
          (chartSwap_p : Fin n → Fin n)
          (h_to_p : CalibratedAffineHom ι (Fin n)) (h_from_p : CalibratedAffineHom (Fin n) ι)
          (J_aff_p : CalibratedAffineHom (Fin n) (Fin n))
          (JOp_p : Fin n → F1ZSym → F1ZSym) (TOp_p : Fin n → Fin n → F1ZSym)
          (ZOp_p : Fin n → F1ZSym) (jMod_p : Fin n → OpModSec → OpModSec)
          (comp_p : OpPhysicalComparison (Fin n) (Fin n))
          (γ : Type) (fγ : Fintype γ),
          letI := fγ
          let RpBar := conjOpTuple R_p
          let keepP : MPt → Fin n → H3ModQ → Prop :=
            fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_p.modDom 0 c
          let keepPBar : MPt → Fin n → H3ModQ → Prop :=
            fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ RpBar.modDom 0 c
          ∃ (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => RpBar)
              (fun _ => (0 : MPt)) keepPBar)
            (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R_p)
              (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) keepP)
            (old_p : γ → α),
            IsIndependentOperatorObjectV2 (Λ_r : ℂ) R_p ∧
            IsOpFiniteRefinementV2 (O p.1 p.2) R_p ref_p ∧
            (∀ i, chartSwap_p (chartSwap_p i) = i) ∧
            h_to_p.base = id ∧ h_from_p.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine R_p) h_to_p ∧
            IsCalibratedAffineComparison (opToCalibratedAffine R_p) (opToCalibratedAffine (O p.1 p.2)) h_from_p ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p)
              (conjCalibratedAffineTuple (opToCalibratedAffine R_p)) J_aff_p
              (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2)))
                (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p J_p)
                (conjCalibratedAffineHom h_to_p)) ∧
            (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref_p (C_p.index c) ∧
              (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
            h4RootSliceStandardAtV1 Cbar_p ∧ h4RootSliceStandardAtV1 C_p ∧
            (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
              Cbar_p.flat 0 I z = star (C_p.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
            IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p jMod_p Cbar_p C_p ∧
            comp_p.affHom = conjCalibratedAffineHom J_aff_p ∧ comp_p.spin = 1 ∧
            (∀ i, comp_p.kOp i (chartSwap_p i) = JOp_p i ∧ comp_p.FMod i (chartSwap_p i) = jMod_p i) ∧
            (∀ i j, comp_p.TOp i j (chartSwap_p i) (chartSwap_p j) = TOp_p i j) ∧
            (∀ h_eq : comp_p.affHom.base 0 = (conjCalibratedAffineHom J_aff_p).base 0,
              IsRootedOpPhysicalComparisonV1 RpBar R_p 1 (fun _ => 1) id id comp_p
                Cbar_p (h_eq.symm ▸ C_p)) ∧
            (∀ s : ℂ, s ≠ 1 →
              ¬ IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p
                (fun i v => opModSmul s (jMod_p i v)) Cbar_p C_p)) ∧
      (∀ g : MetricField,
        CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g →
        IsLorentzRealRecordPair (Λ_r : ℂ)
          (germPlusRecord (Λ_r : ℂ) g) (germMinusRecord (Λ_r : ℂ) g) →
        ∃ J_p : CalibratedAffineHom ι ι,
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p))))

end ProjectiveTwistorEinsteinGerms.Cards

end
