module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_same_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1

/-!
# Appendix H.4 Block C2d Strengthening: Fully Anchored Rooted Real-Structure Lifts
(`T_h_4c2d_anchored_real_structure_lift_v1`)

Pure statement card (imports ONLY registered `D_*` cards; zero `T_*`/`C_*`/`S_*` imports; pure
rooted predicates only; zero legacy V2/order-0/raw-generator predicates; zero division by `Λ`).

Strengthens the three rooted real-structure existence lifts of Appendix H.4 Card 2C by
explicitly anchoring the produced antilinearly conjugate root calibration atlases `(Cbar, C)` back
to the supplied original root calibration atlas via `h4SameOriginalRootSliceV1` (and
`h4EndpointKeepsRootAtlasV1` for relative bounded families), exact `flat` scaling / preservation,
and full conjugate-atlas compatibility (`flat`, `line`, `standard`, and `h1GermAngularReadV1`):

1. **Part 1 — Anchored General Lift `(O, C0)`**: unconditional global lift of any
   `IsCalibratedAffineRealityInvolution` on `(O, C0)` (for every real `Λ : ℝ`, including `Λ = 0`)
   onto a symmetric finite refinement `R` with `h4SameOriginalRootSliceV1 C0 C old`, nonzero scalar
   flat transport (strict equality `C.flat s = C0.flat 0` whenever `C0.flat 0` is normalized to
   `O.coneFrame 0`), full conjugate-atlas compatibility between `Cbar` and `C`,
   `IsRootedOpRealStructureV1`, `IsRootedOpPhysicalComparisonV1` extension (`spin = 1`), and
   `s ≠ 1` framing rigidity.
2. **Part 2 — Anchored Transport Lift `(O1, O2, C2_0)`**: global transport of
   `IsRootedOpRealStructureV1` across fixed-mark inverse equivalences onto a symmetric finite
   refinement `R2` anchored via `h4SameOriginalRootSliceV1 C2_0 C_R2 old2`, flat scaling /
   preservation, full conjugate-atlas compatibility, `s ≠ 1` framing rigidity, and gauge-uniqueness
   up to `RootedOpRealNormalizedIsoV1` (with sky-covering `P`-uniqueness).
3. **Part 3 — Anchored Bounded-Family Fiberwise Lift `(F, p, Λ_r)`**: fiberwise real-structure lift
   at any retained real-`Λ` fiber of `F : H1BoundedIndependentFamilyRelativeV1`, producing an
   endpoint root `K_ep : H4OriginalRootAtEndpointV1 (O p.1 p.2) 0` satisfying
   `h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) K_ep`, anchored via
   `h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p`, exact `∀ s, C_p.flat s = K_ep.atlas.flat 0`,
   full conjugate-atlas compatibility, `IsRootedOpRealStructureV1`, `comp_p`, and `s ≠ 1` rigidity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2d strengthening: fully anchored general, transport, and bounded-family
fiberwise lifts of calibrated-affine reality involutions to `IsRootedOpRealStructureV1` with
`h4SameOriginalRootSliceV1`, `h4EndpointKeepsRootAtlasV1`, flat scaling/equality, and full
conjugate-atlas compatibility for every real `Λ : ℝ` (including `Λ = 0`). -/
def T_h_4c2d_anchored_real_structure_lift_v1_projective_v1 : Prop :=
  -- Part 1: Anchored General Lift `(O, C0)` (resolves Blocking Items 1A & 1B).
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
          h4SameOriginalRootSliceV1 C0 C old ∧
          (∀ (a : γ) (s : MPt) (q : H3ModQ),
            (C.line a).frame.line (s, q) = (C0.line (old a)).frame.line (0, q)) ∧
          (∃ lam : ℂ, lam ≠ 0 ∧ ∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt),
            C.flat s I z = lam * C0.flat 0 I z) ∧
          (C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
            ∀ (s : MPt), C.flat s = C0.flat 0) ∧
          Cbar.flat 0 ((false, false), false) f1CalibratedConePt = Rbar.coneFrame 0 ∧
          C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
            Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          (∀ (a : γ) (q : H3ModQ),
            (Cbar.line a).frame.line (0, q) 1 =
              star ((C.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
          (∀ (a : γ) (s : MPt) (v : OpModSec),
            Cbar.standard a s v = opModSecConj (C.standard a 0 (opModSecConj v))) ∧
          (∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
            (hp : p ∈ h1SymbolCone (Cbar.V a))
            (v : H1RootGermRepV1 Rbar 0 (Cbar.index a) p),
            v.W ⊆ h1SymbolCone (Cbar.V a) →
            h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
              star ((C.line a).frame.line
                (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
                opModPrincipal 0 (C.standard a 0 (opModSecConj v.rep.val))
                  (conjAngular p.1) (star p.2))) ∧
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
  -- Part 2: Anchored Transport Lift `(O1, O2, C2_0)` (resolves Blocking Item 1C).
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
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine R2) J_aff_R2 ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R2)
            (conjCalibratedAffineTuple (opToCalibratedAffine R2)) J_aff_R2
            (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O2))
              (h4CompAffHom (opToCalibratedAffine O2) h_from2 J_aff2)
              (conjCalibratedAffineHom h_to2)) ∧
          h4RootSliceStandardAtV1 Cbar_R2 ∧ h4RootSliceStandardAtV1 C_R2 ∧
          (∀ a : γ, Cbar_R2.index a = C_R2.index a ∧ C2_0.index (old2 a) = ref2 (C_R2.index a) ∧
            Cbar_R2.X a = Set.univ ∧ C_R2.X a = Set.univ ∧
            Cbar_R2.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_R2.V a}) ∧
          h4SameOriginalRootSliceV1 C2_0 C_R2 old2 ∧
          (∀ (a : γ) (s : MPt) (q : H3ModQ),
            (C_R2.line a).frame.line (s, q) = (C2_0.line (old2 a)).frame.line (0, q)) ∧
          (∃ lam : ℂ, lam ≠ 0 ∧ ∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt),
            C_R2.flat s I z = lam * C2_0.flat 0 I z) ∧
          (C2_0.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0 →
            ∀ (s : MPt), C_R2.flat s = C2_0.flat 0) ∧
          Cbar_R2.flat 0 ((false, false), false) f1CalibratedConePt = R2bar.coneFrame 0 ∧
          C_R2.flat 0 ((false, false), false) f1CalibratedConePt = R2.coneFrame 0 ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
            Cbar_R2.flat 0 I z = star (C_R2.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          (∀ (a : γ) (q : H3ModQ),
            (Cbar_R2.line a).frame.line (0, q) 1 =
              star ((C_R2.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
          (∀ (a : γ) (s : MPt) (v : OpModSec),
            Cbar_R2.standard a s v = opModSecConj (C_R2.standard a 0 (opModSecConj v))) ∧
          (∀ (a : γ) (s : MPt) (hs : s ∈ Cbar_R2.X a) (p : (ℂ × ℂ) × ℂ)
            (hp : p ∈ h1SymbolCone (Cbar_R2.V a))
            (v : H1RootGermRepV1 R2bar 0 (Cbar_R2.index a) p),
            v.W ⊆ h1SymbolCone (Cbar_R2.V a) →
            h1GermAngularReadV1 (Cbar_R2.line a) s hs p hp (Quot.mk _ v) =
              star ((C_R2.line a).frame.line
                (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
                opModPrincipal 0 (C_R2.standard a 0 (opModSecConj v.rep.val))
                  (conjAngular p.1) (star p.2))) ∧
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
  -- Part 3: Anchored Bounded-Family Fiberwise Lift `(F, p, Λ_r)` (resolves Blocking Item 1D).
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
        ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
          (n : ℕ) (R_p : IndependentOperatorTuple (Fin n)) (ref_p : Fin n → ι)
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
            h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
            (conjCalibratedAffineHom J_aff_p).base 0 = 0 ∧
            IsIndependentOperatorObjectV2 (Λ_r : ℂ) R_p ∧
            IsIndependentOperatorObjectV2 (Λ_r : ℂ) RpBar ∧
            IsOpFiniteRefinementV2 (O p.1 p.2) R_p ref_p ∧
            (∀ i, chartSwap_p (chartSwap_p i) = i) ∧
            h_to_p.base = id ∧ h_from_p.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine R_p) h_to_p ∧
            IsCalibratedAffineComparison (opToCalibratedAffine R_p) (opToCalibratedAffine (O p.1 p.2)) h_from_p ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine (O p.1 p.2))
              (h4CompAffHom (opToCalibratedAffine R_p) h_to_p h_from_p)
              (idCalibratedAffineHom (opToCalibratedAffine (O p.1 p.2))) ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p) (opToCalibratedAffine R_p)
              (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p h_to_p)
              (idCalibratedAffineHom (opToCalibratedAffine R_p)) ∧
            IsCalibratedAffineRealityInvolution (opToCalibratedAffine R_p) J_aff_p ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p)
              (conjCalibratedAffineTuple (opToCalibratedAffine R_p)) J_aff_p
              (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2)))
                (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p J_p)
                (conjCalibratedAffineHom h_to_p)) ∧
            (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref_p (C_p.index c) ∧
              (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
            h4RootSliceStandardAtV1 Cbar_p ∧ h4RootSliceStandardAtV1 C_p ∧
            (∀ c : γ, Cbar_p.index c = C_p.index c ∧ K_ep.atlas.index (old_p c) = ref_p (C_p.index c) ∧
              Cbar_p.X c = Set.univ ∧ C_p.X c = Set.univ ∧
              Cbar_p.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_p.V c}) ∧
            h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
            (∀ (c : γ) (s : MPt) (q : H3ModQ),
              (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
            (∀ (s : MPt), C_p.flat s = K_ep.atlas.flat 0) ∧
            Cbar_p.flat 0 ((false, false), false) f1CalibratedConePt = RpBar.coneFrame 0 ∧
            C_p.flat 0 ((false, false), false) f1CalibratedConePt = R_p.coneFrame 0 ∧
            (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
              Cbar_p.flat 0 I z = star (C_p.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
            (∀ (c : γ) (q : H3ModQ),
              (Cbar_p.line c).frame.line (0, q) 1 =
                star ((C_p.line c).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
            (∀ (c : γ) (s : MPt) (v : OpModSec),
              Cbar_p.standard c s v = opModSecConj (C_p.standard c 0 (opModSecConj v))) ∧
            (∀ (c : γ) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
              (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
              (v : H1RootGermRepV1 RpBar 0 (Cbar_p.index c) pt),
              v.W ⊆ h1SymbolCone (Cbar_p.V c) →
              h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
                star ((C_p.line c).frame.line
                  (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
                  opModPrincipal 0 (C_p.standard c 0 (opModSecConj v.rep.val))
                    (conjAngular pt.1) (star pt.2))) ∧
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
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p))

end ProjectiveTwistorEinsteinGerms.Cards

end
