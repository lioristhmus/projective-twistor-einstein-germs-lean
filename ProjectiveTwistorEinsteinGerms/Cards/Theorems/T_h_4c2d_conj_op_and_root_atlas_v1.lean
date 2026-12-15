module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1

/-!
# Appendix H.4 Block C2d Helper 2C-a1: Antilinear Conjugation Functor on Independent Operator
Objects and Root Calibration Atlases (`T_h_4c2d_conj_op_and_root_atlas_v1`)

Pure statement card (imports ONLY `D_h_4_rooted_real_structure_v1`; zero `T_*`/`C_*`/`S_*`
imports; zero `h4HasOrder0SymbolLaw`; zero raw `opModGen0`; zero division by `Λ`):
1. Antilinear conjugation functor preserving `IsIndependentOperatorObjectV2`:
   `IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O)`.
2. Explicit antilinearly conjugate slit-projective root calibration atlas `C0bar` on
   `conjOpTuple O` from any standard root atlas `C0` on `O` covering `0`, preserving
   `h4RootSliceStandardAtV1`, cone-frame normalization, flat trivialization, frame-line values,
   standardization operators, and `h1GermAngularReadV1` germ readings.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2d Helper 2C-a1: antilinear conjugation functor on
`IsIndependentOperatorObjectV2` and explicit antilinearly conjugate root calibration atlas
`C0bar` (including `h1GermAngularReadV1` reading conjugation). -/
def T_h_4c2d_conj_op_and_root_atlas_v1 : Prop :=
  -- (1) Antilinear conjugation functor on `IsIndependentOperatorObjectV2`.
  (∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι},
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O)) ∧
  -- (2) Antilinearly conjugate slit-projective root calibration atlas on `conjOpTuple O`.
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
              opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2))))

end ProjectiveTwistorEinsteinGerms.Cards

end
