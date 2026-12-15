module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1

/-!
# Appendix H.4 Block C2d Helper 2C-a: Antilinear Conjugation Functor, Rooted Real-Structure
Assembly Bridge, and `O_flat` (`Λ = 0`) Inhabitation (`T_h_4c2d_conj_atlas_and_flat_real_v1`)

Pure statement card (imports ONLY `D_h_4_rooted_real_structure_v1`; zero `T_*`/`C_*`/`S_*`
imports; zero `h4HasOrder0SymbolLaw`; zero raw `opModGen0`; zero division by `Λ`):
1. `conjOpTuple` admission (`IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O)`).
2. Explicit antilinearly conjugate root calibration atlas `C0bar` on `conjOpTuple O` (including
   `h1GermAngularReadV1` reading conjugation).
3. Reusable `IsRootedOpRealStructureV1` assembly bridge from any quantized operator arrow
   `(k, TOp_full)` and antilinearly conjugate root atlases `(Cbar, C0, C)`, yielding `ZOp`,
   `jMod`, full `ι × ι` `IsRootedOpPhysicalComparisonV1` extension (`spin = 1`), and strict
   `s ≠ 1` framing rigidity.
4. **Part 1 (`O_flat` inhabitation at `Λ = 0`):** Full `IsRootedOpRealStructureV1` witness on
   `O_flat` (`chartSwap (a, b) = (b, a)`) with explicit antilinearly conjugate `(Cbar_flat, C_flat)`,
   sky-covering `H4RootedPhysicalSliceWindowV1` cover, full `P1P1Chart × P1P1Chart` rooted
   comparison extension (`spin = 1`), and strict `s ≠ 1` framing rigidity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2d Helper 2C-a: `conjOpTuple` admission, conjugate root-atlas
construction, reusable `IsRootedOpRealStructureV1` assembly bridge, and `O_flat` (`Λ = 0`)
inhabitation. -/
def T_h_4c2d_conj_atlas_and_flat_real_v1 : Prop :=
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
              opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2)))) ∧
  -- (3) Reusable `IsRootedOpRealStructureV1` assembly bridge.
  (∀ {Λ : ℝ} {ι γ : Type} [Fintype ι] [Fintype γ]
      {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
      {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym}
      {TOp_full : ι → ι → ι → ι → F1ZSym}
      (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
      (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O)
        (fun _ => (conjCalibratedAffineHom J_aff).base 0)
        (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i)),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O →
      IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O) →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff →
      (∀ i, chartSwap (chartSwap i) = i) →
      h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id
        (conjCalibratedAffineHom J_aff) 1 k →
      h4c2cHasOperatorOverlapUnits (conjOpTuple O) O (conjCalibratedAffineHom J_aff) k TOp_full →
      h4RootSliceStandardAtV1 Cbar →
      h4RootSliceStandardAtV1 C0 →
      (∀ h0 : (conjCalibratedAffineHom J_aff).base 0 = 0,
        Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O)
          (fun _ => x) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i)) C0 h0.symm = C) →
      Cbar.flat 0 ((false, false), false) f1CalibratedConePt = (conjOpTuple O).coneFrame 0 →
      C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
      (∀ I z, Cbar.flat 0 I z = star (C0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) →
      (∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
        (hp : p ∈ h1SymbolCone (Cbar.V a))
        (v : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) p),
        v.W ⊆ h1SymbolCone (Cbar.V a) →
        h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
          star ((C0.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
            opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2))) →
      (∀ a, Cbar.index a = C0.index a ∧ Cbar.X a = Set.univ ∧ C0.X a = Set.univ ∧
        Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C0.V a}) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ i : ι, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i ∧
          f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ opRealDsqV2 O J_aff chartSwap i) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : ι,
        let σ := O.modPatch (chartSwap i)
        (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
        (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i (chartSwap i)) →
      let Obar := conjOpTuple O
      let J_rev := conjCalibratedAffineHom J_aff
      ∃ (ZOp : ι → F1ZSym) (jMod : ι → OpModSec → OpModSec) (comp : OpPhysicalComparison ι ι),
        IsRootedOpRealStructureV1 O J_aff chartSwap (fun i => k i (chartSwap i))
          (fun i j => TOp_full i j (chartSwap i) (chartSwap j)) ZOp jMod Cbar C ∧
        comp.affHom = J_rev ∧ comp.spin = 1 ∧
        (∀ i, comp.kOp i (chartSwap i) = k i (chartSwap i) ∧ comp.FMod i (chartSwap i) = jMod i) ∧
        (∀ i j, comp.TOp i j (chartSwap i) (chartSwap j) = TOp_full i j (chartSwap i) (chartSwap j)) ∧
        (∀ h_eq : comp.affHom.base 0 = J_rev.base 0,
          IsRootedOpPhysicalComparisonV1 Obar O 1 (fun _ => 1) id id comp Cbar (h_eq.symm ▸ C)) ∧
        (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 O J_aff chartSwap (fun i => k i (chartSwap i))
          (fun i j => TOp_full i j (chartSwap i) (chartSwap j)) ZOp (fun i v => opModSmul s (jMod i v)) Cbar C)) ∧
  -- (4) Part 1: Inhabitation of `IsRootedOpRealStructureV1` on `O_flat` (`Λ = 0`) with explicit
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
            (fun i v => opModSmul s (jMod i v)) Cbar_flat C_flat))

end ProjectiveTwistorEinsteinGerms.Cards

end
