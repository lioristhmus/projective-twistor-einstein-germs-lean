module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a1m2a1: Normalized Unitary Closure, Phase-Map Continuity, Conjugated Refinement, and
Conic Sky-Lift Primitives (`T_h_4c2d_lorentz_family_mod_unitary_tools_v1`)

Pure statement card (imports ONLY `D_h_4c2d_lorentz_real_family_v1`; single public `Prop`)
packaging the four reusable operator/module infrastructure primitives shared by S3.4a1m2a,
S3.4a2, S3.4b, and S3.4c:
1. `g5IsNormalizedUnitary` closure under domain restriction, `f1ZAdjoint 0`, `f1ZProd 0 0`,
   `f1IsSheafLocalOpMap`, plus `O.modAct` unitary left-cancellation and `g5Ad` conjugation.
2. Continuity and conic homogeneity of `f1ContactSymplect` on `O.OOp i j` and of
   `opCompPhaseMap` on `{q ∈ opCompDtgt | atlasCoord ... ∈ h.Vsrc i}` (which is open & conic).
3. Antilinear conjugation preservation of finite-refinement operator/module compatibility
   (`IsOpFiniteRefinementV2 O R ref` ⇒ `(conjOpTuple R)` agrees with `conjOpTuple O` on
   `modPatch`, `UOp`, `OOp`, `O3Op`, `modDom`, `modAct`, `tauMod`, `phiOp`, `COp`, and `Q` at `0`).
4. Conic sky-lift neighborhood shrinking (`OpModDomLiftsInto` on `h1SymbolCone V` from any open
   conic `G ⊆ O.UOp i` containing the basepoint sky lift), pairwise overlap neighborhood `opModDomOv`,
   triple overlap `opModDom3` from pairwise overlaps, and refinement pullback of `OpModDomLiftsInto`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a1m2a1: Reusable normalized-unitary closure & module cancellation, phase-map continuity,
conjugated finite-refinement bridge, and conic sky-lift neighborhood primitives. -/
def T_h_4c2d_lorentz_family_mod_unitary_tools_v1 : Prop :=
  -- (1) Normalized unitary closure & `O.modAct` cancellation / `g5Ad` conjugation.
  ((∀ (U V : Set F1PhasePt) (A : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ U → g5IsNormalizedUnitary U A → g5IsNormalizedUnitary V A) ∧
   (∀ (U : Set F1PhasePt) (A : F1ZSym),
      g5IsNormalizedUnitary U A → g5IsNormalizedUnitary U (f1ZAdjoint 0 A)) ∧
   (∀ (U : Set F1PhasePt) (A B : F1ZSym),
      g5IsNormalizedUnitary U A → g5IsNormalizedUnitary U B →
      g5IsNormalizedUnitary U (f1ZProd 0 0 A B)) ∧
   (∀ (D_src D_tgt U_src U_tgt : Set F1PhasePt) (φ : F1ZSym → F1ZSym)
      (Φ : F1PhasePt → F1PhasePt) (A : F1ZSym),
      f1IsSheafLocalOpMap D_src D_tgt φ Φ →
      IsOpen U_src → f1IsConic U_src → U_src ⊆ D_src →
      IsOpen U_tgt → f1IsConic U_tgt → U_tgt ⊆ D_tgt →
      Set.MapsTo Φ U_tgt U_src → g5IsNormalizedUnitary U_src A →
      g5IsNormalizedUnitary U_tgt (φ A)) ∧
   (∀ {ι : Type} (O : IndependentOperatorTuple ι), OpIsLocallyStandardModuleAtV2 O 0 →
      ∀ (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (d : ℤ) (A : F1ZSym)
        (w1 w2 : OpModSec),
        OpModDomLiftsInto O 0 i U W → g5IsNormalizedUnitary U A →
        opModIsAnalytic d W w1 → opModIsAnalytic d W w2 →
        opModEqOn W (O.modAct 0 i A w1) w2 →
        opModEqOn W w1 (O.modAct 0 i (f1ZAdjoint 0 A) w2)) ∧
   (∀ {ι : Type} (O : IndependentOperatorTuple ι), OpIsLocallyStandardModuleAtV2 O 0 →
      ∀ (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (m d : ℤ) (P B : F1ZSym)
        (w : OpModSec),
        OpModDomLiftsInto O 0 i U W → g5IsNormalizedUnitary U P →
        f1ZIsAnalytic m U B → opModIsAnalytic d W w →
        opModEqOn W (O.modAct 0 i P (O.modAct 0 i B w))
          (O.modAct 0 i (g5Ad P m B) (O.modAct 0 i P w)))) ∧
  -- (2) Continuity and conic homogeneity of `f1ContactSymplect` and `opCompPhaseMap`.
  ((∀ {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Lam O → ∀ i j : ι,
        ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) ∧
        ∀ q ∈ O.OOp i j, ∀ c : ℂ, c ≠ 0 →
          f1ContactSymplect (O.phiY i j) (O.cY i j) (q.1, c • q.2) =
            ((f1ContactSymplect (O.phiY i j) (O.cY i j) q).1,
              c • (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2)) ∧
   (∀ {Lam : ℂ} {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (h : CalibratedAffineHom ι κ),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h →
      ∀ (i : ι) (j : κ),
        let D := {q ∈ opCompDtgt O1 O2 h i j |
          atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}
        IsOpen D ∧ f1IsConic D ∧ ContinuousOn (opCompPhaseMap O1 h i j) D ∧
        ∀ q ∈ opCompDtgt O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
          opCompPhaseMap O1 h i j (q.1, c • q.2) =
            ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2))) ∧
  -- (3) Conjugated finite-refinement compatibility bridge.
  (∀ {Lam : ℂ} {ι κ : Type} [Fintype κ]
      (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ) (ref : κ → ι),
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam R →
      IsOpFiniteRefinementV2 O R ref →
      let Ob := conjOpTuple O
      let Rb := conjOpTuple R
      (∀ a, Rb.modPatch a = Ob.modPatch (ref a) ∧
        Rb.UOp a ⊆ Ob.UOp (ref a) ∧ Rb.modDom 0 a ⊆ Ob.modDom 0 (ref a)) ∧
      (∀ a b, Rb.OOp a b ⊆ Ob.OOp (ref a) (ref b)) ∧
      (∀ a b c, Rb.O3Op a b c ⊆ Ob.O3Op (ref a) (ref b) (ref c) ∧
        f1ZEqOn (Rb.O3Op a b c) (Rb.COp a b c) (Ob.COp (ref a) (ref b) (ref c))) ∧
      (∀ a b V_src V_tgt m P,
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Rb.UOp b →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Rb.OOp a b →
        Set.MapsTo (f1ContactSymplect (Rb.phiY a b) (Rb.cY a b)) V_tgt V_src →
        f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (Rb.phiOp a b P) (Ob.phiOp (ref a) (ref b) P)) ∧
      (∀ a U W m d A w,
        OpModDomLiftsInto Rb 0 a U W → f1ZIsAnalytic m U A → opModIsAnalytic d W w →
        opModEqOn W (Rb.modAct 0 a A w) (Ob.modAct 0 (ref a) A w)) ∧
      (∀ a b Ws Wt d w,
        OpModOvPair Rb 0 a b Ws Wt → opModIsAnalytic d Ws w →
        opModEqOn Wt (Rb.tauMod 0 a b w) (Ob.tauMod 0 (ref a) (ref b) w)) ∧
      (∀ ab1 ab2 z a, AtlasInChart Rb.OY (Rb.Q 0 ab1 ab2 z) a →
        AtlasSame Ob.OY Ob.phiY (ref a, atlasCoord Rb.phiY (Rb.Q 0 ab1 ab2 z) a) (Ob.Q 0 ab1 ab2 z))) ∧
  -- (4) Conic sky-lift shrinking, pairwise/triple overlap neighborhoods, and refinement lift pullback.
  ((∀ {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Lam O → OpIsLocallyStandardModuleAtV2 O 0 →
      ∀ (i : ι) (q0 : H3ModQ) (G : Set F1PhasePt),
        IsOpen G → f1IsConic G → G ⊆ O.UOp i →
        ((q0 0, q0 1), (1 : ℂ)) ∈ O.modDom 0 i →
        f1ContactToPhase (atlasCoord O.phiY
          (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (q0 0, q0 1)) i) 1 ∈ G →
        ∃ V : Set H3ModQ, IsOpen V ∧ q0 ∈ V ∧ OpModDomLiftsInto O 0 i G (h1SymbolCone V)) ∧
   (∀ {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Lam O → OpIsLocallyStandardModuleAtV2 O 0 →
      ∀ (a b : ι) (q0 : H3ModQ),
        ((O.modPatch a).1 ≠ (O.modPatch b).1 → q0 0 ≠ 0) →
        ((O.modPatch a).2 ≠ (O.modPatch b).2 → q0 1 ≠ 0) →
        ((q0 0, q0 1), (1 : ℂ)) ∈ O.modDom 0 a →
        (p1p1Coord (O.modPatch a) (O.modPatch b) (q0 0, q0 1), (1 : ℂ)) ∈ O.modDom 0 b →
        ∃ V : Set H3ModQ, IsOpen V ∧ q0 ∈ V ∧
          ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ opModDomOv O 0 a b) ∧
   (∀ {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Lam O →
      ∀ (a b c : ι) (pt : (ℂ × ℂ) × ℂ),
        pt ∈ opModDomOv O 0 a b → pt ∈ opModDomOv O 0 a c →
        (p1p1Coord (O.modPatch a) (O.modPatch b) pt.1, pt.2) ∈ opModDomOv O 0 b c →
        pt ∈ opModDom3 O 0 a b c) ∧
   (∀ {Lam : ℂ} {ι κ : Type} [Fintype κ]
      (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ) (ref : κ → ι),
      IsIndependentOperatorObjectV2 Lam O → OpIsLocallyStandardModuleAtV2 R 0 →
      IsOpFiniteRefinementV2 O R ref →
      ∀ (a : κ) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)),
        OpModDomLiftsInto O 0 (ref a) U W → U ⊆ R.UOp a → W ⊆ R.modDom 0 a →
        OpModDomLiftsInto R 0 a U W))

end ProjectiveTwistorEinsteinGerms.Cards

end
