module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block C2b1: Local Straightening Inversion, `End(ℳ_0) = ℂ`, `𝒪`-Linearity,
Unrefined Faithfulness & Counit Uniqueness, and Local Sky-Comparison Biholomorphism
(`T_h_4c2b1_faithfulness_and_biholo_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
Parts (1) and (2) of `T_h_4c2b_faithfulness_and_mod_gluing_v1` together with the local
`Λ_0`-preserving symplectomorphism / sky biholomorphism lemma used by Block C2b's unified framed
module gluing.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block C2b1: (1) local straightening inversion, `End(ℳ_0) = ℂ`, and universal
`𝒪`-linearity; (2) Part (1) of `T_h_4c2` (unconditional unrefined faithfulness, exact counit
uniqueness, and `OpPhysicalHomEquivV2` equivalence); (3) local analytic `Λ_0`-preserving
symplectomorphism and sky biholomorphism between local straightenings. -/
def T_h_4c2b1_faithfulness_and_biholo_v1 : Prop :=
  -- (1a) Invert a local straightening of `OpIsLocallyStandardModuleAtV2 O x` around `(q0, 1)`.
  ((∀ (ι : Type) (O : IndependentOperatorTuple ι) (x : MPt) (i : ι) (q0 : ℂ × ℂ),
      (∀ a, O.UOp a ⊆ f1ConicSector) →
      OpIsLocallyStandardModuleAtV2 O x →
      (q0, (1 : ℂ)) ∈ O.modDom x i →
      ∃ (V' : Set H3ModQ) (rZ' rTh' : ℝ) (U_s : Set F1PhasePt)
        (phi_st phiInv_st : F1PhasePt → F1PhasePt)
        (straight straightInv : F1ZSym → F1ZSym)
        (iso isoInv : OpModSec → OpModSec),
        IsOpen V' ∧ IsPreconnected V' ∧ (![q0.1, q0.2] : H3ModQ) ∈ V' ∧
        0 < rZ' ∧ 0 < rTh' ∧
        (∀ q ∈ V', ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) ∧
        IsOpen U_s ∧ f1IsConic U_s ∧ U_s ⊆ O.UOp i ∧
        OpModDomLiftsInto O x i U_s {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V' ∧ pt.2 ≠ 0} ∧
        AnalyticOnNhd ℂ phi_st (h3Tube V' rZ' rTh') ∧
        AnalyticOnNhd ℂ phiInv_st U_s ∧
        Set.MapsTo phi_st (h3Tube V' rZ' rTh') U_s ∧
        Set.MapsTo phiInv_st U_s (h3Tube V' rZ' rTh') ∧
        (∀ q ∈ h3Tube V' rZ' rTh', phiInv_st (phi_st q) = q) ∧
        (∀ z ∈ U_s, phi_st (phiInv_st z) = z) ∧
        (∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 →
          phi_st (q.1, c • q.2) = ((phi_st q).1, c • (phi_st q).2)) ∧
        (∀ z ∈ U_s, ∀ c : ℂ, c ≠ 0 →
          phiInv_st (z.1, c • z.2) = ((phiInv_st z).1, c • (phiInv_st z).2)) ∧
        (∀ q ∈ h3Tube V' rZ' rTh', ∀ v : F1PhasePt,
          ∑ a : Fin 3, (phi_st q).2 a * (fderiv ℂ phi_st q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
        (∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
          ∃ t' : ℂ, t' ≠ 0 ∧
            phi_st q = f1ContactToPhase
              (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t') ∧
        f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') straight phi_st ∧
        f1IsSheafLocalOpMap (h3Tube V' rZ' rTh') U_s straightInv phiInv_st ∧
        (∀ V1, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_s →
          ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv (straight P)) P) ∧
        (∀ V2, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V' rZ' rTh' →
          ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q) ∧
        (∀ (V'' : Set H3ModQ), IsOpen V'' → V'' ⊆ V' →
          let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
          (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
            opModEqOn W'' m1 m2 →
            opModEqOn W'' (iso m1) (iso m2) ∧ opModEqOn W'' (isoInv m1) (isoInv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
            opModEqOn W'' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧
            opModEqOn W'' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
            opModEqOn W'' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧
            opModEqOn W'' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
          (∀ d v, opModIsAnalytic d W'' v →
            opModIsAnalytic d W'' (iso v) ∧ opModIsAnalytic d W'' (isoInv v)) ∧
          (∀ d v, opModIsAnalytic d W'' v →
            opModEqOn W'' (isoInv (iso v)) v ∧ opModEqOn W'' (iso (isoInv v)) v) ∧
          (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ),
            0 < rZ'' → rZ'' ≤ rZ' → 0 < rTh'' → rTh'' ≤ rTh' →
            IsOpen U'' → f1IsConic U'' → U'' ⊆ U_s →
            Set.MapsTo phi_st (h3Tube V'' rZ'' rTh'') U'' →
            ∀ (m d : ℤ) P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
              opModEqOn W'' (iso (O.modAct x i P v)) (opStdModAct m d (straight P) (iso v))))) ∧
   -- (1b) `End(ℳ_0) = ℂ` for `h4IsOpModSemiOn` on a preconnected open `V_s`.
   (∀ (V_s V_t : Set H3ModQ) (rZ rTh : ℝ) (psi : F1ZSym → F1ZSym)
      (F1 F2 F1Inv : OpModSec → OpModSec),
      IsOpen V_s → IsPreconnected V_s → V_s.Nonempty →
      IsOpen V_t → 0 < rZ → 0 < rTh →
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4IsOpModSemiOn (h3Tube V_s rZ rTh) W_s W_t h4GermStdModAct h4GermStdModAct psi F1 →
      h4IsOpModSemiOn (h3Tube V_s rZ rTh) W_s W_t h4GermStdModAct h4GermStdModAct psi F2 →
      (∀ d v, opModIsAnalytic d W_s v → opModEqOn W_s (F1Inv (F1 v)) v) →
      (∀ d w, opModIsAnalytic d W_t w →
        opModIsAnalytic d W_s (F1Inv w) ∧ opModEqOn W_t (F1 (F1Inv w)) w) →
      (∀ d m1 m2, opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 →
        opModEqOn W_t m1 m2 → opModEqOn W_s (F1Inv m1) (F1Inv m2)) →
      (∀ d (c : ℂ) w, opModIsAnalytic d W_t w →
        opModEqOn W_s (F1Inv (opModSmul c w)) (opModSmul c (F1Inv w))) →
      (∃ pt0 ∈ W_t, opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2 ≠ 0) →
      ∃ c : ℂ, ∀ d v, opModIsAnalytic d W_s v →
        opModEqOn W_t (F2 v) (opModSmul c (F1 v))) ∧
   -- (1c) Universal `𝒪`-linearity of any sheaf-local semilinear module morphism under `h4HasOrder0SymbolLawAt`.
   (∀ (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (x1 x2 : MPt) (i : ι) (j : κ)
      (U_s U_t : Set F1PhasePt) (W_s W_t : Set ((ℂ × ℂ) × ℂ))
      (Φ : F1PhasePt → F1PhasePt) (psi : F1ZSym → F1ZSym) (F : OpModSec → OpModSec)
      (q0 q0' : ℂ × ℂ) (t_s : ℂ),
      (∀ a, O1.UOp a ⊆ f1ConicSector) →
      OpIsLocallyStandardModuleAtV2 O1 x1 →
      h4HasOrder0SymbolLawAt O1 x1 → h4HasOrder0SymbolLawAt O2 x2 →
      OpModDomLiftsInto O1 x1 i U_s W_s → OpModDomLiftsInto O2 x2 j U_t W_t →
      (q0, (1 : ℂ)) ∈ W_s → (q0', (1 : ℂ)) ∈ W_t → t_s ≠ 0 →
      Φ (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 q0') j) 1) =
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q x1 (O1.modPatch i).1 (O1.modPatch i).2 q0) i) t_s →
      f1IsSheafLocalOpMap U_s U_t psi Φ →
      (∀ U1 W1, U1 ⊆ U_s → W1 ⊆ W_s → (q0, (1 : ℂ)) ∈ W1 → OpModDomLiftsInto O1 x1 i U1 W1 →
        ∃ U2 W2, U2 ⊆ U_t ∧ W2 ⊆ W_t ∧ (q0', (1 : ℂ)) ∈ W2 ∧
          OpModDomLiftsInto O2 x2 j U2 W2 ∧ Set.MapsTo Φ U2 U1 ∧
          (∀ m1 m2, opModIsAnalytic 0 W1 m1 → opModIsAnalytic 0 W1 m2 →
            opModEqOn W1 m1 m2 → opModEqOn W2 (F m1) (F m2)) ∧
          (∀ v, opModIsAnalytic 0 W1 v → opModIsAnalytic 0 W2 (F v)) ∧
          (∀ P v, f1ZIsAnalytic 0 U1 P → opModIsAnalytic 0 W1 v →
            opModEqOn W2 (F (O1.modAct x1 i P v)) (O2.modAct x2 j (psi P) (F v)))) →
      ∀ w : OpModSec, opModIsAnalytic 0 W_s w →
        opModPrincipal 0 (F w) q0' 1 =
          opModPrincipal 0 w q0 1 * opModPrincipal 0 (F opModGen0) q0' 1)) ∧
  -- (2) Part (1) of `T_h_4c2_counit_hom_reality_v1`: unconditional unrefined faithfulness,
  --     exact counit uniqueness, and equivalence relation `OpPhysicalHomEquivV2`.
  (∀ (Lam : ℂ) (ι κ : Type)
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      (∀ (c1 c2 : OpPhysicalComparison ι κ),
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1 →
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2 →
        (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔
          CalibratedAffinePhysicalArrowGermEq
            (opToCalibratedAffine O1) (opToCalibratedAffine O2)
            (c1.affHom, c1.spin) (c2.affHom, c2.spin))) ∧
      (∀ (c1 c2 : OpPhysicalComparison ι κ) (P P' : ι → κ → F1ZSym),
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1 →
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2 →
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
      (∀ c : OpPhysicalComparison ι κ,
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c →
        OpPhysicalHomEquivV2 O1 O2 c c) ∧
      (∀ c1 c2 : OpPhysicalComparison ι κ,
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1 →
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2 →
        OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
      (∀ c1 c2 c3 : OpPhysicalComparison ι κ,
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1 →
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2 →
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c3 →
        OpPhysicalHomEquivV2 O1 O2 c1 c2 → OpPhysicalHomEquivV2 O1 O2 c2 c3 →
        OpPhysicalHomEquivV2 O1 O2 c1 c3)) ∧
  -- (3) Local analytic `Λ_0`-preserving symplectomorphism and sky biholomorphism between straightenings.
  (∀ (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) (q0 q0' : ℂ × ℂ)
      (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ)
      (U1 U2 : Set F1PhasePt) (phi1 phi1Inv phi2 phi2Inv : F1PhasePt → F1PhasePt),
      IsHoloAtlas 5 O1.UY O1.OY O1.phiY →
      IsHoloAtlas 5 O2.UY O2.OY O2.phiY →
      IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 →
      (∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z)) →
      (∀ a, ∀ y ∈ O1.UY a, ∀ w : P9Pt, O1.alphaY a y w = p81ContactForm y w) →
      (∀ b, ∀ y ∈ O2.UY b, ∀ w : P9Pt, O2.alphaY b y w = p81ContactForm y w) →
      (∀ a, IsOpen (O1.UOp a) ∧ f1IsConic (O1.UOp a)) →
      (∀ b, IsOpen (O2.UOp b) ∧ f1IsConic (O2.UOp b) ∧ O2.UOp b ⊆ f1ConicSector) →
      OpIsLocallyStandardModuleAtV2 O1 0 →
      OpIsLocallyStandardModuleAtV2 O2 (h.base 0) →
      (∀ a, IsOpen (h.Vsrc a) ∧ h.Vsrc a ⊆ O1.UY a) →
      (∀ b, IsOpen (h.Vtgt b) ∧ h.Vtgt b ⊆ O2.UY b) →
      IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f →
      IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv →
      (∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
        AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p) →
      (∀ a b, DifferentiableOn ℂ (h.unit a b)
        {y | y ∈ h.Vsrc a ∧ AtlasInChart O2.OY (h.f (a, y)) b}) →
      (∀ a y b, y ∈ h.Vsrc a → AtlasInChart O2.OY (h.f (a, y)) b →
        h.unit a b y ≠ 0 ∧
        ∀ w : P9Pt, O2.alphaY b (atlasCoord O2.phiY (h.f (a, y)) b)
          (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (a, y')) b) y w) =
          h.unit a b y * O1.alphaY a y w) →
      IsOpen V1 → (![q0.1, q0.2] : H3ModQ) ∈ V1 → 0 < rZ1 → 0 < rTh1 →
      IsOpen U1 → f1IsConic U1 → U1 ⊆ O1.UOp i →
      AnalyticOnNhd ℂ phi1 (h3Tube V1 rZ1 rTh1) →
      AnalyticOnNhd ℂ phi1Inv U1 →
      Set.MapsTo phi1 (h3Tube V1 rZ1 rTh1) U1 →
      Set.MapsTo phi1Inv U1 (h3Tube V1 rZ1 rTh1) →
      (∀ q ∈ h3Tube V1 rZ1 rTh1, phi1Inv (phi1 q) = q) →
      (∀ z ∈ U1, phi1 (phi1Inv z) = z) →
      (∀ q ∈ h3Tube V1 rZ1 rTh1, ∀ c : ℂ, c ≠ 0 →
        phi1 (q.1, c • q.2) = ((phi1 q).1, c • (phi1 q).2)) →
      (∀ z ∈ U1, ∀ c : ℂ, c ≠ 0 →
        phi1Inv (z.1, c • z.2) = ((phi1Inv z).1, c • (phi1Inv z).2)) →
      (∀ q ∈ h3Tube V1 rZ1 rTh1, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi1 q).2 a * (fderiv ℂ phi1 q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) →
      (∀ q ∈ h3Tube V1 rZ1 rTh1 ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        ∃ t' : ℂ, t' ≠ 0 ∧
          phi1 q = f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q2) i) t') →
      IsOpen V2 → (![q0'.1, q0'.2] : H3ModQ) ∈ V2 → 0 < rZ2 → 0 < rTh2 →
      (∀ q ∈ V2, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O2.modDom (h.base 0) j) →
      IsOpen U2 → f1IsConic U2 → U2 ⊆ O2.UOp j →
      AnalyticOnNhd ℂ phi2 (h3Tube V2 rZ2 rTh2) →
      AnalyticOnNhd ℂ phi2Inv U2 →
      Set.MapsTo phi2 (h3Tube V2 rZ2 rTh2) U2 →
      Set.MapsTo phi2Inv U2 (h3Tube V2 rZ2 rTh2) →
      (∀ q ∈ h3Tube V2 rZ2 rTh2, phi2Inv (phi2 q) = q) →
      (∀ z ∈ U2, phi2 (phi2Inv z) = z) →
      (∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ c : ℂ, c ≠ 0 →
        phi2 (q.1, c • q.2) = ((phi2 q).1, c • (phi2 q).2)) →
      (∀ z ∈ U2, ∀ c : ℂ, c ≠ 0 →
        phi2Inv (z.1, c • z.2) = ((phi2Inv z).1, c • (phi2Inv z).2)) →
      (∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi2 q).2 a * (fderiv ℂ phi2 q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) →
      (∀ q ∈ h3Tube V2 rZ2 rTh2 ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        ∃ t' : ℂ, t' ≠ 0 ∧
          phi2 q = f1ContactToPhase
            (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) j) t') →
      (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j →
      (q0, (1 : ℂ)) ∈ opCompModDsrc O1 O2 h i j →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0)
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0') →
      (∀ᶠ q' in 𝓝 q0', ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
          (O1.Q 0 ab1 ab2 z) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q')) →
      let x2 := h.base 0
      let Φ_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
      let ΦInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
      let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Φ_c y'))⁻¹
      let ΦInv_op : F1PhasePt → F1PhasePt := f1ContactSymplect ΦInv_c (fun y => (c_c (ΦInv_c y))⁻¹)
      let Φ_comp : F1PhasePt → F1PhasePt := fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))
      let ΦInv_comp : F1PhasePt → F1PhasePt := fun pt => phi2Inv (ΦInv_op (phi1 pt))
      ∃ (r_s r_t rZ_s rTh_s rZ_t rTh_t : ℝ)
        (U_s_loc U_t_loc : Set F1PhasePt)
        (χ χInv : H3ModQ → H3ModQ) (lam J : H3ModQ → ℂ),
        0 < r_s ∧ 0 < r_t ∧ 0 < rZ_s ∧ rZ_s ≤ rZ1 ∧ 0 < rTh_s ∧ rTh_s ≤ rTh1 ∧
        0 < rZ_t ∧ rZ_t ≤ rZ2 ∧ 0 < rTh_t ∧ rTh_t ≤ rTh2 ∧
        let V_s : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s
        let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
        V_s ⊆ V1 ∧ V_t ⊆ V2 ∧
        IsOpen U_s_loc ∧ f1IsConic U_s_loc ∧ U_s_loc ⊆ U1 ∧
        IsOpen U_t_loc ∧ f1IsConic U_t_loc ∧
          U_t_loc ⊆ U2 ∩ {q ∈ opCompDtgt O1 O2 h i j |
            atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i} ∧
        Set.MapsTo phi1 (h3Tube V_s rZ_s rTh_s) U_s_loc ∧
        Set.MapsTo phi2 (h3Tube V_t rZ_t rTh_t) U_t_loc ∧
        Set.MapsTo (opCompPhaseMap O1 h i j) U_t_loc U_s_loc ∧
        Set.MapsTo ΦInv_op U_s_loc U_t_loc ∧
        (∀ q ∈ U_t_loc, ΦInv_op (opCompPhaseMap O1 h i j q) = q) ∧
        (∀ z ∈ U_s_loc, opCompPhaseMap O1 h i j (ΦInv_op z) = z) ∧
        AnalyticOnNhd ℂ Φ_comp (h3Tube V_t rZ_t rTh_t) ∧
        AnalyticOnNhd ℂ ΦInv_comp (h3Tube V_s rZ_s rTh_s) ∧
        AnalyticOnNhd ℂ χ V_t ∧ AnalyticOnNhd ℂ χInv V_s ∧
        AnalyticOnNhd ℂ lam V_t ∧ AnalyticOnNhd ℂ J V_t ∧
        (∀ q ∈ V_t, χ q ∈ V_s ∧ χInv (χ q) = q ∧ lam q ≠ 0 ∧ J q ≠ 0 ∧
          (J q) ^ 2 =
            (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
             fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0]) ∧
          ((q 0, q 1), (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j ∧
          ((χ q 0, χ q 1), (1 : ℂ)) ∈ opCompModDsrcV2 O1 O2 h i j ∧
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
            (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1))
            (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1))) ∧
        (∀ q ∈ V_s, χInv q ∈ V2 ∧ χ (χInv q) = q) ∧
        Set.MapsTo Φ_comp (h3Tube V_t rZ_t rTh_t) (h3Tube V_s rZ_s rTh_s) ∧
        (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ΦInv_comp (Φ_comp pt) = pt) ∧
        (∀ pt ∈ h3Tube V_s rZ_s rTh_s, Φ_comp (ΦInv_comp pt) = pt) ∧
        (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
          Φ_comp (pt.1, c • pt.2) = ((Φ_comp pt).1, c • (Φ_comp pt).2)) ∧
        (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (Φ_comp pt).2 a * (fderiv ℂ Φ_comp pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 →
          Φ_comp (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0])))

end ProjectiveTwistorEinsteinGerms.Cards

end
