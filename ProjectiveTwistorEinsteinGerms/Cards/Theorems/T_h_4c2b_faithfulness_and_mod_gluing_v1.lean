module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block C2b: Local Straightening Inversion, `End(ℳ_0) = ℂ`, `𝒪`-Linearity,
Unrefined Faithfulness & Counit Uniqueness, and Unified Framed Module Gluing
(`T_h_4c2b_faithfulness_and_mod_gluing_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out:
1. Local straightening inversion for `OpIsLocallyStandardModuleAtV2`, `End(ℳ_0) = ℂ`, and universal
   `𝒪`-linearity of sheaf-local semilinear module morphisms under `h4HasOrder0SymbolLawAt`.
2. Part (1) of `T_h_4c2_counit_hom_reality_v1`: unconditional unrefined faithfulness, exact counit
   uniqueness, and equivalence relation `OpPhysicalHomEquivV2`.
3. Unified framed module gluing parameterized by `Allowed : ι → κ → Prop`, used by both Block C2c
   (moving physical comparison lifting) and Block C2d (coupled Lorentz reality lifting).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block C2b: (1) straightening inversion, `End(ℳ_0) = ℂ`, and `𝒪`-linearity;
(2) unconditional unrefined faithfulness, exact counit uniqueness, and `OpPhysicalHomEquivV2`
equivalence (Part 1 of `T_h_4c2_counit_hom_reality_v1`); (3) unified framed module gluing for any
sky-covering `Allowed : ι → κ → Prop` family of semilinear algebra comparisons. -/
def T_h_4c2b_faithfulness_and_mod_gluing_v1 : Prop :=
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
  -- (3) Unified framed module gluing parameterized by `Allowed : ι → κ → Prop`.
  (∀ (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (h : CalibratedAffineHom ι κ)
      (kOp : ι → κ → F1ZSym → F1ZSym) (TOp : ι → ι → κ → κ → F1ZSym)
      (Allowed : ι → κ → Prop) (c_frame : ℂ),
      let x2 : MPt := h.base 0
      IsHoloAtlas 5 O1.UY O1.OY O1.phiY →
      IsHoloAtlas 5 O2.UY O2.OY O2.phiY →
      IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY →
      IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY →
      IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 →
      IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 →
      (∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z)) →
      (∀ ab1 ab2, IsAtlasHolOn O2.OY O2.phiY Set.univ (fun z : ℂ × ℂ => O2.Q x2 ab1 ab2 z)) →
      (∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w) →
      (∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w) →
      (∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
        Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i)) →
      (∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
        Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j)) →
      (∀ i1 i2, IsOpen (O1.OOp i1 i2) ∧ f1IsConic (O1.OOp i1 i2) ∧ O1.OOp i1 i2 ⊆ O1.UOp i1 ∧
        Set.MapsTo f1PhaseToContact (O1.OOp i1 i2) (O1.OY i1 i2)) →
      (∀ j1 j2, IsOpen (O2.OOp j1 j2) ∧ f1IsConic (O2.OOp j1 j2) ∧ O2.OOp j1 j2 ⊆ O2.UOp j1 ∧
        Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2)) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i1 i2,
        AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i1 → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i2 →
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) t ∈ O1.OOp i1 i2) →
      (∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 → ∀ j1 j2,
        AtlasInChart O2.OY (O2.Q x2 ab1' ab2' z') j1 → AtlasInChart O2.OY (O2.Q x2 ab1' ab2' z') j2 →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j1) t' ∈ O2.OOp j1 j2) →
      (∀ i1 i2, f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
        (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2))) →
      (∀ j1 j2, f1IsSheafLocalOpMap (O2.UOp j2) (O2.OOp j1 j2) (O2.phiOp j1 j2)
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2))) →
      OpIsLocallyStandardModuleAtV2 O1 0 → h4HasOrder0SymbolLawAt O1 0 →
      OpIsLocallyStandardModuleAtV2 O2 x2 → h4HasOrder0SymbolLawAt O2 x2 →
      O1.coneFrame 0 ≠ 0 → c_frame ≠ 0 →
      (∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i) →
      (∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j) →
      IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f →
      IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv →
      (∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
        AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p) →
      (∀ i j, DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j}) →
      (∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
        h.unit i j y ≠ 0 ∧
        ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
          h.unit i j y * O1.alphaY i y w) →
      (∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
        AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
        AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
        h.unit i2 j2 y2 * O1.cY i i2 y =
          O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y) →
      (∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ),
        ∃ (i : ι) (j : κ) (q' : ℂ × ℂ), Allowed i j ∧
          P1P1Same ab1' ab2' z' (O2.modPatch j).1 (O2.modPatch j).2 q' ∧
          (q', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j) →
      (∀ i j, Allowed i j →
        f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j)
          (opCompPhaseMap O1 h i j)) →
      (∀ i1 i2 j1 j2, Allowed i1 j1 → Allowed i2 j2 →
        let Dov := opCompDov O1 O2 h i1 i2 j1 j2
        f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
        f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
        f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
        f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
          Set.MapsTo (fun q =>
            opCompPhaseMap O1 h i2 j2
              (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt (kOp i1 j1 (O1.phiOp i1 i2 P))
              (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P)))
                (f1ZAdjoint 0 (TOp i1 i2 j1 j2)))) →
      ∃ FMod : ι → κ → OpModSec → OpModSec,
        (∀ i j, Allowed i j →
          (∀ W_src W_tgt, OpCompModPair O1 O2 h i j W_src W_tgt →
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
              opModEqOn W_src m1 m2 → opModEqOn W_tgt (FMod i j m1) (FMod i j m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
              opModEqOn W_tgt (FMod i j (opModAdd m1 m2))
                (opModAdd (FMod i j m1) (FMod i j m2))) ∧
            (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
              opModEqOn W_tgt (FMod i j (opModSmul c v)) (opModSmul c (FMod i j v))) ∧
            (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (FMod i j v))) ∧
          (∃ inv : OpModSec → OpModSec,
            ∀ W_src W_tgt, OpCompModBiPair O1 O2 h i j W_src W_tgt →
              (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
                opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
              (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
                opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
              (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
                opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
              (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
              (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (FMod i j v)) v) ∧
              (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (FMod i j (inv v)) v)) ∧
          (∀ U_src U_tgt W_src W_tgt,
            OpCompModPair O1 O2 h i j W_src W_tgt →
            OpModDomLiftsInto O1 0 i U_src W_src →
            OpModDomLiftsInto O2 x2 j U_tgt W_tgt →
            U_tgt ⊆ opCompDtgt O1 O2 h i j →
            Set.MapsTo (opCompPhaseMap O1 h i j) U_tgt U_src →
            ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
              opModEqOn W_tgt (FMod i j (O1.modAct 0 i P v))
                (O2.modAct x2 j (kOp i j P) (FMod i j v)))) ∧
        (∀ i1 i2 j1 j2 W_src W_ov, Allowed i1 j1 → Allowed i2 j2 →
          IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
          W_src ⊆ opCompModDsrcV2 O1 O2 h i2 j2 ∩ opModDomOv O1 0 i2 i1 →
          IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
          W_ov ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 →
          (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
            AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
              (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 q1)
              (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt'.1) →
            (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) q1, pt'.2) ∈ W_src) →
          ∀ d v, opModIsAnalytic d W_src v →
            opModEqOn W_ov (FMod i1 j1 (O1.tauMod 0 i1 i2 v))
              (O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (FMod i2 j2 v)))) ∧
        (∀ (i : ι) (j : κ) (q0 q0' : ℂ × ℂ), Allowed i j →
          let σ := O1.modPatch i
          let τ := O2.modPatch j
          let p := O1.Q 0 σ.1 σ.2 q0
          let p' := O2.Q x2 τ.1 τ.2 q0'
          AtlasInChart O1.OY p i →
          atlasCoord O1.phiY p i ∈ h.Vsrc i →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p p' →
          (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j →
          opModPrincipal 0
            (FMod i j (opModSmul (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0)) q0' 1 =
            (h.unit i j (atlasCoord O1.phiY p i))⁻¹ * (c_frame * O2.skyFrame x2 j q0')))

end ProjectiveTwistorEinsteinGerms.Cards

end
