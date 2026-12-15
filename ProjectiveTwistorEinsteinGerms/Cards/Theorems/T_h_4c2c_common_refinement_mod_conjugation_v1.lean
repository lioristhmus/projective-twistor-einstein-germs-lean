module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-b2b2: Common-Refinement Conjugated Module Maps
(`T_h_4c2c_common_refinement_mod_conjugation_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing Clauses
(4) and (5) of `IsOpPhysicalComparisonV2` (sheaf-local invertible analytic `kOp2`-semilinear
module isomorphism `FMod2` and `TOp2`-intertwining module overlap descent) for the conjugated
comparison on a common refinement `(O1_C, O2_C)` induced from `c2 : O1_B → O2_B` via
`O1.tauMod`/`O2.tauMod` (for ALL `Lam : ℂ` including `Lam = 0`, zero `h4HasOrder0SymbolLaw`,
zero raw `opModGen0`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c Helper 1D2b-b2b2: conjugated module maps `FMod2` on a common
refinement `(O1_C, O2_C)` obeying Clauses (4) and (5) relative to `(kOp2, TOp2)`. -/
def T_h_4c2c_common_refinement_mod_conjugation_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {α₂ β₂ : Type} [Fintype α₂] [Fintype β₂]
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt},
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
    IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
    IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
    IsOpFiniteRefinementV2 O1 O1_C r1C → IsOpFiniteRefinementV2 O2 O2_C r2C →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (c2.affHom.base 0) →
    h4HasLocalSkyModuleDataV1 O1_B 0 → h4HasLocalSkyModuleDataV1 O2_B (c2.affHom.base 0) →
    h4HasLocalSkyModuleDataV1 O1_C 0 → h4HasLocalSkyModuleDataV1 O2_C (c2.affHom.base 0) →
    h4IsOpRefinementNear O1 O1_B r1B 0 → h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0) →
    h4IsOpRefinementNear O1 O1_C r1C 0 → h4IsOpRefinementNear O2 O2_C r2C (c2.affHom.base 0) →
    IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2 →
    h2C.base = c2.affHom.base →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C c2.spin →
    (∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a))) →
    (∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b))) →
    (∀ a, O1_C.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (O1_C.UOp a) (O1_B.UOp (p1B a))) →
    (∀ b, O2_C.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (O2_C.UOp b) (O2_B.UOp (p2B b))) →
    (∀ a1 a2, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.OOp a1 a2) (O1_B.OOp (p1B a1) (p1B a2) ∩
        O1.O3Op (r1B (p1B a1)) (r1C a1) (r1C a2) ∩ O1.O3Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2))) →
    (∀ b1 b2, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.OOp b1 b2) (O2_B.OOp (p2B b1) (p2B b2)) ∧
      O2_C.OOp b1 b2 ⊆ O2.O3Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) ∩ O2.O3Op (r2C b1) (r2C b2) (r2B (p2B b2))) →
    (∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q))) →
    (∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u)) →
    (∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) a b z) (p2B v)) →
    (∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0)) →
    (∀ v, ∀ pt ∈ O2_C.modDom (c2.affHom.base 0) v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0)) →
    (∀ u v y, y ∈ h2C.Vsrc u → AtlasInChart O2_C.OY (h2C.f (u, y)) v →
      AtlasInChart O2_B.OY (c2.affHom.f (p1B u, O1.phiY (r1C u) (r1B (p1B u)) y)) (p2B v) ∧
      atlasCoord O2_C.phiY (h2C.f (u, y)) v =
        O2.phiY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, O1.phiY (r1C u) (r1B (p1B u)) y)) (p2B v))) →
    (∀ u v y2, y2 ∈ h2C.Vtgt v → AtlasInChart O1_C.OY (h2C.fInv (v, y2)) u →
      atlasCoord O1_C.phiY (h2C.fInv (v, y2)) u ∈ h2C.Vsrc u) →
    let x2 := c2.affHom.base 0
    let kOp2 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b =>
      O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘ O1.phiOp (r1B (p1B a)) (r1C a)
    let TOp2 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
      let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
        (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
      let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
        (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
      f1ZProd 0 0 (O2.phiOp (r2C b1) (r2B (p2B b1)) (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
        (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2)))) dT
    let FMod2 : Fin m → Fin n → OpModSec → OpModSec := fun a b =>
      O2.tauMod x2 (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘ O1.tauMod 0 (r1B (p1B a)) (r1C a)
    (∀ i j,
      (∀ W_src W_tgt, OpCompModPair O1_C O2_C h2C i j W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (FMod2 i j m1) (FMod2 i j m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (FMod2 i j (opModAdd m1 m2)) (opModAdd (FMod2 i j m1) (FMod2 i j m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (FMod2 i j (opModSmul c v)) (opModSmul c (FMod2 i j v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (FMod2 i j v))) ∧
      (∃ inv : OpModSec → OpModSec,
        ∀ W_src W_tgt, OpCompModBiPair O1_C O2_C h2C i j W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
            opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (FMod2 i j v)) v) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (FMod2 i j (inv v)) v)) ∧
      (∀ U_src U_tgt W_src W_tgt,
        OpCompModPair O1_C O2_C h2C i j W_src W_tgt →
        OpModDomLiftsInto O1_C 0 i U_src W_src → OpModDomLiftsInto O2_C (h2C.base 0) j U_tgt W_tgt →
        U_tgt ⊆ opCompDtgt O1_C O2_C h2C i j →
        Set.MapsTo (opCompPhaseMap O1_C h2C i j) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (FMod2 i j (O1_C.modAct 0 i P v))
            (O2_C.modAct (h2C.base 0) j (kOp2 i j P) (FMod2 i j v)))) ∧
    (∀ i1 i2 j1 j2 W_src W_ov,
      IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 O1_C O2_C h2C i2 j2 ∩ opModDomOv O1_C 0 i2 i1 →
      IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 O1_C O2_C h2C i1 i2 j1 j2 →
      (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
          (O1_C.Q 0 (O1_C.modPatch i1).1 (O1_C.modPatch i1).2 q1)
          (O2_C.Q (h2C.base 0) (O2_C.modPatch j1).1 (O2_C.modPatch j1).2 pt'.1) →
        (p1p1Coord (O1_C.modPatch i1) (O1_C.modPatch i2) q1, pt'.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov (FMod2 i1 j1 (O1_C.tauMod 0 i1 i2 v))
          (O2_C.modAct (h2C.base 0) j1 (TOp2 i1 i2 j1 j2)
            (O2_C.tauMod (h2C.base 0) j1 j2 (FMod2 i2 j2 v))))

end ProjectiveTwistorEinsteinGerms.Cards

end
