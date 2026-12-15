module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_root_chart_selected_physical_counit_v1

/-!
# Appendix H.4 Pure Definition: Rooted Physical Operator Comparison (`D_h_4_rooted_physical_comparison_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; single public definition) providing
`IsRootedOpPhysicalComparisonV1`: the paper-faithful rooted physical operator comparison predicate
matching manuscript Definition H.1 (L4563) and Theorem H.4 (L4756).

Retains clauses (0)–(5) and the whole-parameter cone local-system isomorphism `hF` of
`IsOpPhysicalComparisonV2` verbatim, while replacing the raw `opModPrincipal 0` evaluation on
`opModGen0` (`D_h_1_operator_domain_v2` L681–685) with the intrinsic sky-covering rooted slit-mark
comparison `h4GluedSliceWindowSlitMarkComparisonV1` relative to the supplied projective root
atlases `Cs` and `Ct`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Rooted physical operator comparison predicate (`v1`, Definition H.1 / H.4):
retains clauses (0)–(5) and the whole-parameter cone local-system isomorphism `hF` of
`IsOpPhysicalComparisonV2`, replacing the raw degree-0 `opModGen0` array evaluation with the
intrinsic sky-covering rooted slit-mark comparison `h4GluedSliceWindowSlitMarkComparisonV1`
relative to the supplied projective root atlases `Cs` and `Ct`. -/
def IsRootedOpPhysicalComparisonV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
    (comp : OpPhysicalComparison ι κ)
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => comp.affHom.base 0) rt) :
    Prop :=
  let x2 : MPt := comp.affHom.base 0
  IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
    rho2 E2 phi2 psi2 comp.affHom comp.spin ∧
  OpIsLocallyStandardModuleAtV2 O2 x2 ∧
  (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
    AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
    atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ comp.affHom.Vsrc i) ∧
  (∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
    AtlasInChart O2.OY (O2.Q x2 ab1' ab2' z') j →
    atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j ∈ comp.affHom.Vtgt j ∧
    ∀ t' : ℂ, t' ≠ 0 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j) t' ∈ O2.UOp j) ∧
  -- (1) Sheaf-local algebra comparison maps kOp i j.
  (∀ i j,
    f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 comp.affHom i j)
      (comp.kOp i j) (opCompPhaseMap O1 comp.affHom i j)) ∧
  -- (2) Normalized unitary TOp and sheaf-local pairwise overlap descent.
  (∀ i1 i2 j1 j2,
    let Dov := opCompDov O1 O2 comp.affHom i1 i2 j1 j2
    f1ZIsAnalytic 0 Dov (comp.TOp i1 i2 j1 j2) ∧
    f1FirstUnitClass Dov (comp.TOp i1 i2 j1 j2) ∧
    f1ZEqOn Dov
      (f1ZProd 0 0 (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2)) (comp.TOp i1 i2 j1 j2)) f1ZOne ∧
    f1ZEqOn Dov
      (f1ZProd 0 0 (comp.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2))) f1ZOne ∧
    ∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
      Set.MapsTo (fun q =>
        opCompPhaseMap O1 comp.affHom i2 j2
          (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
      ∀ m P, f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt
          (comp.kOp i1 j1 (O1.phiOp i1 i2 P))
          (f1ZProd m 0
            (f1ZProd 0 m (comp.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (comp.kOp i2 j2 P)))
            (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2)))) ∧
  -- (3) Triple overlap associator descent retaining both COp^s and COp^t.
  (∀ i1 i2 i3 j1 j2 j3,
    let D3 := opCompD3 O1 O2 comp.affHom i1 i2 i3 j1 j2 j3
    f1ZEqOn D3
      (f1ZProd 0 0
        (f1ZProd 0 0 (comp.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (comp.TOp i2 i3 j2 j3)))
        (O2.COp j1 j2 j3))
      (f1ZProd 0 0 (comp.kOp i1 j1 (O1.COp i1 i2 i3)) (comp.TOp i1 i3 j1 j3))) ∧
  -- (4) Sheaf-local invertible analytic kOp-semilinear module isomorphisms FMod i j.
  (∀ i j,
    (∀ W_src W_tgt, OpCompModPair O1 O2 comp.affHom i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 →
        opModEqOn W_tgt (comp.FMod i j m1) (comp.FMod i j m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (comp.FMod i j (opModAdd m1 m2))
          (opModAdd (comp.FMod i j m1) (comp.FMod i j m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (comp.FMod i j (opModSmul c v)) (opModSmul c (comp.FMod i j v))) ∧
      (∀ d v, opModIsAnalytic d W_src v →
        opModIsAnalytic d W_tgt (comp.FMod i j v))) ∧
    (∃ inv : OpModSec → OpModSec,
      ∀ W_src W_tgt, OpCompModBiPair O1 O2 comp.affHom i j W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
          opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
          opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
          opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (comp.FMod i j v)) v) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (comp.FMod i j (inv v)) v)) ∧
    (∀ U_src U_tgt W_src W_tgt,
      OpCompModPair O1 O2 comp.affHom i j W_src W_tgt →
      OpModDomLiftsInto O1 0 i U_src W_src →
      OpModDomLiftsInto O2 x2 j U_tgt W_tgt →
      U_tgt ⊆ opCompDtgt O1 O2 comp.affHom i j →
      Set.MapsTo (opCompPhaseMap O1 comp.affHom i j) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt
          (comp.FMod i j (O1.modAct 0 i P v))
          (O2.modAct x2 j (comp.kOp i j P) (comp.FMod i j v)))) ∧
  -- (5) Module overlap descent F_i τ^s_{ij} = T_{ij} τ^t_{ij} F_j on analytic sections.
  (∀ i1 i2 j1 j2 W_src W_ov,
    IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
    W_src ⊆ opCompModDsrcV2 O1 O2 comp.affHom i2 j2 ∩ opModDomOv O1 0 i2 i1 →
    IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
    W_ov ⊆ opCompModDovV2 O1 O2 comp.affHom i1 i2 j1 j2 →
    (∀ pt' ∈ W_ov,
      ∀ q1 : ℂ × ℂ,
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY comp.affHom.Vsrc comp.affHom.f
          (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 q1)
          (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt'.1) →
        (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) q1, pt'.2) ∈ W_src) →
    ∀ d v, opModIsAnalytic d W_src v →
      opModEqOn W_ov
        (comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v))
        (O2.modAct x2 j1 (comp.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v)))) ∧
  -- (6a) Universal whole-parameter cone local-system isomorphism.
  (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
    ∀ᶠ x in 𝓝 (0 : MPt),
      O1.coneFrame x ≠ 0 ∧ O2.coneFrame (comp.affHom.base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (O2.coneLocSys (comp.affHom.base x)) (O1.coneLocSys x) (hF x) ∧
      hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x =
        O2.coneFrame (comp.affHom.base x)) ∧
  -- (6b) Sky-covering rooted slit-mark comparison in the supplied projective root atlases.
  (∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cs Ct),
    (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
      P1P1Same a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w ∧
      (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
    ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R comp.FMod)

end ProjectiveTwistorEinsteinGerms.Cards

end
