module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H2b): Moving-Basepoint Module Composition
(Analyticity, Bijectivity, Action Intertwining) and `(F3, T3)` Overlap Descent
(`T_h_4c2c_moving_comp_mod_helper_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; single public proposition):
for any `Lam : ℂ` (including `Lam = 0`), arbitrary moving `(0, x2, x3)` with `x2 := c1.affHom.base 0`
and `x3 := h2.base 0 = g.base 0`, arbitrary full spin `s3`, both canonically recentered
`F2 = FMod2_x2` (Clause 2a) and literal supplied `c2_x2.FMod` (Clause 2b), and two-part target
refinement `O3'` where `g.Vtgt b = ∅` on `n_zero` charts, proves:
1. Module analyticity, local bijectivity (with inverse), and action intertwining for
   `F3 a b = F2 (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)` at moving `(0, x2, x3)`.
2. `(F3, T3)` module overlap descent at moving `x3`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H2b): moving-basepoint composed module analyticity,
local bijectivity, action intertwining, and `(F3, T3)` overlap descent on `(O1', O3', g)`. -/
def T_h_4c2c_moving_comp_mod_helper_v1 : Prop :=
  ∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho2 rho3 : ℝ}
    {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {k2 : ι₂ → ι₃ → F1ZSym → F1ZSym} {T2 : ι₂ → ι₂ → ι₃ → ι₃ → F1ZSym}
    {F2 : ι₂ → ι₃ → OpModSec → OpModSec}
    {g : CalibratedAffineHom (Fin m) (Fin n)} {s3 : FullSpinGroup.Spin}
    {r1 : MPt → ι₁ → H3ModQ → Prop}
    {r2x : MPt → ι₂ → H3ModQ → Prop}
    {r2pb : MPt → ι₂ → H3ModQ → Prop}
    {r3x : MPt → ι₃ → H3ModQ → Prop}
    (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
    (C2_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2)
      (fun _ => c1.affHom.base 0) r2x)
    (C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂)
      (fun _ : MPt => h4ReindexPointV1 O2 c1.affHom.base) (fun _ => (0 : MPt)) r2pb)
    (C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3)
      (fun _ => h2.base 0) r3x),
    g.base 0 = h2.base 0 →
    let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
    let x3 : MPt := h2.base 0
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => k2 (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
      f1ZProd 0 0
        (k2 (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
        (T2 (mid b1) (mid b2) (p3 b1) (p3 b2))
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b =>
      F2 (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    IsIndependentOperatorObjectV2 Lam O1 →
    IsIndependentOperatorObjectV2 Lam O2_pb →
    IsIndependentOperatorObjectV2 Lam O3 →
    IsIndependentOperatorObjectV2 Lam O1' →
    IsIndependentOperatorObjectV2 Lam O3' →
    h4HasLocalSkyModuleDataV1 O3 x3 →
    h4HasLocalSkyModuleDataV1 O3' x3 →
    IsOpFiniteRefinementV2 O1 O1' p1 →
    IsOpFiniteRefinementV2 O3 O3' p3 →
    h4IsOpRefinementNear O3 O3' p3 x3 →
    h4RootSliceStandardAtV1 C1 →
    h4RootSliceStandardAtV1 C2_pb →
    h4RootSliceStandardAtV1 C3_x3 →
    (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → r1 0 i q) →
    (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2_pb.modDom 0 j → r2pb 0 j q) →
    (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom x3 k → r3x x3 k q) →
    C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
    C2_pb.flat 0 ((false, false), false) f1CalibratedConePt = O2_pb.coneFrame 0 →
    C3_x3.flat x3 ((false, false), false) f1CalibratedConePt = O3.coneFrame x3 →
    IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 C1 C2_x2 →
    IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h2 s2 →
    (∀ j k, f1IsSheafLocalOpMap (O2_pb.UOp j) (opCompDtgt O2_pb O3 h2 j k)
      (k2 j k) (opCompPhaseMap O2_pb h2 j k)) →
    (∀ j1 j2 k1 k2',
      let Dov := opCompDov O2_pb O3 h2 j1 j2 k1 k2'
      f1ZIsAnalytic 0 Dov (T2 j1 j2 k1 k2') ∧
      f1FirstUnitClass Dov (T2 j1 j2 k1 k2') ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T2 j1 j2 k1 k2')) (T2 j1 j2 k1 k2')) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T2 j1 j2 k1 k2') (f1ZAdjoint 0 (T2 j1 j2 k1 k2'))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O2_pb.UOp j2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O2_pb h2 j2 k2'
          (f1ContactSymplect (O3.phiY k1 k2') (O3.cY k1 k2') q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k2 j1 k1 (O2_pb.phiOp j1 j2 P))
            (f1ZProd m 0 (f1ZProd 0 m (T2 j1 j2 k1 k2') (O3.phiOp k1 k2' (k2 j2 k2' P)))
              (f1ZAdjoint 0 (T2 j1 j2 k1 k2')))) →
    ((∃ M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 h2 k2 T2 C2_pb C3_x3,
        F2 = Classical.choose (Classical.choose_spec M2)) ∨
      IsRootedOpPhysicalComparisonV1 O2_pb O3 rho3 E3 phi3 psi3
        ⟨h2, s2, k2, T2, F2⟩ C2_pb C3_x3) →
    IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s3 →
    (∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O3' g a b)
      (k3 a b) (opCompPhaseMap O1' g a b)) →
    (∀ a1 a2 b1 b2, f1ZIsAnalytic 0 (opCompDov O1' O3' g a1 a2 b1 b2) (T3 a1 a2 b1 b2)) →
    (∀ a b,
      opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2_pb O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b) (p3 b))
        (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        opCompPhaseMap O1' g a b q =
          opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        atlasCoord O1.phiY
          (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2_pb h2 (mid b) (p3 b) q)))
          (p1 a) ∈ c1.affHom.Vsrc (p1 a))) →
    (∀ a1 a2 b1 b2,
      opCompDov O1' O3' g a1 a2 b1 b2 ⊆
        opCompDov O2_pb O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2_pb h2 (mid b1) (p3 b1))
        (opCompDov O1' O3' g a1 a2 b1 b2)
        (opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2,
        atlasCoord O2_pb.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
        atlasCoord O2_pb.phiY
          (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈
          h2.Vsrc (mid b2))) →
    (∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b →
      ∃ q2 : ℂ × ℂ,
        (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩
          opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) ∧
        AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
          (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
          (O3.Q x3 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
        ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
            (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1)
            (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
          AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY c1.affHom.Vsrc c1.affHom.f
            (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
            (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)) →
    -- (1) Module analyticity, local bijectivity (with inverse), and action intertwining for F3.
    (∀ a b,
      (∀ W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (F3 a b m1) (F3 a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (F3 a b (opModAdd m1 m2)) (opModAdd (F3 a b m1) (F3 a b m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (F3 a b (opModSmul c v)) (opModSmul c (F3 a b v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (F3 a b v))) ∧
      (∃ inv : OpModSec → OpModSec,
        ∀ W_src W_tgt, OpCompModBiPair O1' O3' g a b W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
            opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (F3 a b v)) v) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (F3 a b (inv v)) v)) ∧
      (∀ U_src U_tgt W_src W_tgt,
        OpCompModPair O1' O3' g a b W_src W_tgt →
        OpModDomLiftsInto O1' 0 a U_src W_src →
        OpModDomLiftsInto O3' (g.base 0) b U_tgt W_tgt →
        U_tgt ⊆ opCompDtgt O1' O3' g a b →
        Set.MapsTo (opCompPhaseMap O1' g a b) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (F3 a b (O1'.modAct 0 a P v))
            (O3'.modAct (g.base 0) b (k3 a b P) (F3 a b v)))) ∧
    -- (2) Module overlap descent for (F3, T3) at moving x3.
    (∀ a1 a2 b1 b2 W_src W_ov,
      IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 O1' O3' g a2 b2 ∩ opModDomOv O1' 0 a2 a1 →
      IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 O1' O3' g a1 a2 b1 b2 →
      (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
        AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
          (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 q1)
          (O3'.Q (g.base 0) (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt'.1) →
        (p1p1Coord (O1'.modPatch a1) (O1'.modPatch a2) q1, pt'.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov (F3 a1 b1 (O1'.tauMod 0 a1 a2 v))
          (O3'.modAct (g.base 0) b1 (T3 a1 a2 b1 b2)
            (O3'.tauMod (g.base 0) b1 b2 (F3 a2 b2 v))))

end ProjectiveTwistorEinsteinGerms.Cards

end
