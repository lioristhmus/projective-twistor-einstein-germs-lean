module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1

/-!
# Appendix H.4 Block C2c Helper: Composed Operator, Module Action/Overlap, and Slit-Mark Comparison
(`T_h_4c2c_rooted_composition_mod_slit_helper_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
the four core verification steps of rooted operator/module composition from
`T_h_4c2c_rooted_composition_and_central_spin_v1`:
1. Sheaf-local operator map, 2-cocycle conjugation, and 3-cocycle compatibility for the composed
   `(k3, T3)` on finite refinements;
2. Module-map analyticity, local bijectivity, and operator-action intertwining for composed `F3`;
3. Module overlap cocycle intertwining for `(F3, T3)`;
4. Glued slice-window slit-mark comparison `h4GluedSliceWindowSlitMarkComparisonV1` for `F3`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c helper: operator sheaf/cocycle composition, module-map action and
overlap intertwining, and glued slice-window slit-mark comparison for composed rooted physical
comparisons on finite refinements. -/
def T_h_4c2c_rooted_composition_mod_slit_helper_v1 : Prop :=
  -- (1) Composed operator sheaf-local map, 2-cocycle conjugation, and 3-cocycle law.
  (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => c1.affHom.base 0) r2}
    {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => c2.affHom.base 0) r3}
    (_ : IsIndependentOperatorObjectV2 Lam O1) (_ : IsIndependentOperatorObjectV2 Lam O2) (_ : IsIndependentOperatorObjectV2 Lam O3)
    (_ : IsIndependentOperatorObjectV2 Lam O1') (_ : IsIndependentOperatorObjectV2 Lam O3')
    (_ : IsOpFiniteRefinementV2 O1 O1' p1) (_ : IsOpFiniteRefinementV2 O3 O3' p3)
    (_ : ∀ a b, O1'.phiOp a b = O1.phiOp (p1 a) (p1 b))
    (_ : ∀ a b c, O1'.COp a b c = O1.COp (p1 a) (p1 b) (p1 c))
    (_ : ∀ a b, O3'.phiY a b = O3.phiY (p3 a) (p3 b) ∧ O3'.cY a b = O3.cY (p3 a) (p3 b))
    (_ : ∀ a b, O3'.phiOp a b = O3.phiOp (p3 a) (p3 b))
    (_ : ∀ a b c, O3'.COp a b c = O3.COp (p3 a) (p3 b) (p3 c))
    (_ : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 Ct1)
    (_ : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 Ct2)
    (_ : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g (c2.spin * c1.spin))
    (_ : ∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a → atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a)
    (_ : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧ Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a)))
    (_ : ∀ a1 a2 b1 b2, opCompDov O1' O3' g a1 a2 b1 b2 ⊆ opCompDov O2 O3 c2.affHom (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompDov O1' O3' g a1 a2 b1 b2) (opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ c2.affHom.Vsrc (mid b1) ∧ atlasCoord O2.phiY (c2.affHom.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ c2.affHom.Vsrc (mid b2)))
    (_ : ∀ a1 a2 a3 b1 b2 b3, opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3 ⊆ opCompD3 O2 O3 c2.affHom (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3) (opCompD3 O1 O2 c1.affHom (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3))),
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 => f1ZProd 0 0 (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2))) (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))
    (∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O3' g a b) (k3 a b) (opCompPhaseMap O1' g a b)) ∧
    (∀ a1 a2 b1 b2, let Dov := opCompDov O1' O3' g a1 a2 b1 b2; f1ZIsAnalytic 0 Dov (T3 a1 a2 b1 b2) ∧ f1FirstUnitClass Dov (T3 a1 a2 b1 b2) ∧ f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T3 a1 a2 b1 b2)) (T3 a1 a2 b1 b2)) f1ZOne ∧ f1ZEqOn Dov (f1ZProd 0 0 (T3 a1 a2 b1 b2) (f1ZAdjoint 0 (T3 a1 a2 b1 b2))) f1ZOne ∧ ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O1'.UOp a2 → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov → Set.MapsTo (fun q => opCompPhaseMap O1' g a2 b2 (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) V_tgt V_src → ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (k3 a1 b1 (O1'.phiOp a1 a2 P)) (f1ZProd m 0 (f1ZProd 0 m (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (k3 a2 b2 P))) (f1ZAdjoint 0 (T3 a1 a2 b1 b2)))) ∧
    (∀ a1 a2 a3 b1 b2 b3, f1ZEqOn (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3) (f1ZProd 0 0 (f1ZProd 0 0 (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (T3 a2 a3 b2 b3))) (O3'.COp b1 b2 b3)) (f1ZProd 0 0 (k3 a1 b1 (O1'.COp a1 a2 a3)) (T3 a1 a3 b1 b3)))) ∧
  -- (2) Composed module-map analyticity, local bijectivity, and action intertwining.
  (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3}
    (_ : IsIndependentOperatorObjectV2 Lam O1) (_ : IsIndependentOperatorObjectV2 Lam O2) (_ : IsIndependentOperatorObjectV2 Lam O3)
    (_ : IsOpFiniteRefinementV2 O1 O1' p1) (_ : IsOpFiniteRefinementV2 O3 O3' p3)
    (_ : ∀ a, O1'.modAct 0 a = O1.modAct 0 (p1 a)) (_ : ∀ b, O3'.modAct 0 b = O3.modAct 0 (p3 b))
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0) (_ : g.base 0 = 0)
    (_ : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2))
    (_ : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3))
    (_ : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 c1.affHom 0 i j → ∃ P : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) C1 (h10.symm ▸ C2), P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (_ : ∀ j k q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O2 O3 c2.affHom 0 j k → ∃ P : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) C2 (h20.symm ▸ C3), P.P.i = j ∧ P.P.j = k ∧ P.center = ![q.1, q.2])
    (_ : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a)))
    (_ : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ, (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2))
    (_ : ∀ a b pt1, pt1 ∈ opCompModDsrcV2 O1' O3' g a b → ∃ q2 q3 : ℂ × ℂ, (q3, pt1.2) ∈ opCompModDtgtV2 O1' O3' g a b ∧
      AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt1.1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) ∧
      (q2, pt1.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 pt1.1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3)),
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    ∀ a b, (∀ W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt → (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (F3 a b m1) (F3 a b m2)) ∧ (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (F3 a b (opModAdd m1 m2)) (opModAdd (F3 a b m1) (F3 a b m2))) ∧ (∀ d (c : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (F3 a b (opModSmul c v)) (opModSmul c (F3 a b v))) ∧ (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (F3 a b v))) ∧
      (∃ inv : OpModSec → OpModSec, ∀ W_src W_tgt, OpCompModBiPair O1' O3' g a b W_src W_tgt → (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 → opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧ (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 → opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧ (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v → opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧ (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧ (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (F3 a b v)) v) ∧ (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (F3 a b (inv v)) v)) ∧
      (∀ U_src U_tgt W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt → OpModDomLiftsInto O1' 0 a U_src W_src → OpModDomLiftsInto O3' (g.base 0) b U_tgt W_tgt → U_tgt ⊆ opCompDtgt O1' O3' g a b → Set.MapsTo (opCompPhaseMap O1' g a b) U_tgt U_src → ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v → opModEqOn W_tgt (F3 a b (O1'.modAct 0 a P v)) (O3'.modAct (g.base 0) b (k3 a b P) (F3 a b v)))) ∧
  -- (3) Composed module overlap cocycle intertwining.
  (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 rho3 : ℝ} {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3}
    (_ : IsIndependentOperatorObjectV2 Lam O1) (_ : IsIndependentOperatorObjectV2 Lam O2) (_ : IsIndependentOperatorObjectV2 Lam O3)
    (_ : IsIndependentOperatorObjectV2 Lam O1') (_ : IsIndependentOperatorObjectV2 Lam O3')
    (_ : IsOpFiniteRefinementV2 O3 O3' p3)
    (_ : ∀ a1 a2, O1'.tauMod 0 a1 a2 = O1.tauMod 0 (p1 a1) (p1 a2))
    (_ : ∀ b, O3'.modAct 0 b = O3.modAct 0 (p3 b)) (_ : ∀ b1 b2, O3'.tauMod 0 b1 b2 = O3.tauMod 0 (p3 b1) (p3 b2))
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0) (_ : g.base 0 = 0)
    (_ : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g (c2.spin * c1.spin))
    (_ : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2))
    (_ : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3))
    (_ : h4HasSliceGluedModuleMapsV1 O1 O2 c1.affHom c1.kOp c1.TOp C1 (h10.symm ▸ C2))
    (_ : h4HasSliceGluedModuleMapsV1 O2 O3 c2.affHom c2.kOp c2.TOp C2 (h20.symm ▸ C3))
    (_ : ∀ a b, opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 c2.affHom (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b) (p3 b)) (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, opCompPhaseMap O1' g a b q = opCompPhaseMap O1 c1.affHom (p1 a) (mid b) (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b, atlasCoord O1.phiY (c1.affHom.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 c2.affHom (mid b) (p3 b) q))) (p1 a) ∈ c1.affHom.Vsrc (p1 a)))
    (_ : ∀ a1 a2 b1 b2, opCompDov O1' O3' g a1 a2 b1 b2 ⊆ opCompDov O2 O3 c2.affHom (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2 c2.affHom (mid b1) (p3 b1)) (opCompDov O1' O3' g a1 a2 b1 b2) (opCompDov O1 O2 c1.affHom (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2, atlasCoord O2.phiY (c2.affHom.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ c2.affHom.Vsrc (mid b1) ∧ atlasCoord O2.phiY (c2.affHom.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈ c2.affHom.Vsrc (mid b2)))
    (_ : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ, (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2)),
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 => f1ZProd 0 0 (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2))) (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))
    ∀ a1 a2 b1 b2 W_src W_ov, IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) → W_src ⊆ opCompModDsrcV2 O1' O3' g a2 b2 ∩ opModDomOv O1' 0 a2 a1 → IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) → W_ov ⊆ opCompModDovV2 O1' O3' g a1 a2 b1 b2 → (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 q1) (O3'.Q (g.base 0) (O3'.modPatch b1).1 (O3'.modPatch b1).2 pt'.1) → (p1p1Coord (O1'.modPatch a1) (O1'.modPatch a2) q1, pt'.2) ∈ W_src) → ∀ d v, opModIsAnalytic d W_src v → opModEqOn W_ov (F3 a1 b1 (O1'.tauMod 0 a1 a2 v)) (O3'.modAct (g.base 0) b1 (T3 a1 a2 b1 b2) (O3'.tauMod (g.base 0) b1 b2 (F3 a2 b2 v)))) ∧
  -- (4) Composed glued slice-window slit-mark comparison.
  (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ γ₁ γ₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype γ₁] [Fintype γ₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)} {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃} {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop} {r3 : MPt → ι₃ → H3ModQ → Prop}
    {k1' : MPt → Fin m → H3ModQ → Prop} {k3' : MPt → Fin n → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2}
    {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3}
    {C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) k1'}
    {C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3') (fun _ => (0 : MPt)) k3'}
    {old1 : γ₁ → α₁} {old3 : γ₃ → α₃}
    (_ : IsIndependentOperatorObjectV2 Lam O1) (_ : IsIndependentOperatorObjectV2 Lam O2) (_ : IsIndependentOperatorObjectV2 Lam O3)
    (_ : IsIndependentOperatorObjectV2 Lam O1') (_ : IsIndependentOperatorObjectV2 Lam O3')
    (_ : IsOpFiniteRefinementV2 O1 O1' p1) (_ : IsOpFiniteRefinementV2 O3 O3' p3)
    (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0) (hg0 : g.base 0 = 0)
    (_ : IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2))
    (_ : IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3))
    (_ : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 c1.affHom 0 i j → ∃ P : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) C1 (h10.symm ▸ C2), P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (_ : ∀ j k q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O2 O3 c2.affHom 0 j k → ∃ P : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) C2 (h20.symm ▸ C3), P.P.i = j ∧ P.P.j = k ∧ P.center = ![q.1, q.2])
    (_ : h4SameOriginalRootSliceV1 C1 C1' old1) (_ : h4SameOriginalRootSliceV1 C3 C3' old3)
    (_ : ∀ s, C1.index (old1 s) = p1 (C1'.index s)) (_ : ∀ t, C3.index (old3 t) = p3 (C3'.index t))
    (_ : C1'.flat 0 = C1.flat 0) (_ : C3'.flat 0 = C3.flat 0)
    (_ : ∀ a b W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt → ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod (mid b) (p3 b) (c1.FMod (p1 a) (mid b) v)))
    (_ : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ, (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2 c1.affHom (p1 a) (mid b) ∩ opCompModDsrcV2 O2 O3 c2.affHom (mid b) (p3 b) ∧
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2))
    (_ : ∀ a b (q1 q2 q3 : ℂ × ℂ), AtlasInChart O1'.OY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a →
      AtlasInChart O2.OY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b) →
      AtlasInChart O3'.OY (O3'.Q 0 (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) →
      AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (O3.Q 0 (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) →
      g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a) =
        c2.affHom.unit (mid b) (p3 b) (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch (mid b)).1 (O2.modPatch (mid b)).2 q2) (mid b)) * c1.affHom.unit (p1 a) (mid b) (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))),
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := g) (k := k3) C1' (hg0.symm ▸ C3'), h4GluedSliceWindowSlitMarkComparisonV1 R F3)

end ProjectiveTwistorEinsteinGerms.Cards

end
