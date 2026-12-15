module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-a2a: Finite-Refinement Operator & Module Overlap Descent
(`T_h_4c2c_refinement_op_module_descent_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out the
operator overlap/associator and module overlap descent clauses (`C2`, `C3`, `C5`) of finite
refinement restriction for `IsRootedOpPhysicalComparisonV1` (all `Lam : ℂ` including `Lam = 0`,
zero `h4HasOrder0SymbolLaw`, zero raw `opModGen0`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c Helper 1D2b-a2a: finite-refinement restriction of operator overlap
descent (Clause 2), triple associator descent (Clause 3), and module overlap descent (Clause 5). -/
def T_h_4c2c_refinement_op_module_descent_v1 : Prop :=
  -- (1) Clause (2): Restricted TOp normalized unitarity and pairwise overlap descent.
  (∀ {Lam : ℂ} {ι κ α β α₁ β₁ : Type}
      [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {ref1 : α → ι} {ref2 : β → κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c : OpPhysicalComparison ι κ} {h' : CalibratedAffineHom α β}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs}
      {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c.affHom.base 0) rt},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
      (∀ b w, w ∈ h'.Vtgt b → AtlasSame O1.OY O1.phiY (c.affHom.fInv (ref2 b, w))
        (ref1 (h'.fInv (b, w)).1, (h'.fInv (b, w)).2)) →
      (∀ a b, h'.unit a b = c.affHom.unit (ref1 a) (ref2 b)) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h' c.spin →
      (∀ a b q, q ∈ opCompDtgt O1' O2' h' a b →
        q ∈ opCompDtgt O1 O2 c.affHom (ref1 a) (ref2 b) ∧
        opCompPhaseMap O1' h' a b q = opCompPhaseMap O1 c.affHom (ref1 a) (ref2 b) q) →
      (∀ a1 a2 b1 b2 q, q ∈ opCompDov O1' O2' h' a1 a2 b1 b2 →
        q ∈ opCompDov O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) ∧
        f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q =
          f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q) →
      (∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O2' h' a b)
        (fun P => c.kOp (ref1 a) (ref2 b) P) (opCompPhaseMap O1' h' a b)) →
      let c' : OpPhysicalComparison α β :=
        { affHom := h', spin := c.spin,
          kOp := fun a b => c.kOp (ref1 a) (ref2 b),
          TOp := fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2),
          FMod := fun a b => c.FMod (ref1 a) (ref2 b) }
      ∀ a1 a2 b1 b2, let Dov := opCompDov O1' O2' h' a1 a2 b1 b2
        f1ZIsAnalytic 0 Dov (c'.TOp a1 a2 b1 b2) ∧ f1FirstUnitClass Dov (c'.TOp a1 a2 b1 b2) ∧
        f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (c'.TOp a1 a2 b1 b2)) (c'.TOp a1 a2 b1 b2)) f1ZOne ∧
        f1ZEqOn Dov (f1ZProd 0 0 (c'.TOp a1 a2 b1 b2) (f1ZAdjoint 0 (c'.TOp a1 a2 b1 b2))) f1ZOne ∧
        ∀ (Vs Vt : Set F1PhasePt), IsOpen Vs → f1IsConic Vs → Vs ⊆ O1'.UOp a2 →
          IsOpen Vt → f1IsConic Vt → Vt ⊆ Dov →
          Set.MapsTo (fun q => opCompPhaseMap O1' h' a2 b2
            (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q)) Vt Vs →
          ∀ m P, f1ZIsAnalytic m Vs P →
            f1ZEqOn Vt (c'.kOp a1 b1 (O1'.phiOp a1 a2 P))
              (f1ZProd m 0 (f1ZProd 0 m (c'.TOp a1 a2 b1 b2) (O2'.phiOp b1 b2 (c'.kOp a2 b2 P)))
                (f1ZAdjoint 0 (c'.TOp a1 a2 b1 b2)))) ∧
  -- (2) Clause (3): Restricted TOp triple associator descent on opCompD3.
  (∀ {Lam : ℂ} {ι κ α β α₁ β₁ : Type}
      [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {ref1 : α → ι} {ref2 : β → κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c : OpPhysicalComparison ι κ} {h' : CalibratedAffineHom α β}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs}
      {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c.affHom.base 0) rt},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
      (∀ a, O1'.UY a ⊆ c.affHom.Vsrc (ref1 a)) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
      (∀ b, h'.Vtgt b ⊆ O2'.UY b ∩ c.affHom.Vtgt (ref2 b)) →
      (∀ b w, w ∈ h'.Vtgt b → AtlasSame O1.OY O1.phiY (c.affHom.fInv (ref2 b, w))
        (ref1 (h'.fInv (b, w)).1, (h'.fInv (b, w)).2)) →
      (∀ a b, h'.unit a b = c.affHom.unit (ref1 a) (ref2 b)) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h' c.spin →
      (∀ a1 a2 a3 b1 b2 b3 q, q ∈ opCompD3 O1' O2' h' a1 a2 a3 b1 b2 b3 →
        q ∈ opCompD3 O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref1 a3) (ref2 b1) (ref2 b2) (ref2 b3)) →
      (∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O2' h' a b)
        (fun P => c.kOp (ref1 a) (ref2 b) P) (opCompPhaseMap O1' h' a b)) →
      let c' : OpPhysicalComparison α β :=
        { affHom := h', spin := c.spin,
          kOp := fun a b => c.kOp (ref1 a) (ref2 b),
          TOp := fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2),
          FMod := fun a b => c.FMod (ref1 a) (ref2 b) }
      ∀ a1 a2 a3 b1 b2 b3, let D3 := opCompD3 O1' O2' h' a1 a2 a3 b1 b2 b3
        f1ZEqOn D3
          (f1ZProd 0 0 (f1ZProd 0 0 (c'.TOp a1 a2 b1 b2) (O2'.phiOp b1 b2 (c'.TOp a2 a3 b2 b3)))
            (O2'.COp b1 b2 b3))
          (f1ZProd 0 0 (c'.kOp a1 b1 (O1'.COp a1 a2 a3)) (c'.TOp a1 a3 b1 b3))) ∧
  -- (3) Clause (5): Restricted FMod overlap descent using local angle maps from h4HasSliceGluedModuleMapsV1.
  (∀ {Lam : ℂ} {ι κ α β α₁ β₁ γ δ : Type}
      [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁] [Fintype γ] [Fintype δ]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {ref1 : α → ι} {ref2 : β → κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c : OpPhysicalComparison ι κ} {h' : CalibratedAffineHom α β}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      {keep1 : MPt → α → H3ModQ → Prop} {keep2 : MPt → β → H3ModQ → Prop}
      {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs}
      {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
      {Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt)) keep1}
      {Ct'' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => h'.base 0) keep2},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
      h4HasLocalSkyModuleDataV1 O1 0 →
      h4HasLocalSkyModuleDataV1 O1' 0 → h4HasLocalSkyModuleDataV1 O2' (c.affHom.base 0) →
      h4IsOpRefinementNear O1 O1' ref1 0 → h4IsOpRefinementNear O2 O2' ref2 (c.affHom.base 0) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
      h'.base = c.affHom.base →
      (∀ p q, AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f p q →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f (ref1 p.1, p.2) (ref2 q.1, q.2)) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h' c.spin →
      (∀ a1 a2 b1 b2 q, q ∈ opCompDov O1' O2' h' a1 a2 b1 b2 →
        q ∈ opCompDov O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) ∧
        f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q =
          f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q) →
      (∀ a b Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
        OpCompModPair O1 O2 c.affHom (ref1 a) (ref2 b) Ws Wt) →
      (∀ b U W, OpModDomLiftsInto O2' (c.affHom.base 0) b U W →
        OpModDomLiftsInto O2 (c.affHom.base 0) (ref2 b) U W) →
      h4HasSliceGluedModuleMapsV1 O1' O2' h' (fun a b => c.kOp (ref1 a) (ref2 b))
        (fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2)) Cs' Ct'' →
      (∀ a b,
        (∀ Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
          (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Ws m1 m2 →
            opModEqOn Wt (c.FMod (ref1 a) (ref2 b) m1) (c.FMod (ref1 a) (ref2 b) m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
            opModEqOn Wt (c.FMod (ref1 a) (ref2 b) (opModAdd m1 m2))
              (opModAdd (c.FMod (ref1 a) (ref2 b) m1) (c.FMod (ref1 a) (ref2 b) m2))) ∧
          (∀ d (c0 : ℂ) v, opModIsAnalytic d Ws v →
            opModEqOn Wt (c.FMod (ref1 a) (ref2 b) (opModSmul c0 v))
              (opModSmul c0 (c.FMod (ref1 a) (ref2 b) v))) ∧
          (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (c.FMod (ref1 a) (ref2 b) v)))) →
      let x2 := c.affHom.base 0
      let c' : OpPhysicalComparison α β :=
        { affHom := h', spin := c.spin,
          kOp := fun a b => c.kOp (ref1 a) (ref2 b),
          TOp := fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2),
          FMod := fun a b => c.FMod (ref1 a) (ref2 b) }
      ∀ a1 a2 b1 b2 Ws Wov,
        IsOpen Ws ∧ (∀ pt ∈ Ws, pt.2 ≠ 0 ∧ ∀ c0 : ℂ, c0 ≠ 0 → (pt.1, c0 * pt.2) ∈ Ws) →
        Ws ⊆ opCompModDsrcV2 O1' O2' h' a2 b2 ∩ opModDomOv O1' 0 a2 a1 →
        IsOpen Wov ∧ (∀ pt ∈ Wov, pt.2 ≠ 0 ∧ ∀ c0 : ℂ, c0 ≠ 0 → (pt.1, c0 * pt.2) ∈ Wov) →
        Wov ⊆ opCompModDovV2 O1' O2' h' a1 a2 b1 b2 →
        (∀ pt' ∈ Wov, ∀ q1 : ℂ × ℂ,
          AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f
            (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 q1)
            (O2'.Q x2 (O2'.modPatch b1).1 (O2'.modPatch b1).2 pt'.1) →
          (p1p1Coord (O1'.modPatch a1) (O1'.modPatch a2) q1, pt'.2) ∈ Ws) →
        ∀ d v, opModIsAnalytic d Ws v →
          opModEqOn Wov (c'.FMod a1 b1 (O1'.tauMod 0 a1 a2 v))
            (O2'.modAct x2 b1 (c'.TOp a1 a2 b1 b2) (O2'.tauMod x2 b1 b2 (c'.FMod a2 b2 v))))

end ProjectiveTwistorEinsteinGerms.Cards

end
