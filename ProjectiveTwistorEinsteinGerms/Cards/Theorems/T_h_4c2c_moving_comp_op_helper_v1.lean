module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H2a): Moving-Basepoint Operator Composition,
Normalized Unitary 2-Cocycle Conjugation, and 3-Cocycle Associator Descent
(`T_h_4c2c_moving_comp_op_helper_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; single public proposition):
for any `Lam : ℂ` (including `Lam = 0`), any three operator objects `O1, O2, O3`, finite
refinements `(O1', p1)` and `(O3', p3)`, any intermediate chart selector `mid : Fin n → ι₂`,
and any calibrated-affine physical arrows `(h1, s1) : O1 → O2`, `(h2, s2) : O2 → O3`, and
`(g, s3) : O1' → O3'` (at arbitrary moving basepoints and arbitrary full spins `s1, s2, s3`,
including two-part covers where `g.Vtgt b = ∅` on `n_zero` charts), proves:
1. Sheaf-locality of `k3 a b = k2 (mid b) (p3 b) ∘ k1 (p1 a) (mid b)` on `opCompDtgt O1' O3' g a b`.
2. Normalized unitarity and pairwise 2-cocycle conjugation of
   `T3 a1 a2 b1 b2 = f1ZProd 0 0 (k2 (mid b1) (p3 b1) (T1 (p1 a1) (p1 a2) (mid b1) (mid b2))) (T2 (mid b1) (mid b2) (p3 b1) (p3 b2))`
   on `opCompDov O1' O3' g a1 a2 b1 b2` (using only `IsOpFiniteRefinementV2`, no literal equality of `phiOp`/`cY`).
3. Triple-overlap 3-cocycle (associator) descent on `opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H2a): composed operator sheaf-locality, normalized unitary
2-cocycle conjugation, and triple-overlap 3-cocycle descent on arbitrary finite refinements
`(O1', O3', g)` across all `Lam : ℂ` and arbitrary moving basepoints / full spins. -/
def T_h_4c2c_moving_comp_op_helper_v1 : Prop :=
  ∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 rho3 : ℝ}
    {E1 E2 E3 : Point → Matrix Index Index ℂ}
    {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {k1 : ι₁ → ι₂ → F1ZSym → F1ZSym} {T1 : ι₁ → ι₁ → ι₂ → ι₂ → F1ZSym}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {k2 : ι₂ → ι₃ → F1ZSym → F1ZSym} {T2 : ι₂ → ι₂ → ι₃ → ι₃ → F1ZSym}
    {g : CalibratedAffineHom (Fin m) (Fin n)} {s3 : FullSpinGroup.Spin},
    IsIndependentOperatorObjectV2 Lam O1 →
    IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O3 →
    IsIndependentOperatorObjectV2 Lam O1' →
    IsIndependentOperatorObjectV2 Lam O3' →
    IsOpFiniteRefinementV2 O1 O1' p1 →
    IsOpFiniteRefinementV2 O3 O3' p3 →
    IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho1 E1 phi1 psi1 h1 s1 →
    IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O2) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 h2 s2 →
    IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s3 →
    (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h1 i j)
      (k1 i j) (opCompPhaseMap O1 h1 i j)) →
    (∀ i1 i2 j1 j2,
      let Dov := opCompDov O1 O2 h1 i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (T1 i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (T1 i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T1 i1 i2 j1 j2)) (T1 i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T1 i1 i2 j1 j2) (f1ZAdjoint 0 (T1 i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h1 i2 j2
          (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k1 i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (T1 i1 i2 j1 j2) (O2.phiOp j1 j2 (k1 i2 j2 P)))
              (f1ZAdjoint 0 (T1 i1 i2 j1 j2)))) →
    (∀ i1 i2 i3 j1 j2 j3,
      f1ZEqOn (opCompD3 O1 O2 h1 i1 i2 i3 j1 j2 j3)
        (f1ZProd 0 0
          (f1ZProd 0 0 (T1 i1 i2 j1 j2) (O2.phiOp j1 j2 (T1 i2 i3 j2 j3)))
          (O2.COp j1 j2 j3))
        (f1ZProd 0 0 (k1 i1 j1 (O1.COp i1 i2 i3)) (T1 i1 i3 j1 j3))) →
    (∀ j k, f1IsSheafLocalOpMap (O2.UOp j) (opCompDtgt O2 O3 h2 j k)
      (k2 j k) (opCompPhaseMap O2 h2 j k)) →
    (∀ j1 j2 k1 k2',
      let Dov := opCompDov O2 O3 h2 j1 j2 k1 k2'
      f1ZIsAnalytic 0 Dov (T2 j1 j2 k1 k2') ∧
      f1FirstUnitClass Dov (T2 j1 j2 k1 k2') ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T2 j1 j2 k1 k2')) (T2 j1 j2 k1 k2')) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T2 j1 j2 k1 k2') (f1ZAdjoint 0 (T2 j1 j2 k1 k2'))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O2.UOp j2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O2 h2 j2 k2'
          (f1ContactSymplect (O3.phiY k1 k2') (O3.cY k1 k2') q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k2 j1 k1 (O2.phiOp j1 j2 P))
            (f1ZProd m 0 (f1ZProd 0 m (T2 j1 j2 k1 k2') (O3.phiOp k1 k2' (k2 j2 k2' P)))
              (f1ZAdjoint 0 (T2 j1 j2 k1 k2')))) →
    (∀ j1 j2 j3 k1 k2' k3'',
      f1ZEqOn (opCompD3 O2 O3 h2 j1 j2 j3 k1 k2' k3'')
        (f1ZProd 0 0
          (f1ZProd 0 0 (T2 j1 j2 k1 k2') (O3.phiOp k1 k2' (T2 j2 j3 k2' k3'')))
          (O3.COp k1 k2' k3''))
        (f1ZProd 0 0 (k2 j1 k1 (O2.COp j1 j2 j3)) (T2 j1 j3 k1 k3''))) →
    (∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a →
      atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a) →
    (∀ a b,
      opCompDtgt O1' O3' g a b ⊆ opCompDtgt O2 O3 h2 (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap O2 h2 (mid b) (p3 b))
        (opCompDtgt O1' O3' g a b) (opCompDtgt O1 O2 h1 (p1 a) (mid b)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        opCompPhaseMap O1' g a b q =
          opCompPhaseMap O1 h1 (p1 a) (mid b) (opCompPhaseMap O2 h2 (mid b) (p3 b) q)) ∧
      (∀ q ∈ opCompDtgt O1' O3' g a b,
        atlasCoord O1.phiY
          (h1.fInv (mid b, f1PhaseToContact (opCompPhaseMap O2 h2 (mid b) (p3 b) q)))
          (p1 a) ∈ h1.Vsrc (p1 a))) →
    (∀ a1 a2 b1 b2,
      opCompDov O1' O3' g a1 a2 b1 b2 ⊆
        opCompDov O2 O3 h2 (mid b1) (mid b2) (p3 b1) (p3 b2) ∧
      Set.MapsTo (opCompPhaseMap O2 h2 (mid b1) (p3 b1))
        (opCompDov O1' O3' g a1 a2 b1 b2)
        (opCompDov O1 O2 h1 (p1 a1) (p1 a2) (mid b1) (mid b2)) ∧
      (∀ q ∈ opCompDov O1' O3' g a1 a2 b1 b2,
        atlasCoord O2.phiY (h2.fInv (p3 b1, f1PhaseToContact q)) (mid b1) ∈ h2.Vsrc (mid b1) ∧
        atlasCoord O2.phiY
          (h2.fInv (p3 b2, O3.phiY (p3 b1) (p3 b2) (f1PhaseToContact q))) (mid b2) ∈
          h2.Vsrc (mid b2))) →
    (∀ a1 a2 a3 b1 b2 b3,
      opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3 ⊆
        opCompD3 O2 O3 h2 (mid b1) (mid b2) (mid b3) (p3 b1) (p3 b2) (p3 b3) ∧
      Set.MapsTo (opCompPhaseMap O2 h2 (mid b1) (p3 b1))
        (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3)
        (opCompD3 O1 O2 h1 (p1 a1) (p1 a2) (p1 a3) (mid b1) (mid b2) (mid b3))) →
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => k2 (mid b) (p3 b) ∘ k1 (p1 a) (mid b)
    let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
      f1ZProd 0 0
        (k2 (mid b1) (p3 b1) (T1 (p1 a1) (p1 a2) (mid b1) (mid b2)))
        (T2 (mid b1) (mid b2) (p3 b1) (p3 b2))
    (∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O3' g a b)
      (k3 a b) (opCompPhaseMap O1' g a b)) ∧
    (∀ a1 a2 b1 b2,
      let Dov := opCompDov O1' O3' g a1 a2 b1 b2
      f1ZIsAnalytic 0 Dov (T3 a1 a2 b1 b2) ∧
      f1FirstUnitClass Dov (T3 a1 a2 b1 b2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T3 a1 a2 b1 b2)) (T3 a1 a2 b1 b2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T3 a1 a2 b1 b2) (f1ZAdjoint 0 (T3 a1 a2 b1 b2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1'.UOp a2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1' g a2 b2
          (f1ContactSymplect (O3'.phiY b1 b2) (O3'.cY b1 b2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k3 a1 b1 (O1'.phiOp a1 a2 P))
            (f1ZProd m 0 (f1ZProd 0 m (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (k3 a2 b2 P)))
              (f1ZAdjoint 0 (T3 a1 a2 b1 b2)))) ∧
    (∀ a1 a2 a3 b1 b2 b3,
      f1ZEqOn (opCompD3 O1' O3' g a1 a2 a3 b1 b2 b3)
        (f1ZProd 0 0
          (f1ZProd 0 0 (T3 a1 a2 b1 b2) (O3'.phiOp b1 b2 (T3 a2 a3 b2 b3)))
          (O3'.COp b1 b2 b3))
        (f1ZProd 0 0 (k3 a1 b1 (O1'.COp a1 a2 a3)) (T3 a1 a3 b1 b3)))

end ProjectiveTwistorEinsteinGerms.Cards

end
