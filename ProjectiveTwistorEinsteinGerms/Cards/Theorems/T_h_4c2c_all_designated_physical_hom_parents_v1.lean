module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_finite_physical_hom_cover_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix BigOperators

/-- Each designated chart pair at its actual module comparison point has
a local physical parent built from the prescribed quantizer. A finite subset
covers the marked sky. Common four windows exist for any two such physical
parents over the same sky point, with the given pair unit and actual reverse
module map. -/
def T_h_4c2c_all_designated_physical_hom_parents_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A →
    (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j)
      (k i j) (opCompPhaseMap O1 h i j)) →
    ContinuousAt h.base 0 →
    (∀ᶠ x in 𝓝 0,
      h4c2c_affineSkyMapAt (opToCalibratedAffine O1) (opToCalibratedAffine O2) h x) →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    h4c2c_chartsCoverSky O1 0 id h.Vsrc →
    h4c2c_chartsCoverSky O2 (h.base 0) id h.Vtgt →
    ∀ (TOp : ι → ι → κ → κ → F1ZSym),
    (∀ i1 i2 j1 j2,
      let Dov := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))
          V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (k i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (k i2 j2 P)))
              (f1ZAdjoint 0 (TOp i1 i2 j1 j2)))) →
    (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j →
      ∃ P : H4FinitePhysicalParentV1 O1 O2 h k, P.i = i ∧ P.j = j ∧ P.center = q) ∧
    ∃ parents : Finset (H4FinitePhysicalParentV1 O1 O2 h k),
      (∀ a b (z : ℂ × ℂ), ∃ P ∈ parents, ∃ w,
        P1P1Same a b z (O2.modPatch P.j).1 (O2.modPatch P.j).2 w ∧
        (![w.1,w.2] : H3ModQ) ∈ P.target) ∧
      ∀ (P Q : H4FinitePhysicalParentV1 O1 O2 h k), ∀ u0' ∈ P.target, ∀ u0'' ∈ Q.target,
        P1P1Same (O2.modPatch P.j).1 (O2.modPatch P.j).2 (u0' 0,u0' 1)
          (O2.modPatch Q.j).1 (O2.modPatch Q.j).2 (u0'' 0,u0'' 1) →
        ∀ (N_s N_t : Set H3ModQ), IsOpen N_s → IsOpen N_t →
          Q.angle u0'' ∈ N_s → u0' ∈ N_t →
          let x2 : MPt := h.base 0
          let τ1 := O2.modPatch P.j
          let τ2 := O2.modPatch Q.j
          let q1' := (u0' 0, u0' 1)
          let q2' := p1p1Coord τ1 τ2 q1'
          let q1 := (P.angle u0' 0, P.angle u0' 1)
          let q2 := (Q.angle u0'' 0, Q.angle u0'' 1)
          ∃ (B_s1 B_s2 B_t B_t2 : Set H3ModQ) (U_s1 U_s2 U_t U_t2 : Set F1PhasePt),
            let W_s1 := h1SymbolCone B_s1
            let W_s2 := h1SymbolCone B_s2
            let W_t := h1SymbolCone B_t
            let W_t2 := h1SymbolCone B_t2
            let L := fun v => P.forward (O1.tauMod 0 P.i Q.i v)
            let R := fun v => O2.modAct x2 P.j (TOp P.i Q.i P.j Q.j) (O2.tauMod x2 P.j Q.j (Q.forward v))
            IsOpen B_s1 ∧ IsOpen B_s2 ∧ IsOpen B_t ∧ IsOpen B_t2 ∧
            OpModDomLiftsInto O1 0 P.i U_s1 W_s1 ∧ OpModDomLiftsInto O1 0 Q.i U_s2 W_s2 ∧
            OpModDomLiftsInto O2 x2 P.j U_t W_t ∧ OpModDomLiftsInto O2 x2 Q.j U_t2 W_t2 ∧
            (q1, (1 : ℂ)) ∈ W_s1 ∧ (q2, (1 : ℂ)) ∈ W_s2 ∧
            (q1', (1 : ℂ)) ∈ W_t ∧ (q2', (1 : ℂ)) ∈ W_t2 ∧
            B_s1 ⊆ P.source ∧ B_s2 ⊆ Q.source ∩ N_s ∧ B_t ⊆ P.target ∩ N_t ∧ B_t2 ⊆ Q.target ∧
            OpModOvPair O1 0 P.i Q.i W_s2 W_s1 ∧ OpModOvPair O2 x2 P.j Q.j W_t2 W_t ∧
            Set.MapsTo P.angle B_t B_s1 ∧ Set.MapsTo P.angleInv B_s1 B_t ∧
            Set.MapsTo Q.angle B_t2 B_s2 ∧ Set.MapsTo Q.angleInv B_s2 B_t2 ∧
            f1ZIsAnalytic 0 U_t (TOp P.i Q.i P.j Q.j) ∧ f1FirstUnitClass U_t (TOp P.i Q.i P.j Q.j) ∧
            ∃ c : ℂ, c ≠ 0 ∧
              (∀ d v, opModIsAnalytic d W_s2 v → opModEqOn W_t (L v) (opModSmul c (R v))) ∧
              (∀ (B_s' : Set H3ModQ) (W_t' : Set ((ℂ × ℂ) × ℂ)),
                IsOpen B_s' → B_s' ⊆ B_s2 → W_t' ⊆ W_t → W_t'.Nonempty →
                ∀ c' : ℂ,
                (∀ d v, opModIsAnalytic d (h1SymbolCone B_s') v →
                  opModEqOn W_t' (L v) (opModSmul c' (R v))) → c' = c)

end ProjectiveTwistorEinsteinGerms.Cards

end
