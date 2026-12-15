module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Jointly holomorphic Darboux sky-graph straightening with the original
physical point varying as part of the parameter, extending S3.3b1a. The maps
`(phi_st, phiInv_st, straight, straightInv)` are defined on a fixed open ball `V_mod = Metric.ball q₀ rV`
and fixed tube `h3Tube V_mod rZ rTh` around any root-atlas sky point `(p₀, q₀)`, landing inside
a supplied fixed open conic parent `U_parent ⊆ (O p.1.1 p.1.2).UOp i`, with two-sided sheaf-local operator
inverses, exact `h3Lambda0Set` sky readout, and two-sided `f4FamilyIsAnalytic` preservation. -/
def T_9_12_moving_sky_straightening_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (c : α) (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ)
    (Ω_in : Set (H1PassivePointV1 k)) (U_parent : Set F1PhasePt),
    let i := F.base.rootAtlas.index c
    let σ₀ := (O p₀.1.1 p₀.1.2).modPatch i
    p₀ ∈ F.base.pointCore →
    ∀ W : Set MPt, Thm912OperatorParentV1 (O p₀.1.1 p₀.1.2) W → p₀.2 ∈ W →
    ∀ _M : Thm912OriginalMarkV1 (L p₀.1.1 p₀.1.2) (O p₀.1.1 p₀.1.2) p₀.2,
    p₀ ∈ F.base.rootAtlas.X c →
    q₀ ∈ F.base.rootAtlas.V c →
    IsOpen Ω_in → p₀ ∈ Ω_in → Ω_in ⊆ F.skyParent →
    IsOpen U_parent → f1IsConic U_parent →
    (∀ p ∈ Ω_in, U_parent ⊆ (O p.1.1 p.1.2).UOp i) →
    f1ContactToPhase
      (atlasCoord (O p₀.1.1 p₀.1.2).phiY ((O p₀.1.1 p₀.1.2).Q p₀.2 σ₀.1 σ₀.2 (q₀ 0, q₀ 1)) i) 1 ∈ U_parent →
    ∃ (Ω' : Set (H1PassivePointV1 k)) (rV rZ rTh : ℝ) (U_src U_rev : Set F1PhasePt)
      (phi_st phiInv_st : H1PassivePointV1 k → F1PhasePt → F1PhasePt)
      (straight straightInv : H1PassivePointV1 k → F1ZSym → F1ZSym),
      let V_mod := Metric.ball q₀ rV
      let T_mod := h3Tube V_mod rZ rTh
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧
      (∀ p ∈ Ω', p ∈ F.base.rootAtlas.X c) ∧
      0 < rV ∧ V_mod ⊆ F.base.rootAtlas.V c ∧ 0 < rZ ∧ 0 < rTh ∧
      IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ U_parent ∧
      IsOpen U_rev ∧ f1IsConic U_rev ∧ U_rev ⊆ U_src ∧
      AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phi_st x.1 x.2) (Ω' ×ˢ T_mod) ∧
      AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × F1PhasePt => phiInv_st x.1 x.2) (Ω' ×ˢ U_rev) ∧
      (∀ p ∈ Ω',
        let U_st_p := U_rev ∩ phiInv_st p ⁻¹' T_mod
        Set.MapsTo (phi_st p) T_mod U_rev ∧
        (∀ pt ∈ T_mod, phiInv_st p (phi_st p pt) = pt) ∧
        (∀ z ∈ U_rev, phi_st p (phiInv_st p z) = z) ∧
        (∀ pt ∈ T_mod, ∀ c' : ℂ, c' ≠ 0 →
          phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2)) ∧
        (∀ z ∈ U_rev, ∀ c' : ℂ, c' ≠ 0 →
          phiInv_st p (z.1, c' • z.2) = ((phiInv_st p z).1, c' • (phiInv_st p z).2)) ∧
        (∀ pt ∈ T_mod, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a =
            ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ pt ∈ T_mod ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1)
          ∃ t' : ℂ, t' ≠ 0 ∧
            phi_st p pt = f1ContactToPhase
              (atlasCoord (O p.1.1 p.1.2).phiY
                ((O p.1.1 p.1.2).Q p.2 ((O p.1.1 p.1.2).modPatch i).1 ((O p.1.1 p.1.2).modPatch i).2 q2) i) t') ∧
        f1IsSheafLocalOpMap ((O p.1.1 p.1.2).UOp i) T_mod (straight p) (phi_st p) ∧
        f1IsSheafLocalOpMap T_mod U_st_p (straightInv p) (phiInv_st p) ∧
        (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p →
          ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T_mod →
          ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) ∧
      (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassivePointV1 k → F1ZSym),
        IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω', V_src ⊆ (O p.1.1 p.1.2).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
        (∀ p ∈ Ω', Set.MapsTo (phi_st p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω' V_src P →
        f4FamilyIsAnalytic m Ω' V_tgt (fun p => straight p (P p))) ∧
      (∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (Q : H1PassivePointV1 k → F1ZSym),
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ p ∈ Ω', Set.MapsTo (phiInv_st p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω' V_tgt Q →
        f4FamilyIsAnalytic m Ω' V_rev (fun p => straightInv p (Q p)))

end ProjectiveTwistorEinsteinGerms.Cards

end
