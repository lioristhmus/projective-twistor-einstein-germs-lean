module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Straighten an analytic Legendrian sky through its marked planar member.
All background parameters, including displacement of the point, are passive.
The same quantizations preserve analytic symbols on relatively open subpairs. -/
def T_h_1_joint_planar_sky_straightening_v1 : Prop :=
  ∀ (A₁ : Type) [NormedAddCommGroup A₁] [NormedSpace ℂ A₁] [FiniteDimensional ℂ A₁] [CompleteSpace A₁]
    (p₀ : A₁) (q₀ : H3ModQ) (Ω1 : Set A₁) (V₀ : Set H3ModQ)
    (Y : A₁ × H3ModQ → P9Pt) (U_parent : Set F1PhasePt),
    IsOpen Ω1 → p₀ ∈ Ω1 → IsOpen V₀ → q₀ ∈ V₀ →
    AnalyticOnNhd ℂ Y (Ω1 ×ˢ V₀) →
    (∀ᶠ u in 𝓝 q₀, Y (p₀,u) = ![0,0,u 0,0,u 1]) →
    (∀ p ∈ Ω1, ∀ u ∈ V₀, ∀ w : H3ModQ,
      h2Alpha (p9ToH2Pt (Y (p,u))) (fderiv ℂ (fun u' => p9ToH2Pt (Y (p,u'))) u w) = 0) →
    IsOpen U_parent → f1IsConic U_parent →
    f1ContactToPhase (Y (p₀,q₀)) 1 ∈ U_parent →
    ∃ (Ω' : Set (A₁)) (rV rZ rTh : ℝ) (U_src U_rev : Set F1PhasePt)
      (phi_st phiInv_st : A₁ → F1PhasePt → F1PhasePt)
      (straight straightInv : A₁ → F1ZSym → F1ZSym),
      let V_mod := Metric.ball q₀ rV
      let T_mod := h3Tube V_mod rZ rTh
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω1 ∧
      0 < rV ∧ V_mod ⊆ V₀ ∧ 0 < rZ ∧ 0 < rTh ∧
      IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ U_parent ∧
      IsOpen U_rev ∧ f1IsConic U_rev ∧ U_rev ⊆ U_src ∧ U_rev ⊆ f1ConicSector ∧
      f1ContactToPhase (Y (p₀,q₀)) 1 ∈ U_rev ∧
      AnalyticOnNhd ℂ (fun x : A₁ × F1PhasePt => phi_st x.1 x.2) (Ω' ×ˢ T_mod) ∧
      AnalyticOnNhd ℂ (fun x : A₁ × F1PhasePt => phiInv_st x.1 x.2) (Ω' ×ˢ U_rev) ∧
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
          ∃ t' : ℂ, t' ≠ 0 ∧ phi_st p pt = f1ContactToPhase (Y (p,h3BaseQ pt)) t') ∧
        f1IsSheafLocalOpMap U_parent T_mod (straight p) (phi_st p) ∧
        f1IsSheafLocalOpMap T_mod U_st_p (straightInv p) (phiInv_st p) ∧
        (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p →
          ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T_mod →
          ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) ∧
      (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : A₁ → F1ZSym),
        IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω', V_src ⊆ U_parent) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
        (∀ p ∈ Ω', Set.MapsTo (phi_st p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω' V_src P →
        f4FamilyIsAnalytic m Ω' V_tgt (fun p => straight p (P p))) ∧
      (∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (Q : A₁ → F1ZSym),
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ p ∈ Ω', Set.MapsTo (phiInv_st p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω' V_tgt Q →
        f4FamilyIsAnalytic m Ω' V_rev (fun p => straightInv p (Q p)))

end ProjectiveTwistorEinsteinGerms.Cards

end
