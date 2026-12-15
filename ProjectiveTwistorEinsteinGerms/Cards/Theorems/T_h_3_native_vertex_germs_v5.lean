module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- H.3. On the same chart of the relative support, both fixed
quantizations give the position-image germs needed for the overlap
calculation. The reverse statement is made where the reverse phase
actually lands in the standard tube. -/
def T_h_3_native_vertex_germs_v5 : Prop :=
  let Germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
      (p : F) (q q' : F1PhasePt) (K : F → F1ZSym → F1ZSym) :=
    ∃ (Ω : Set F) (S U : Set F1PhasePt)
      (Φ Ψ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ),
      let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
      IsOpen Ω ∧ p ∈ Ω ∧ IsOpen S ∧ f1IsConic S ∧ S ⊆ f1ConicSector ∧
      IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧ q ∈ U ∧ f p q = q' ∧
      (∀ μ ∈ Ω, MapsTo (f μ) U S) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (K μ) (f μ)) ∧
      (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun μ => K μ (f1ZCoordY l))) ∧
      ∀ μ ∈ Ω, ∀ z ∈ U,
        let y := f1PhaseToContact z
        ∃ (B : Set F) (r : ℝ),
          IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          c μ y ≠ 0 ∧
          (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
            p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2)
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (b : D) (i : ι) (q₀ : H3ModQ)
    (Ω_in : Set (D × MPt)) (U_parent : Set F1PhasePt)
    (Ω' : Set ((D × MPt))) (rV rZ rTh : ℝ) (U_src U_rev : Set F1PhasePt)
      (phi_st phiInv_st : (D × MPt) → F1PhasePt → F1PhasePt)
      (straight straightInv : (D × MPt) → F1ZSym → F1ZSym),
    let p₀ := (b,(0 : MPt))
    let σ₀ := (O b).modPatch i
      let V_mod := Metric.ball q₀ rV
      let T_mod := h3Tube V_mod rZ rTh
      (IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧
      (∀ p ∈ Ω', (O p.1).modPatch i = σ₀) ∧
      0 < rV ∧ (∀ p ∈ Ω', ∀ q ∈ V_mod,
        AtlasInChart (O p.1).OY ((O p.1).Q p.2 σ₀.1 σ₀.2 (q 0,q 1)) i) ∧
      0 < rZ ∧ 0 < rTh ∧
      (∀ p ∈ Ω', U_src ⊆ (O p.1).UOp i) ∧
      IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ U_parent ∧
      IsOpen U_rev ∧ f1IsConic U_rev ∧ U_rev ⊆ U_src ∧
      AnalyticOnNhd ℂ (fun x : (D × MPt) × F1PhasePt => phi_st x.1 x.2) (Ω' ×ˢ T_mod) ∧
      AnalyticOnNhd ℂ (fun x : (D × MPt) × F1PhasePt => phiInv_st x.1 x.2) (Ω' ×ˢ U_rev) ∧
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
              (atlasCoord (O p.1).phiY
                ((O p.1).Q p.2 ((O p.1).modPatch i).1 ((O p.1).modPatch i).2 q2) i) t') ∧
        f1IsSheafLocalOpMap ((O p.1).UOp i) T_mod (straight p) (phi_st p) ∧
        f1IsSheafLocalOpMap T_mod U_st_p (straightInv p) (phiInv_st p) ∧
        (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p →
          ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T_mod →
          ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) ∧
      (∀ B : Set (D × MPt), IsOpen B → B ⊆ Ω' → ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : (D × MPt) → F1ZSym),
        IsOpen V_src → f1IsConic V_src → (∀ p ∈ B, V_src ⊆ (O p.1).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
        (∀ p ∈ B, Set.MapsTo (phi_st p) V_tgt V_src) →
        f4FamilyIsAnalytic m B V_src P →
        f4FamilyIsAnalytic m B V_tgt (fun p => straight p (P p))) ∧
      (∀ B : Set (D × MPt), IsOpen B → B ⊆ Ω' → ∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (Q : (D × MPt) → F1ZSym),
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ p ∈ B, Set.MapsTo (phiInv_st p) V_rev V_tgt) →
        f4FamilyIsAnalytic m B V_tgt Q →
        f4FamilyIsAnalytic m B V_rev (fun p => straightInv p (Q p)))
      ∧ ∃ (F G : (D × MPt) → P9Pt → P9Pt) (c d : (D × MPt) → P9Pt → ℂ),
        let contact := fun (A H : (D × MPt) → P9Pt → P9Pt) (m : (D × MPt) → P9Pt → ℂ)
            (p : D × MPt) (y : P9Pt) =>
          (∀ᶠ t : (D × MPt) × P9Pt in 𝓝 (p,y),
            AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => A z.1 z.2) t ∧
            AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => m z.1 z.2) t ∧
            m t.1 t.2 ≠ 0 ∧ H t.1 (A t.1 t.2) = t.2 ∧
            ∀ v, p81ContactForm (A t.1 t.2) (fderiv ℂ (A t.1) t.2 v) =
              m t.1 t.2 * p81ContactForm t.2 v) ∧
          (∀ᶠ t : (D × MPt) × P9Pt in 𝓝 (p,A p y),
            AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => H z.1 z.2) t ∧ A t.1 (H t.1 t.2) = t.2)
        (∀ p, phi_st p = f1ContactSymplect (F p) (c p) ∧
          phiInv_st p = f1ContactSymplect (G p) (d p) ∧ ∀ y, d p y = (c p (G p y))⁻¹) ∧
        ∀ p ∈ Ω',
          (∀ z ∈ T_mod, contact F G c p (f1PhaseToContact z)) ∧
          (∀ z ∈ U_rev, contact G F d p (f1PhaseToContact z))) →
      (∀ p ∈ Ω', ∀ q ∈ T_mod, Germ p q (phi_st p q) straight) ∧
      (∀ p ∈ Ω', ∀ q ∈ U_rev, phiInv_st p q ∈ T_mod →
        Germ p q (phiInv_st p q) straightInv)

end ProjectiveTwistorEinsteinGerms.Cards
end
