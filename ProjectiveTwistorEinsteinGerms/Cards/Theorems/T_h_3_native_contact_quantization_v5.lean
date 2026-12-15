module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- H.3, lines 4681–4690. The same passive and point variables enter
the contact straightening and its two operator lifts. The input consists
of the classified incidence and fixed algebroids, with geometric roots.
There is no module action or transition hypothesis on a moving sky.
Both inverse identities hold on every smaller conic open. The contact
representatives are given in the original Darboux coordinates and
the two operator maps preserve families on every smaller open base. -/
def T_h_3_native_contact_quantization_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι)
    (Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt)
    (L : D → ℂ) (O : D → IndependentOperatorTuple ι),
    HasH3RelativeGeometryV4 s Q →
    (∀ᶠ b in 𝓝 (0 : D), IsH3PointAlgebroidV4 (L b) (O b) ∧
      (O b).OY = s.O b ∧ (O b).phiY = s.phi b ∧ (O b).alphaY = s.alpha b ∧
      (O b).cY = s.c b ∧ (O b).Q = (fun x => Q (b,x)) ∧
      ∀ i, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
    ∀ᶠ b in 𝓝 (0 : D), ∀ (i : ι) (q₀ : H3ModQ)
      (Ω_in : Set (D × MPt)) (U_parent : Set F1PhasePt),
    let p₀ := (b,(0 : MPt))
    let σ₀ := (O b).modPatch i
    AtlasInChart (O b).OY ((O b).Q 0 σ₀.1 σ₀.2 (q₀ 0,q₀ 1)) i →
    IsOpen Ω_in → p₀ ∈ Ω_in →
    IsOpen U_parent → f1IsConic U_parent →
    (∀ p ∈ Ω_in, U_parent ⊆ (O p.1).UOp i) →
    f1ContactToPhase
      (atlasCoord (O b).phiY ((O b).Q 0 σ₀.1 σ₀.2 (q₀ 0, q₀ 1)) i) 1 ∈ U_parent →
    ∃ (Ω' : Set ((D × MPt))) (rV rZ rTh : ℝ) (U_src U_rev : Set F1PhasePt)
      (phi_st phiInv_st : (D × MPt) → F1PhasePt → F1PhasePt)
      (straight straightInv : (D × MPt) → F1ZSym → F1ZSym),
      let V_mod := Metric.ball q₀ rV
      let T_mod := h3Tube V_mod rZ rTh
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧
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
          (∀ z ∈ U_rev, contact G F d p (f1PhaseToContact z))

end ProjectiveTwistorEinsteinGerms.Cards

end
