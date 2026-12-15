module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2a1b1: Paired Standard-Coordinate Conic Tube & Symplectomorphism
(`T_h_4c2d_lorentz_family_std_phase_tube_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

1. General conic and `h3Tube` neighborhood-shrinking lemmas for jointly continuous conic-homogeneous
   phase-space families;
2. Given target straightening `(phi_st, phiInv_st)`, barred source straightening
   `(phi_st_bar, phiInv_st_bar)`, and paired operator symplectomorphism `(Φ_J, Φ_JInv)` matching
   the sky at `(p₀, q₀_tgt) ↔ (p₀, q₀_src)`, builds via ruling-swapping Schwarz reflection
   (`swapConjPhase`) shrunk open balls `(V_t2, V_s2)`, radii `(rZ_t2, rTh_t2, rZ_s2, rTh_s2)`, and
   open `Ω_B ∋ p₀` on which `(Φ_std, Φ_stdInv)` are jointly analytic, mutually inverse, conic
   homogeneous, symplectic, and map cleanly through all intermediate domains.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2a1b1: general conic/tube neighborhood shrinking and paired standard-coordinate
conic symplectomorphism `(Φ_std, Φ_stdInv)` on shrunk balls `(V_t2, V_s2)`. -/
def T_h_4c2d_lorentz_family_std_phase_tube_v1 : Prop :=
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  -- (1) General conic & `h3Tube` neighborhood shrinking.
  ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {Ω : Set E} {U V : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
      {μ₀ : E} {q₀ : F1PhasePt},
      IsOpen Ω → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      IsOpen V → f1IsConic V →
      ContinuousOn (fun x : E × F1PhasePt => f x.1 x.2) (Ω ×ˢ U) →
      (∀ μ ∈ Ω, ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 → f μ (q.1, c • q.2) = ((f μ q).1, c • (f μ q).2)) →
      μ₀ ∈ Ω → q₀ ∈ U → f μ₀ q₀ ∈ V →
      ∃ (Ω' : Set E) (W : Set F1PhasePt),
        IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
        IsOpen W ∧ f1IsConic W ∧ q₀ ∈ W ∧ W ⊆ U ∧
        ∀ μ ∈ Ω', Set.MapsTo (f μ) W V) ∧
   (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set F1PhasePt}
      {f : E → F1PhasePt → F1PhasePt} {μ₀ : E} {q₀ : H3ModQ},
      IsOpen Ω → IsOpen V → 0 < rZ → 0 < rTh →
      IsOpen W → f1IsConic W →
      ContinuousOn (fun x : E × F1PhasePt => f x.1 x.2) (Ω ×ˢ h3Tube V rZ rTh) →
      (∀ μ ∈ Ω, ∀ pt ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 →
        f μ (pt.1, c • pt.2) = ((f μ pt).1, c • (f μ pt).2)) →
      μ₀ ∈ Ω → q₀ ∈ V → f μ₀ (![0, q₀ 0, q₀ 1], ![1, 0, 0]) ∈ W →
      ∃ (Ω' : Set E) (ρ rZ' rTh' : ℝ),
        IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
        0 < ρ ∧ Metric.ball q₀ ρ ⊆ V ∧
        0 < rZ' ∧ rZ' ≤ rZ ∧ 0 < rTh' ∧ rTh' ≤ rTh ∧
        ∀ μ ∈ Ω', Set.MapsTo (f μ) (h3Tube (Metric.ball q₀ ρ) rZ' rTh') W)) ∧
  -- (2) Paired standard-coordinate conic symplectomorphism `(Φ_std, Φ_stdInv)` on shrunk balls.
  (∀ {k : ℕ} (p₀ : H1PassiveParameterV1 k) (Ω_in : Set (H1PassiveParameterV1 k))
      (V_tgt : Set H3ModQ) (q₀_tgt : H3ModQ) (rZ_t rTh_t : ℝ) (U_t : Set F1PhasePt)
      (phi_st phiInv_st : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
      (V_src_raw : Set H3ModQ) (q₀_src_raw : H3ModQ) (rZ_s rTh_s : ℝ) (U_s : Set F1PhasePt)
      (phi_st_bar phiInv_st_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
      (U_J_src U_J_tgt : Set F1PhasePt)
      (Φ_J Φ_JInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt),
      let Ω_in_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_in
      let V_src : Set H3ModQ := conjAng ⁻¹' V_src_raw
      let q₀_src : H3ModQ := conjAng q₀_src_raw
      let H_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p w => swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))
      let H_barInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p z => g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (swapConjPhase z))
      let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p pt => H_bar p (Φ_J p (phi_st p pt))
      let Φ_stdInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p z => phiInv_st p (Φ_JInv p (H_barInv p z))
      IsOpen Ω_in → p₀ ∈ Ω_in →
      IsOpen V_tgt → q₀_tgt ∈ V_tgt → 0 < rZ_t → 0 < rTh_t →
      IsOpen U_t → f1IsConic U_t → U_t ⊆ f1ConicSector →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
        (Ω_in ×ˢ h3Tube V_tgt rZ_t rTh_t) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st x.1 x.2) (Ω_in ×ˢ U_t) →
      (∀ p ∈ Ω_in,
        Set.MapsTo (phi_st p) (h3Tube V_tgt rZ_t rTh_t) U_t ∧
        (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, phiInv_st p (phi_st p pt) = pt) ∧
        (∀ z ∈ U_t, phi_st p (phiInv_st p z) = z) ∧
        (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
          phi_st p (pt.1, c • pt.2) = ((phi_st p pt).1, c • (phi_st p pt).2)) ∧
        (∀ z ∈ U_t, ∀ c : ℂ, c ≠ 0 →
          phiInv_st p (z.1, c • z.2) = ((phiInv_st p z).1, c • (phiInv_st p z).2)) ∧
        (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a)) →
      IsOpen V_src_raw → q₀_src_raw ∈ V_src_raw → 0 < rZ_s → 0 < rTh_s →
      IsOpen U_s → f1IsConic U_s → U_s ⊆ f1ConicSector →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st_bar x.1 x.2)
        (Ω_in_bar ×ˢ h3Tube V_src_raw rZ_s rTh_s) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st_bar x.1 x.2)
        (Ω_in_bar ×ˢ U_s) →
      (∀ pbar ∈ Ω_in_bar,
        Set.MapsTo (phi_st_bar pbar) (h3Tube V_src_raw rZ_s rTh_s) U_s ∧
        (∀ pt ∈ h3Tube V_src_raw rZ_s rTh_s, phiInv_st_bar pbar (phi_st_bar pbar pt) = pt) ∧
        (∀ z ∈ U_s, phi_st_bar pbar (phiInv_st_bar pbar z) = z) ∧
        (∀ pt ∈ h3Tube V_src_raw rZ_s rTh_s, ∀ c : ℂ, c ≠ 0 →
          phi_st_bar pbar (pt.1, c • pt.2) = ((phi_st_bar pbar pt).1, c • (phi_st_bar pbar pt).2)) ∧
        (∀ z ∈ U_s, ∀ c : ℂ, c ≠ 0 →
          phiInv_st_bar pbar (z.1, c • z.2) = ((phiInv_st_bar pbar z).1, c • (phiInv_st_bar pbar z).2)) ∧
        (∀ pt ∈ h3Tube V_src_raw rZ_s rTh_s, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (phi_st_bar pbar pt).2 a * (fderiv ℂ (phi_st_bar pbar) pt v).1 a =
            ∑ a : Fin 3, pt.2 a * v.1 a)) →
      IsOpen U_J_src → f1IsConic U_J_src → U_J_src ⊆ f1ConicSector →
      IsOpen U_J_tgt → f1IsConic U_J_tgt → U_J_tgt ⊆ f1ConicSector →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J x.1 x.2) (Ω_in ×ˢ U_J_tgt) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_JInv x.1 x.2) (Ω_in ×ˢ U_J_src) →
      (∀ p ∈ Ω_in,
        Set.MapsTo (Φ_J p) U_J_tgt U_J_src ∧
        (∀ q ∈ U_J_tgt, Φ_JInv p (Φ_J p q) = q) ∧
        (∀ z ∈ U_J_src, Φ_J p (Φ_JInv p z) = z) ∧
        (∀ q ∈ U_J_tgt, ∀ c : ℂ, c ≠ 0 → Φ_J p (q.1, c • q.2) = ((Φ_J p q).1, c • (Φ_J p q).2)) ∧
        (∀ z ∈ U_J_src, ∀ c : ℂ, c ≠ 0 → Φ_JInv p (z.1, c • z.2) = ((Φ_JInv p z).1, c • (Φ_JInv p z).2)) ∧
        (∀ q ∈ U_J_tgt, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (Φ_J p q).2 a * (fderiv ℂ (Φ_J p) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)) →
      phi_st p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0]) ∈ U_J_tgt →
      Φ_J p₀ (phi_st p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])) ∈ f1ConjPhaseSet U_s →
      (Φ_std p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])).2 0 ≠ 0 →
      h3BaseQ (Φ_std p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])) = q₀_src →
      ((Φ_std p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])).1 0 = 0 ∧
       (Φ_std p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])).2 1 = 0 ∧
       (Φ_std p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])).2 2 = 0) →
      ∃ (Ω_B : Set (H1PassiveParameterV1 k)) (ρ_t ρ_s rZ_t2 rTh_t2 rZ_s2 rTh_s2 : ℝ),
        let V_t2 : Set H3ModQ := Metric.ball q₀_tgt ρ_t
        let V_s2 : Set H3ModQ := Metric.ball q₀_src ρ_s
        IsOpen Ω_B ∧ p₀ ∈ Ω_B ∧ Ω_B ⊆ Ω_in ∧
        0 < ρ_t ∧ V_t2 ⊆ V_tgt ∧ 0 < ρ_s ∧ V_s2 ⊆ V_src ∧
        0 < rZ_t2 ∧ rZ_t2 ≤ rZ_t ∧ 0 < rTh_t2 ∧ rTh_t2 ≤ rTh_t ∧
        0 < rZ_s2 ∧ rZ_s2 ≤ rZ_s ∧ 0 < rTh_s2 ∧ rTh_s2 ≤ rTh_s ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => H_bar x.1 x.2)
          (Ω_in ×ˢ f1ConjPhaseSet U_s) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => H_barInv x.1 x.2)
          (Ω_in ×ˢ h3Tube V_src rZ_s rTh_s) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2)
          (Ω_B ×ˢ h3Tube V_t2 rZ_t2 rTh_t2) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2)
          (Ω_B ×ˢ h3Tube V_s2 rZ_s2 rTh_s2) ∧
        (∀ p ∈ Ω_in,
          Set.MapsTo (H_barInv p) (h3Tube V_src rZ_s rTh_s) (f1ConjPhaseSet U_s) ∧
          (∀ z ∈ h3Tube V_src rZ_s rTh_s, H_bar p (H_barInv p z) = z) ∧
          (∀ w ∈ f1ConjPhaseSet U_s, H_barInv p (H_bar p w) = w) ∧
          (∀ w ∈ f1ConjPhaseSet U_s, ∀ c : ℂ, c ≠ 0 →
            H_bar p (w.1, c • w.2) = ((H_bar p w).1, c • (H_bar p w).2)) ∧
          (∀ z ∈ h3Tube V_src rZ_s rTh_s, ∀ c : ℂ, c ≠ 0 →
            H_barInv p (z.1, c • z.2) = ((H_barInv p z).1, c • (H_barInv p z).2))) ∧
        (∀ p ∈ Ω_B,
          (∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2,
            phi_st p pt ∈ U_t ∩ U_J_tgt ∧
            Φ_J p (phi_st p pt) ∈ U_J_src ∩ f1ConjPhaseSet U_s ∧
            Φ_std p pt ∈ h3Tube V_s2 rZ_s2 rTh_s2 ∧
            Φ_stdInv p (Φ_std p pt) = pt ∧
            (∀ c : ℂ, c ≠ 0 → Φ_std p (pt.1, c • pt.2) = ((Φ_std p pt).1, c • (Φ_std p pt).2)) ∧
            (∀ v : F1PhasePt,
              ∑ a : Fin 3, (Φ_std p pt).2 a * (fderiv ℂ (Φ_std p) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a)) ∧
          (∀ z ∈ h3Tube V_s2 rZ_s2 rTh_s2,
            H_barInv p z ∈ U_J_src ∧
            Φ_JInv p (H_barInv p z) ∈ U_t ∩ U_J_tgt ∧
            Φ_stdInv p z ∈ h3Tube V_tgt rZ_t rTh_t ∧
            Φ_std p (Φ_stdInv p z) = z)))

end ProjectiveTwistorEinsteinGerms.Cards

end
