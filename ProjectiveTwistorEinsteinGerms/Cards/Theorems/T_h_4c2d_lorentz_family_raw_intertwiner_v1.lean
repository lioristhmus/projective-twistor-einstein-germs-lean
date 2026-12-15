module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2a1b: Raw Paired Standard-Coordinate Intertwiner
(`T_h_4c2d_lorentz_family_raw_intertwiner_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Given a paired sky point `(p₀, q₀_tgt, q₀_src_raw)` with:
- target straightening `(phi_st, phiInv_st, straight, straightInv)` on `Ω_in × h3Tube V_tgt rZ_t rTh_t ↔ Ω_in × U_t`,
- barred source straightening `(phi_st_bar, phiInv_st_bar, straight_bar, straightInv_bar)` on
  `Ω_in_bar × h3Tube V_src_raw rZ_s rTh_s ↔ Ω_in_bar × U_s`,
- paired conic operator quantization `(Φ_J, Φ_JInv, JOp_i, JOpInv_i)` on `Ω_in × U_J_tgt ↔ Ω_in × U_J_src`
  sending the target sky to the conjugated source sky,

constructs via ruling-swapping Schwarz reflection (`swapM` / `swapConjPhase` / `swapConjZSym`),
universal subchart quantization (`s3-3b2a1a`), and `T_h_4b2b_universal_intertwiner_uniform_v1`:
- shrunk open neighborhoods `Ω' ∋ p₀` (`Ω' ⊆ Ω_in`), open preconnected `V_t' ∋ q₀_tgt` (`V_t' ⊆ V_tgt`),
  open preconnected `V_s' ∋ ![star (q₀_src_raw 1), star (q₀_src_raw 0)]` (`V_s' ⊆ conjAng ⁻¹' V_src_raw`),
  radii `0 < rZ' ≤ rZ_t`, `0 < rTh' ≤ rTh_t`, `0 < rZ_s' ≤ rZ_s`, `0 < rTh_s' ≤ rTh_s`;
- jointly holomorphic `(Φ_std, Φ_stdInv, χ, χInv, lam, J)` and standard-coordinate intertwiner `(A, AInv)`
  for `ψ_std p S := straight p (JOp_i p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))`
  and `ψ_stdInv p T := h4LinearBaseOp swapM (f1ZConj (straight_bar (h4ConjParamV1 p) (f1ZConj (JOpInv_i p (straightInv p T)))))`;
- universal `f4FamilyIsAnalytic` preservation of `ψ_std` and `ψ_stdInv` on EVERY open subchart `Ω'' ⊆ Ω'`;
- full `T_h_4b2b` semilinearity, mutual inverse, principal symbol `opModPrincipal 0 (A p opModGen0) (q 0, q 1) 1 = J p q`,
  and joint Gevrey module regularity `h4JointModuleFamilyV1` for `A p opModGen0` on `V_t'` and `AInv p opModGen0` on `V_s'`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2a1b: raw paired standard-coordinate intertwiner `(A, AInv)` and subchart-universal
`f4FamilyIsAnalytic` preservation for `ψ_std` / `ψ_stdInv` at a paired sky point. -/
def T_h_4c2d_lorentz_family_raw_intertwiner_v1 : Prop :=
  let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  ∀ {k : ℕ} (p₀ : H1PassiveParameterV1 k) (Ω_in : Set (H1PassiveParameterV1 k))
    (V_tgt : Set H3ModQ) (q₀_tgt : H3ModQ) (rZ_t rTh_t : ℝ) (U_t : Set F1PhasePt)
    (phi_st phiInv_st : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (straight straightInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (V_src_raw : Set H3ModQ) (q₀_src_raw : H3ModQ) (rZ_s rTh_s : ℝ) (U_s : Set F1PhasePt)
    (phi_st_bar phiInv_st_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (straight_bar straightInv_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (U_J_src U_J_tgt : Set F1PhasePt)
    (Φ_J Φ_JInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (JOp_i JOpInv_i : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    let Ω_in_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_in
    let V_src : Set H3ModQ := conjAng ⁻¹' V_src_raw
    let q₀_src : H3ModQ := conjAng q₀_src_raw
    let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p pt => swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_J p (phi_st p pt))))
    let Φ_stdInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p z => phiInv_st p (Φ_JInv p (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (swapConjPhase z))))
    let ψ_std : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
      fun p S => straight p (JOp_i p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))
    let ψ_stdInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
      fun p T => h4LinearBaseOp swapM (f1ZConj (straight_bar (h4ConjParamV1 p) (f1ZConj (JOpInv_i p (straightInv p T)))))
    IsOpen Ω_in → p₀ ∈ Ω_in →
    -- Target straightening on `Ω_in × h3Tube V_tgt rZ_t rTh_t ↔ Ω_in × U_t`.
    IsOpen V_tgt → q₀_tgt ∈ V_tgt → 0 < rZ_t → 0 < rTh_t →
    IsOpen U_t → f1IsConic U_t → U_t ⊆ f1ConicSector →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
      (Ω_in ×ˢ h3Tube V_tgt rZ_t rTh_t) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st x.1 x.2)
      (Ω_in ×ˢ U_t) →
    (∀ p ∈ Ω_in,
      Set.MapsTo (phi_st p) (h3Tube V_tgt rZ_t rTh_t) U_t ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, phiInv_st p (phi_st p pt) = pt) ∧
      (∀ z ∈ U_t, phi_st p (phiInv_st p z) = z) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
        phi_st p (pt.1, c • pt.2) = ((phi_st p pt).1, c • (phi_st p pt).2)) ∧
      (∀ z ∈ U_t, ∀ c : ℂ, c ≠ 0 →
        phiInv_st p (z.1, c • z.2) = ((phiInv_st p z).1, c • (phiInv_st p z).2)) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      f1IsSheafLocalOpMap U_t (h3Tube V_tgt rZ_t rTh_t) (straight p) (phi_st p) ∧
      f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (U_t ∩ phiInv_st p ⁻¹' h3Tube V_tgt rZ_t rTh_t)
        (straightInv p) (phiInv_st p) ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 →
        V1 ⊆ U_t ∩ phiInv_st p ⁻¹' h3Tube V_tgt rZ_t rTh_t →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) →
    (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_in (h3Tube V_tgt rZ_t rTh_t)
      (fun p => straight p (f1ZCoordY c))) →
    -- Barred source straightening on `Ω_in_bar × h3Tube V_src_raw rZ_s rTh_s ↔ Ω_in_bar × U_s`.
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
          ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      f1IsSheafLocalOpMap U_s (h3Tube V_src_raw rZ_s rTh_s) (straight_bar pbar) (phi_st_bar pbar) ∧
      f1IsSheafLocalOpMap (h3Tube V_src_raw rZ_s rTh_s) (U_s ∩ phiInv_st_bar pbar ⁻¹' h3Tube V_src_raw rZ_s rTh_s)
        (straightInv_bar pbar) (phiInv_st_bar pbar) ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 →
        V1 ⊆ U_s ∩ phiInv_st_bar pbar ⁻¹' h3Tube V_src_raw rZ_s rTh_s →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv_bar pbar (straight_bar pbar P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_src_raw rZ_s rTh_s →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight_bar pbar (straightInv_bar pbar Q)) Q)) →
    (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_in_bar (h3Tube V_src_raw rZ_s rTh_s)
      (fun pbar => straight_bar pbar (f1ZCoordY c))) →
    -- Paired operator quantization `(Φ_J, Φ_JInv, JOp_i, JOpInv_i)` on `Ω_in × U_J_tgt ↔ Ω_in × U_J_src`.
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
        ∑ a : Fin 3, (Φ_J p q).2 a * (fderiv ℂ (Φ_J p) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
      f1IsSheafLocalOpMap U_J_src U_J_tgt (JOp_i p) (Φ_J p) ∧
      f1IsSheafLocalOpMap U_J_tgt (U_J_src ∩ Φ_JInv p ⁻¹' U_J_tgt) (JOpInv_i p) (Φ_JInv p) ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_J_src ∩ Φ_JInv p ⁻¹' U_J_tgt →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (JOpInv_i p (JOp_i p P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ U_J_tgt →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (JOp_i p (JOpInv_i p Q)) Q)) →
    (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_in U_J_tgt (fun p => JOp_i p (f1ZCoordY c))) →
    -- Sky incidence at `(p₀, q₀_tgt) ↔ (p₀, q₀_src)` and `Λ₀`-preservation near `(p₀, q₀_tgt)`.
    phi_st p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0]) ∈ U_J_tgt →
    Φ_J p₀ (phi_st p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])) ∈ f1ConjPhaseSet U_s →
    (Φ_std p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])).2 0 ≠ 0 →
    h3BaseQ (Φ_std p₀ (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])) = q₀_src →
    (∀ p ∈ Ω_in, ∀ q ∈ V_tgt,
      phi_st p (![0, q 0, q 1], ![1, 0, 0]) ∈ U_J_tgt →
      Φ_J p (phi_st p (![0, q 0, q 1], ![1, 0, 0])) ∈ f1ConjPhaseSet U_s →
      (Φ_std p (![0, q 0, q 1], ![1, 0, 0])).1 0 = 0 ∧
      (Φ_std p (![0, q 0, q 1], ![1, 0, 0])).2 1 = 0 ∧
      (Φ_std p (![0, q 0, q 1], ![1, 0, 0])).2 2 = 0) →
    ∃ (Ω' : Set (H1PassiveParameterV1 k)) (V_t' V_s' : Set H3ModQ)
      (rZ_t' rTh_t' rZ_s' rTh_s' : ℝ)
      (χ χInv : H1PassiveParameterV1 k → H3ModQ → H3ModQ)
      (lam J : H1PassiveParameterV1 k → H3ModQ → ℂ)
      (A AInv : H1PassiveParameterV1 k → OpModSec → OpModSec),
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧
      IsOpen V_t' ∧ IsPreconnected V_t' ∧ q₀_tgt ∈ V_t' ∧ V_t' ⊆ V_tgt ∧
      IsOpen V_s' ∧ IsPreconnected V_s' ∧ q₀_src ∈ V_s' ∧ V_s' ⊆ V_src ∧
      0 < rZ_t' ∧ rZ_t' ≤ rZ_t ∧ 0 < rTh_t' ∧ rTh_t' ≤ rTh_t ∧
      0 < rZ_s' ∧ rZ_s' ≤ rZ_s ∧ 0 < rTh_s' ∧ rTh_s' ≤ rTh_s ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2)
        (Ω' ×ˢ h3Tube V_t' rZ_t' rTh_t') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2)
        (Ω' ×ˢ h3Tube V_s' rZ_s' rTh_s') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ x.1 x.2) (Ω' ×ˢ V_t') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv x.1 x.2) (Ω' ×ˢ V_s') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => lam x.1 x.2) (Ω' ×ˢ V_t') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J x.1 x.2) (Ω' ×ˢ V_t') ∧
      (∀ p ∈ Ω', ∀ q ∈ V_t',
        χ p q ∈ V_s' ∧ χInv p (χ p q) = q ∧ lam p q ≠ 0 ∧ J p q ≠ 0 ∧
        (J p q) ^ 2 =
          (fderiv ℂ (fun w => χ p w 0) q ![1, 0] * fderiv ℂ (fun w => χ p w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ p w 0) q ![0, 1] * fderiv ℂ (fun w => χ p w 1) q ![1, 0]) ∧
        ∀ t : ℂ, t ≠ 0 →
          Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ p q 0, χ p q 1], ![lam p q * t, 0, 0])) ∧
      (∀ p ∈ Ω',
        Set.MapsTo (phi_st p) (h3Tube V_t' rZ_t' rTh_t') (U_t ∩ U_J_tgt) ∧
        Set.MapsTo (fun pt => Φ_J p (phi_st p pt)) (h3Tube V_t' rZ_t' rTh_t') (U_J_src ∩ f1ConjPhaseSet U_s) ∧
        Set.MapsTo (Φ_std p) (h3Tube V_t' rZ_t' rTh_t') (h3Tube V_s' rZ_s' rTh_s') ∧
        (∀ pt ∈ h3Tube V_t' rZ_t' rTh_t', Φ_stdInv p (Φ_std p pt) = pt) ∧
        (∀ pt ∈ h3Tube V_t' rZ_t' rTh_t', ∀ c : ℂ, c ≠ 0 →
          Φ_std p (pt.1, c • pt.2) = ((Φ_std p pt).1, c • (Φ_std p pt).2)) ∧
        (∀ z ∈ h3Tube V_s' rZ_s' rTh_s',
          g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (swapConjPhase z)) ∈ U_J_src ∧
          Φ_JInv p (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (swapConjPhase z))) ∈ U_t ∧
          Φ_stdInv p z ∈ h3Tube V_tgt rZ_t rTh_t ∧
          Φ_std p (Φ_stdInv p z) = z)) ∧
      -- Universal subchart `f4FamilyIsAnalytic` preservation for `ψ_std` and `ψ_stdInv`.
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω' →
        IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s' rZ_s' rTh_s' →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t' rZ_t' rTh_t' →
        (∀ p ∈ Ω'', Set.MapsTo (Φ_std p) V2 V1) →
        f4FamilyIsAnalytic m Ω'' V1 P →
        f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_std p (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
          (Q : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω' →
        IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s' rZ_s' rTh_s' →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t' rZ_t' rTh_t' →
        (∀ p ∈ Ω'', Set.MapsTo (Φ_stdInv p) V1 V2) →
        f4FamilyIsAnalytic m Ω'' V2 Q →
        f4FamilyIsAnalytic m Ω'' V1 (fun p => ψ_stdInv p (Q p))) ∧
      -- Full `T_h_4b2b` intertwiner properties & joint Gevrey module regularity of generators.
      (∀ p ∈ Ω',
        (∀ pt ∈ h1SymbolCone V_t', opModPrincipal 0 (A p opModGen0) pt.1 pt.2 = J p ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s' → 0 < rTh1 → rTh1 ≤ rTh_s' →
          0 < rZ2 → rZ2 ≤ rZ_t' → 0 < rTh2 → rTh2 ≤ rTh_t' →
          Set.MapsTo (χ p) V2 V1 →
          Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
            h4GermStdModAct h4GermStdModAct (ψ_std p) (A p)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s' → 0 < rTh1 → rTh1 ≤ rTh_s' →
          0 < rZ2 → rZ2 ≤ rZ_t' → 0 < rTh2 → rTh2 ≤ rTh_t' →
          Set.MapsTo (χInv p) V1 V2 →
          Set.MapsTo (Φ_stdInv p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
            h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (AInv p)) ∧
        (∀ (V1 V2 : Set H3ModQ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          Set.MapsTo (χ p) V2 V1 → Set.MapsTo (χInv p) V1 V2 →
          (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv p (A p v)) v) ∧
          (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A p (AInv p w)) w))) ∧
      h4JointModuleFamilyV1 Ω' V_t' 0 (fun p => A p opModGen0)

end ProjectiveTwistorEinsteinGerms.Cards

end
