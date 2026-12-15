module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Part 1: Ruling-Swap Conjugation, Schwarz Reflection, and Symplectic Helpers -/

private def s33b2a1b_swapConjPhase (q : F1PhasePt) : F1PhasePt :=
  (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])

private def s33b2a1b_conjAng (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]

private abbrev s33b2a1b_p2 (j : Fin 2) : H3ModQ →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) j

private abbrev s33b2a1b_p3 (j : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) j

private lemma s33b2a1b_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p := by
  ext i
  · simp [h4ConjParamV1, conjVec]
  · simp [h4ConjParamV1]

private lemma s33b2a1b_conjPhase_invol (q : F1PhasePt) :
    g5ConjPhasePt (g5ConjPhasePt q) = q :=
  Prod.ext (funext fun j => by simp [g5ConjPhasePt, conjVec])
    (funext fun j => by simp [g5ConjPhasePt, conjVec])

private lemma s33b2a1b_swapConjPhase_invol (q : F1PhasePt) :
    s33b2a1b_swapConjPhase (s33b2a1b_swapConjPhase q) = q :=
  Prod.ext (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase])
    (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase])

private lemma s33b2a1b_conjAng_invol (q : H3ModQ) :
    s33b2a1b_conjAng (s33b2a1b_conjAng q) = q :=
  funext fun j => by fin_cases j <;> simp [s33b2a1b_conjAng]


private lemma s33b2a1b_conjParam_lin {k : ℕ} :
    (∀ x y : H1PassiveParameterV1 k, h4ConjParamV1 (x + y) = h4ConjParamV1 x + h4ConjParamV1 y) ∧
    (∀ (c : ℂ) (x : H1PassiveParameterV1 k), h4ConjParamV1 (c • x) = star c • h4ConjParamV1 x) ∧
    (∀ x : H1PassiveParameterV1 k, ‖h4ConjParamV1 x‖ = ‖x‖) ∧
    Continuous (h4ConjParamV1 (k := k)) := by
  refine ⟨fun x y => Prod.ext (funext fun i => by simp [h4ConjParamV1, conjVec]) (by simp [h4ConjParamV1]),
    fun c x => Prod.ext (funext fun i => by simp [h4ConjParamV1, conjVec, Pi.smul_apply, smul_eq_mul])
      (by simp [h4ConjParamV1, smul_eq_mul]),
    fun x => ?_, ?_⟩
  · have h1 : ‖(h4ConjParamV1 x).1‖ = ‖x.1‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        simpa [h4ConjParamV1, conjVec] using norm_le_pi_norm x.1 i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        simpa [h4ConjParamV1, conjVec] using norm_le_pi_norm (h4ConjParamV1 x).1 i)
    simp only [Prod.norm_def, h1]
    simp [h4ConjParamV1]
  · exact (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (Complex.continuous_conj.comp continuous_snd)

private lemma s33b2a1b_conjPhase_lin :
    (∀ x y : F1PhasePt, g5ConjPhasePt (x + y) = g5ConjPhasePt x + g5ConjPhasePt y) ∧
    (∀ (c : ℂ) (x : F1PhasePt), g5ConjPhasePt (c • x) = star c • g5ConjPhasePt x) ∧
    (∀ x : F1PhasePt, ‖g5ConjPhasePt x‖ = ‖x‖) ∧
    Continuous g5ConjPhasePt := by
  refine ⟨fun x y => Prod.ext (funext fun j => by simp [g5ConjPhasePt, conjVec])
      (funext fun j => by simp [g5ConjPhasePt, conjVec]),
    fun c x => Prod.ext (funext fun j => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
      (funext fun j => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul]),
    fun x => ?_, ?_⟩
  · have h1 : ‖(g5ConjPhasePt x).1‖ = ‖x.1‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        simpa [g5ConjPhasePt, conjVec] using norm_le_pi_norm x.1 i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        simpa [g5ConjPhasePt, conjVec] using norm_le_pi_norm (g5ConjPhasePt x).1 i)
    have h2 : ‖(g5ConjPhasePt x).2‖ = ‖x.2‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        simpa [g5ConjPhasePt, conjVec] using norm_le_pi_norm x.2 i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        simpa [g5ConjPhasePt, conjVec] using norm_le_pi_norm (g5ConjPhasePt x).2 i)
    simp [Prod.norm_def, h1, h2]
  · exact (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
      (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_snd))

private lemma s33b2a1b_swapConjPhase_lin :
    (∀ x y : F1PhasePt, s33b2a1b_swapConjPhase (x + y) = s33b2a1b_swapConjPhase x + s33b2a1b_swapConjPhase y) ∧
    (∀ (c : ℂ) (x : F1PhasePt), s33b2a1b_swapConjPhase (c • x) = star c • s33b2a1b_swapConjPhase x) ∧
    (∀ x : F1PhasePt, ‖s33b2a1b_swapConjPhase x‖ = ‖x‖) ∧
    Continuous s33b2a1b_swapConjPhase := by
  refine ⟨fun x y => Prod.ext (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase])
      (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase]),
    fun c x => Prod.ext (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase, Pi.smul_apply, smul_eq_mul])
      (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase, Pi.smul_apply, smul_eq_mul]),
    fun x => ?_, ?_⟩
  · have h1 : ‖(s33b2a1b_swapConjPhase x).1‖ = ‖x.1‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        fin_cases i
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm x.1 0
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm x.1 2
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm x.1 1)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        fin_cases i
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm (s33b2a1b_swapConjPhase x).1 0
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm (s33b2a1b_swapConjPhase x).1 2
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm (s33b2a1b_swapConjPhase x).1 1)
    have h2 : ‖(s33b2a1b_swapConjPhase x).2‖ = ‖x.2‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        fin_cases i
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm x.2 0
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm x.2 2
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm x.2 1)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        fin_cases i
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm (s33b2a1b_swapConjPhase x).2 0
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm (s33b2a1b_swapConjPhase x).2 2
        · simpa [s33b2a1b_swapConjPhase] using norm_le_pi_norm (s33b2a1b_swapConjPhase x).2 1)
    simp [Prod.norm_def, h1, h2]
  · refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
    · fin_cases j <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_fst)
    · fin_cases j <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd)

private lemma s33b2a1b_schwarz_an_C (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → E) (hAdd : ∀ x y, Φ (x + y) = Φ x + Φ y)
    (hSmul : ∀ (c : ℂ) (x : E), Φ (c • x) = star c • Φ x)
    (hNorm : ∀ x, ‖Φ x‖ = ‖x‖) (hCont : Continuous Φ)
    {U : Set E} {f : E → ℂ} (hUo : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x => star (f (Φ x))) (Φ ⁻¹' U) := by
  refine hC2a.1.1 E (Φ ⁻¹' U) (fun x => star (f (Φ x))) (hUo.preimage hCont) (fun x hx => ?_)
  have hDiff : HasFDerivAt f (fderiv ℂ f (Φ x)) (Φ x) := (hf (Φ x) hx).differentiableAt.hasFDerivAt
  let L : E →L[ℂ] ℂ :=
    { toFun := fun v => star (fderiv ℂ f (Φ x) (Φ v))
      map_add' := fun v w => by rw [hAdd, map_add, star_add]
      map_smul' := fun c v => by simp [hSmul, map_smul, smul_eq_mul, star_mul']
      cont := Complex.continuous_conj.comp ((fderiv ℂ f (Φ x)).continuous.comp hCont) }
  have hHas : HasFDerivAt (fun y => star (f (Φ y))) L x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hDiff)
    rw [Asymptotics.isLittleO_iff] at h0 ⊢
    intro c hc
    have hEv : ∀ᶠ h in 𝓝 (0 : E), ‖f (Φ x + Φ h) - f (Φ x) - fderiv ℂ f (Φ x) (Φ h)‖ ≤ c * ‖Φ h‖ := by
      have hΦ0 : Φ 0 = 0 := by simpa using hSmul 0 0
      exact (hCont.continuousAt.tendsto.mono_right (by rw [hΦ0])).eventually (h0 hc)
    filter_upwards [hEv] with h hh
    have hEq : star (f (Φ (x + h))) - star (f (Φ x)) - L h =
        star (f (Φ x + Φ h) - f (Φ x) - fderiv ℂ f (Φ x) (Φ h)) := by
      change star (f (Φ (x + h))) - star (f (Φ x)) - star (fderiv ℂ f (Φ x) (Φ h)) = _
      rw [hAdd, star_sub, star_sub]
    rw [hEq, norm_star, ← hNorm h]; exact hh
  exact hHas.differentiableAt.differentiableWithinAt

private lemma s33b2a1b_schwarz_phase_inv (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {U : Set F1PhasePt}
    {F : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt}
    (hΩo : IsOpen Ω) (hUo : IsOpen U)
    (hF : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => F x.1 x.2)
      ((h4ConjParamV1 ⁻¹' Ω) ×ˢ U)) :
    AnalyticOnNhd ℂ
      (fun x : H1PassiveParameterV1 k × F1PhasePt =>
        s33b2a1b_swapConjPhase (F (h4ConjParamV1 x.1) (g5ConjPhasePt x.2)))
      (Ω ×ˢ f1ConjPhaseSet U) := by
  have hP := s33b2a1b_conjParam_lin (k := k)
  have hQ := s33b2a1b_conjPhase_lin
  let Φ : H1PassiveParameterV1 k × F1PhasePt → H1PassiveParameterV1 k × F1PhasePt :=
    fun x => (h4ConjParamV1 x.1, g5ConjPhasePt x.2)
  have hPre : Φ ⁻¹' ((h4ConjParamV1 ⁻¹' Ω) ×ˢ U) = Ω ×ˢ f1ConjPhaseSet U := by
    ext ⟨p, q⟩; simp [Φ, f1ConjPhaseSet, g5ConjPhasePt, s33b2a1b_conjParam_invol]
  have hComp : ∀ (g : F1PhasePt → ℂ), (∀ y, AnalyticAt ℂ g y) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
        star (g (F (h4ConjParamV1 x.1) (g5ConjPhasePt x.2)))) (Ω ×ˢ f1ConjPhaseSet U) := by
    intro g hg
    have hAn := s33b2a1b_schwarz_an_C hC2a Φ
      (fun x y => Prod.ext (hP.1 x.1 y.1) (hQ.1 x.2 y.2))
      (fun c x => Prod.ext (hP.2.1 c x.1) (hQ.2.1 c x.2))
      (fun x => by simp [Φ, Prod.norm_def, hP.2.2.1, hQ.2.2.1])
      ((hP.2.2.2.comp continuous_fst).prodMk (hQ.2.2.2.comp continuous_snd))
      ((hΩo.preimage hP.2.2.2).prod hUo)
      (fun x hx => (hg (F x.1 x.2)).comp (f := fun z : H1PassiveParameterV1 k × F1PhasePt => F z.1 z.2) (hF x hx))
    rwa [hPre] at hAn
  intro x hx
  have hy (j : Fin 3) := hComp (fun y => y.1 j)
    (fun y => ((s33b2a1b_p3 j).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt y) x hx
  have hp (j : Fin 3) := hComp (fun y => y.2 j)
    (fun y => ((s33b2a1b_p3 j).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt y) x hx
  refine (AnalyticAt.pi fun j => ?_).prod (AnalyticAt.pi fun j => ?_)
  · fin_cases j
    · exact hy 0
    · exact hy 2
    · exact hy 1
  · fin_cases j
    · exact hp 0
    · exact hp 2
    · exact hp 1

private lemma s33b2a1b_schwarz_phase_fwd (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {U : Set F1PhasePt}
    {F : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt}
    (hΩo : IsOpen Ω) (hUo : IsOpen U)
    (hF : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => F x.1 x.2)
      ((h4ConjParamV1 ⁻¹' Ω) ×ˢ U)) :
    AnalyticOnNhd ℂ
      (fun x : H1PassiveParameterV1 k × F1PhasePt =>
        g5ConjPhasePt (F (h4ConjParamV1 x.1) (s33b2a1b_swapConjPhase x.2)))
      (Ω ×ˢ (s33b2a1b_swapConjPhase ⁻¹' U)) := by
  have hP := s33b2a1b_conjParam_lin (k := k)
  have hQ := s33b2a1b_swapConjPhase_lin
  let Φ : H1PassiveParameterV1 k × F1PhasePt → H1PassiveParameterV1 k × F1PhasePt :=
    fun x => (h4ConjParamV1 x.1, s33b2a1b_swapConjPhase x.2)
  have hPre : Φ ⁻¹' ((h4ConjParamV1 ⁻¹' Ω) ×ˢ U) = Ω ×ˢ (s33b2a1b_swapConjPhase ⁻¹' U) := by
    ext ⟨p, q⟩; simp [Φ, s33b2a1b_conjParam_invol]
  have hComp : ∀ (g : F1PhasePt → ℂ), (∀ y, AnalyticAt ℂ g y) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
        star (g (F (h4ConjParamV1 x.1) (s33b2a1b_swapConjPhase x.2))))
        (Ω ×ˢ (s33b2a1b_swapConjPhase ⁻¹' U)) := by
    intro g hg
    have hAn := s33b2a1b_schwarz_an_C hC2a Φ
      (fun x y => Prod.ext (hP.1 x.1 y.1) (hQ.1 x.2 y.2))
      (fun c x => Prod.ext (hP.2.1 c x.1) (hQ.2.1 c x.2))
      (fun x => by simp [Φ, Prod.norm_def, hP.2.2.1, hQ.2.2.1])
      ((hP.2.2.2.comp continuous_fst).prodMk (hQ.2.2.2.comp continuous_snd))
      ((hΩo.preimage hP.2.2.2).prod hUo)
      (fun x hx => (hg (F x.1 x.2)).comp (f := fun z : H1PassiveParameterV1 k × F1PhasePt => F z.1 z.2) (hF x hx))
    rwa [hPre] at hAn
  intro x hx
  refine (AnalyticAt.pi fun j => hComp (fun y => y.1 j)
    (fun y => ((s33b2a1b_p3 j).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt y) x hx).prod
    (AnalyticAt.pi fun j => hComp (fun y => y.2 j)
    (fun y => ((s33b2a1b_p3 j).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt y) x hx)

private lemma s33b2a1b_schwarz_phase_fderiv {g : F1PhasePt → F1PhasePt} {w : F1PhasePt}
    (hg : DifferentiableAt ℂ g (g5ConjPhasePt w)) (v : F1PhasePt) :
    fderiv ℂ (fun z => s33b2a1b_swapConjPhase (g (g5ConjPhasePt z))) w v =
      s33b2a1b_swapConjPhase (fderiv ℂ g (g5ConjPhasePt w) (g5ConjPhasePt v)) := by
  have hQ := s33b2a1b_conjPhase_lin
  have hS := s33b2a1b_swapConjPhase_lin
  let L : F1PhasePt →L[ℂ] F1PhasePt :=
    { toFun := fun u => s33b2a1b_swapConjPhase (fderiv ℂ g (g5ConjPhasePt w) (g5ConjPhasePt u))
      map_add' := fun u1 u2 => by rw [hQ.1, map_add, hS.1]
      map_smul' := fun c u => by rw [hQ.2.1, map_smul, hS.2.1, star_star]; rfl
      cont := hS.2.2.2.comp ((fderiv ℂ g (g5ConjPhasePt w)).continuous.comp hQ.2.2.2) }
  have hHas : HasFDerivAt (fun z => s33b2a1b_swapConjPhase (g (g5ConjPhasePt z))) L w := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt
    rw [Asymptotics.isLittleO_iff] at h0 ⊢
    intro c hc
    have hQ0 : g5ConjPhasePt 0 = 0 := by simpa using hQ.2.1 0 0
    have hEv : ∀ᶠ h in 𝓝 (0 : F1PhasePt),
        ‖g (g5ConjPhasePt w + g5ConjPhasePt h) - g (g5ConjPhasePt w) -
          fderiv ℂ g (g5ConjPhasePt w) (g5ConjPhasePt h)‖ ≤ c * ‖g5ConjPhasePt h‖ :=
      (hQ.2.2.2.continuousAt.tendsto.mono_right (by rw [hQ0])).eventually (h0 hc)
    filter_upwards [hEv] with h hh
    have hSub : ∀ a b : F1PhasePt, s33b2a1b_swapConjPhase (a - b) =
        s33b2a1b_swapConjPhase a - s33b2a1b_swapConjPhase b := fun a b => by
      have hneg : ∀ u : F1PhasePt, s33b2a1b_swapConjPhase (-u) = -s33b2a1b_swapConjPhase u := fun u => by
        simpa using hS.2.1 (-1) u
      rw [sub_eq_add_neg, hS.1, hneg, ← sub_eq_add_neg]
    have hEq : s33b2a1b_swapConjPhase (g (g5ConjPhasePt (w + h))) -
        s33b2a1b_swapConjPhase (g (g5ConjPhasePt w)) - L h =
        s33b2a1b_swapConjPhase (g (g5ConjPhasePt w + g5ConjPhasePt h) -
          g (g5ConjPhasePt w) - fderiv ℂ g (g5ConjPhasePt w) (g5ConjPhasePt h)) := by
      change s33b2a1b_swapConjPhase (g (g5ConjPhasePt (w + h))) -
        s33b2a1b_swapConjPhase (g (g5ConjPhasePt w)) -
        s33b2a1b_swapConjPhase (fderiv ℂ g (g5ConjPhasePt w) (g5ConjPhasePt h)) = _
      rw [hQ.1, hSub, hSub]
    rw [hEq, hS.2.2.1, ← hQ.2.2.1 h]; exact hh
  exact congrArg (fun A : F1PhasePt →L[ℂ] F1PhasePt => A v) hHas.fderiv

private lemma s33b2a1b_symp_inv {U V : Set F1PhasePt} {f fInv : F1PhasePt → F1PhasePt}
    (hVo : IsOpen V) (hMapInv : Set.MapsTo fInv V U)
    (hRight : ∀ z ∈ V, f (fInv z) = z)
    (hfDiff : ∀ q ∈ U, DifferentiableAt ℂ f q)
    (hfInvDiff : ∀ z ∈ V, DifferentiableAt ℂ fInv z)
    (hSymp : ∀ q ∈ U, ∀ v : F1PhasePt, ∑ a : Fin 3, (f q).2 a * (fderiv ℂ f q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    {z : F1PhasePt} (hz : z ∈ V) (v : F1PhasePt) :
    ∑ a : Fin 3, (fInv z).2 a * (fderiv ℂ fInv z v).1 a = ∑ a : Fin 3, z.2 a * v.1 a := by
  have hComp : (f ∘ fInv) =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hVo.mem_nhds hz) hRight
  have hDer := ((hfDiff (fInv z) (hMapInv hz)).hasFDerivAt.comp z (hfInvDiff z hz).hasFDerivAt).fderiv
  have hId : fderiv ℂ (f ∘ fInv) z = ContinuousLinearMap.id ℂ F1PhasePt := hComp.fderiv_eq.trans (hasFDerivAt_id z).fderiv
  have hApply : fderiv ℂ f (fInv z) (fderiv ℂ fInv z v) = v := by
    have h1 := congrArg (fun A : F1PhasePt →L[ℂ] F1PhasePt => A v) (hDer.symm.trans hId)
    simpa using h1
  have hS := hSymp (fInv z) (hMapInv hz) (fderiv ℂ fInv z v)
  rw [hRight z hz, hApply] at hS
  exact hS.symm

private lemma s33b2a1b_symp_conj {g : F1PhasePt → F1PhasePt} {w : F1PhasePt}
    (hg : DifferentiableAt ℂ g (g5ConjPhasePt w))
    (hSymp : ∀ v : F1PhasePt,
      ∑ a : Fin 3, (g (g5ConjPhasePt w)).2 a * (fderiv ℂ g (g5ConjPhasePt w) v).1 a =
        ∑ a : Fin 3, (g5ConjPhasePt w).2 a * v.1 a)
    (v : F1PhasePt) :
    ∑ a : Fin 3, (s33b2a1b_swapConjPhase (g (g5ConjPhasePt w))).2 a *
        (fderiv ℂ (fun z => s33b2a1b_swapConjPhase (g (g5ConjPhasePt z))) w v).1 a =
      ∑ a : Fin 3, w.2 a * v.1 a := by
  rw [s33b2a1b_schwarz_phase_fderiv hg v, Fin.sum_univ_three, Fin.sum_univ_three]
  have hS := congrArg star (hSymp (g5ConjPhasePt v))
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hS
  simp only [s33b2a1b_swapConjPhase, g5ConjPhasePt, conjVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_add, star_mul', star_star] at hS ⊢
  linear_combination hS

private lemma s33b2a1b_symp_comp {f g : F1PhasePt → F1PhasePt} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f (g q)) (hg : DifferentiableAt ℂ g q)
    (hSf : ∀ u : F1PhasePt, ∑ a : Fin 3, (f (g q)).2 a * (fderiv ℂ f (g q) u).1 a = ∑ a : Fin 3, (g q).2 a * u.1 a)
    (hSg : ∀ v : F1PhasePt, ∑ a : Fin 3, (g q).2 a * (fderiv ℂ g q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (v : F1PhasePt) :
    ∑ a : Fin 3, (f (g q)).2 a * (fderiv ℂ (fun z => f (g z)) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a := by
  have hDer : fderiv ℂ (fun z => f (g z)) q v = fderiv ℂ f (g q) (fderiv ℂ g q v) := by
    have h1 := (hf.hasFDerivAt.comp q hg.hasFDerivAt).fderiv
    exact congrArg (fun A : F1PhasePt →L[ℂ] F1PhasePt => A v) h1
  rw [hDer, hSf, hSg]

/-! ### Part 2: `h3Tube`, Conic Neighborhoods, and Tube Shrinking -/

private lemma s33b2a1b_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply (0 : Fin 3)).comp continuous_snd
  have hq : Continuous (fun pt : F1PhasePt => h3BaseQ pt) := continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst
  have hy0 : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) :=
    continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp continuous_fst)
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hp0
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hVo.preimage hq
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage hy0
  have hr1 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div hp0.continuousOn fun _ h => h)
  have hr2 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div hp0.continuousOn fun _ h => h)
  have h4 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Iio rTh) :=
    hr1.isOpen_inter_preimage h1 isOpen_Iio
  have h5 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Iio rTh) :=
    hr2.isOpen_inter_preimage h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ((({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      {pt | ‖pt.1 0‖ < rZ}) ∩ ({pt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Iio rTh)) ∩
      ({pt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [hEq]; exact (((h1.inter h2).inter h3).inter h4).inter h5

private lemma s33b2a1b_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro pt hpt c hc
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma s33b2a1b_h3Tube_sub_sector (V : Set H3ModQ) (rZ rTh : ℝ) :
    h3Tube V rZ rTh ⊆ f1ConicSector := fun _ h => h.1

private lemma s33b2a1b_h3Tube_mono {V1 V2 : Set H3ModQ} {rZ1 rZ2 rTh1 rTh2 : ℝ}
    (hV : V1 ⊆ V2) (hZ : rZ1 ≤ rZ2) (hTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 :=
  fun _ h => ⟨h.1, hV h.2.1, h.2.2.1.trans_le hZ, h.2.2.2.1.trans_le hTh, h.2.2.2.2.trans_le hTh⟩

private lemma s33b2a1b_h3Tube_swapConj (V : Set H3ModQ) (rZ rTh : ℝ) :
    s33b2a1b_swapConjPhase ⁻¹' h3Tube V rZ rTh = h3Tube (s33b2a1b_conjAng ⁻¹' V) rZ rTh := by
  ext pt
  simp only [Set.mem_preimage, h3Tube, Set.mem_ofPred_eq, s33b2a1b_swapConjPhase, h3BaseQ, s33b2a1b_conjAng,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    star_ne_zero, norm_star, ← star_div₀]
  tauto

private lemma s33b2a1b_conic_nbhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U V : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {μ₀ : E} {q₀ : F1PhasePt}
    (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (hUSec : U ⊆ f1ConicSector)
    (hVo : IsOpen V) (hVc : f1IsConic V)
    (hCont : ContinuousOn (fun x : E × F1PhasePt => f x.1 x.2) (Ω ×ˢ U))
    (hHom : ∀ μ ∈ Ω, ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 → f μ (q.1, c • q.2) = ((f μ q).1, c • (f μ q).2))
    (hμ₀ : μ₀ ∈ Ω) (hq₀ : q₀ ∈ U) (hf₀ : f μ₀ q₀ ∈ V) :
    ∃ (Ω' : Set E) (W : Set F1PhasePt),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen W ∧ f1IsConic W ∧ q₀ ∈ W ∧ W ⊆ U ∧
      ∀ μ ∈ Ω', Set.MapsTo (f μ) W V := by
  have hq0ne : q₀.2 0 ≠ 0 := hUSec hq₀
  let q₁ : F1PhasePt := (q₀.1, (q₀.2 0)⁻¹ • q₀.2)
  have hq₁U : q₁ ∈ U := hUc q₀ hq₀ (q₀.2 0)⁻¹ (inv_ne_zero hq0ne)
  have hf₁V : f μ₀ q₁ ∈ V := by
    rw [hHom μ₀ hμ₀ q₀ hq₀ (q₀.2 0)⁻¹ (inv_ne_zero hq0ne)]
    exact hVc _ hf₀ (q₀.2 0)⁻¹ (inv_ne_zero hq0ne)
  have hPre : (Ω ×ˢ U) ∩ (fun x : E × F1PhasePt => f x.1 x.2) ⁻¹' V ∈ 𝓝 (μ₀, q₁) :=
    (hCont.isOpen_inter_preimage (hΩo.prod hUo) hVo).mem_nhds ⟨⟨hμ₀, hq₁U⟩, hf₁V⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hPre
  obtain ⟨S, hS, T, hT, hST⟩ := hPre
  obtain ⟨Ω', hΩ'S, hΩ'o, hμ₀'⟩ := _root_.mem_nhds_iff.mp hS
  obtain ⟨B, hBT, hBo, hq₁B⟩ := _root_.mem_nhds_iff.mp hT
  let W : Set F1PhasePt := {q : F1PhasePt | q.2 0 ≠ 0 ∧ (q.1, (q.2 0)⁻¹ • q.2) ∈ B}
  have hNormCont : ContinuousOn (fun q : F1PhasePt => (q.1, (q.2 0)⁻¹ • q.2)) {q : F1PhasePt | q.2 0 ≠ 0} := by
    refine continuousOn_fst.prodMk (continuousOn_pi.mpr fun j => ?_)
    have h0 : ContinuousOn (fun q : F1PhasePt => (q.2 0)⁻¹) {q : F1PhasePt | q.2 0 ≠ 0} :=
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn.inv₀ fun _ h => h
    exact h0.mul ((continuous_apply j).comp continuous_snd).continuousOn
  have hWo : IsOpen W := hNormCont.isOpen_inter_preimage
    (isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)) hBo
  have hWc : f1IsConic W := fun q ⟨hne, hB⟩ c hc => by
    have hEq : ((c • q.2) 0)⁻¹ • (c • q.2) = (q.2 0)⁻¹ • q.2 := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc, hne]
    exact ⟨mul_ne_zero hc hne, by simpa only [hEq] using hB⟩
  refine ⟨Ω', W, hΩ'o, hμ₀', fun μ hμ => (hST (Set.mk_mem_prod (hΩ'S hμ) (hBT hq₁B))).1.1,
    hWo, hWc, ⟨hq0ne, hq₁B⟩, fun q ⟨hne, hB⟩ => ?_, fun μ hμ q ⟨hne, hB⟩ => ?_⟩
  · have h1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ U := (hST (Set.mk_mem_prod (hΩ'S hμ₀') (hBT hB))).1.2
    have h2 := hUc _ h1 (q.2 0) hne
    have hEq : q.2 0 • (q.2 0)⁻¹ • q.2 = q.2 := by
      ext j; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hne]
    simpa [hEq] using h2
  · have hMem := hST (Set.mk_mem_prod (hΩ'S hμ) (hBT hB))
    have h2 := hVc _ hMem.2 (q.2 0) hne
    have hEq : q.2 0 • (q.2 0)⁻¹ • q.2 = q.2 := by
      ext j; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hne]
    have hHom' := hHom μ hMem.1.1 (q.1, (q.2 0)⁻¹ • q.2) hMem.1.2 (q.2 0) hne
    rw [← hHom'] at h2
    simpa [hEq] using h2

private lemma s33b2a1b_tube_nbhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {μ₀ : E} {q₀ : H3ModQ}
    (hΩo : IsOpen Ω) (hVo : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hWo : IsOpen W) (hWc : f1IsConic W)
    (hCont : ContinuousOn (fun x : E × F1PhasePt => f x.1 x.2) (Ω ×ˢ h3Tube V rZ rTh))
    (hHom : ∀ μ ∈ Ω, ∀ pt ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 →
      f μ (pt.1, c • pt.2) = ((f μ pt).1, c • (f μ pt).2))
    (hμ₀ : μ₀ ∈ Ω) (hq₀ : q₀ ∈ V)
    (hf₀ : f μ₀ (![0, q₀ 0, q₀ 1], ![1, 0, 0]) ∈ W) :
    ∃ (Ω' : Set E) (ρ rZ' rTh' : ℝ),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      0 < ρ ∧ Metric.ball q₀ ρ ⊆ V ∧
      0 < rZ' ∧ rZ' ≤ rZ ∧ 0 < rTh' ∧ rTh' ≤ rTh ∧
      ∀ μ ∈ Ω', Set.MapsTo (f μ) (h3Tube (Metric.ball q₀ ρ) rZ' rTh') W := by
  let pt₀ : F1PhasePt := (![0, q₀ 0, q₀ 1], ![1, 0, 0])
  have hpt₀ : pt₀ ∈ h3Tube V rZ rTh := by
    refine ⟨one_ne_zero, ?_, by simpa [pt₀] using hrZ, by simpa [pt₀] using hrTh, by simpa [pt₀] using hrTh⟩
    have hEq : h3BaseQ pt₀ = q₀ := funext fun j => by fin_cases j <;> simp [h3BaseQ, pt₀]
    rwa [hEq]
  obtain ⟨Ω', W0, hΩ'o, hμ₀', hΩ'sub, hW0o, hW0c, hpt0W0, _, hMap⟩ :=
    s33b2a1b_conic_nbhd hΩo (s33b2a1b_h3Tube_open hVo rZ rTh) (s33b2a1b_h3Tube_conic V rZ rTh)
      (s33b2a1b_h3Tube_sub_sector V rZ rTh) hWo hWc hCont hHom hμ₀ hpt₀ hf₀
  obtain ⟨ε, hε, hBε⟩ := Metric.isOpen_iff.mp hW0o pt₀ hpt0W0
  obtain ⟨ρV, hρV, hBV⟩ := Metric.isOpen_iff.mp hVo q₀ hq₀
  let ρ : ℝ := min (ε / 2) ρV
  let rZ' : ℝ := min (ε / 2) rZ
  let rTh' : ℝ := min (ε / 2) rTh
  refine ⟨Ω', ρ, rZ', rTh', hΩ'o, hμ₀', hΩ'sub, lt_min (by linarith) hρV,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hBV,
    lt_min (by linarith) hrZ, min_le_right _ _, lt_min (by linarith) hrTh, min_le_right _ _,
    fun μ hμ pt hpt => hMap μ hμ ?_⟩
  have h1 : (pt.1, (pt.2 0)⁻¹ • pt.2) ∈ Metric.ball pt₀ ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun j => ?_
      fin_cases j
      · simpa [pt₀] using lt_trans (lt_of_lt_of_le hpt.2.2.1 (min_le_left _ _)) (by linarith)
      · have hq : dist (h3BaseQ pt) q₀ < ρ := Metric.mem_ball.mp hpt.2.1
        rw [dist_eq_norm] at hq
        simpa [pt₀, h3BaseQ] using
          lt_trans (lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm (h3BaseQ pt - q₀) 0) hq) (min_le_left _ _)) (by linarith)
      · have hq : dist (h3BaseQ pt) q₀ < ρ := Metric.mem_ball.mp hpt.2.1
        rw [dist_eq_norm] at hq
        simpa [pt₀, h3BaseQ] using
          lt_trans (lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm (h3BaseQ pt - q₀) 1) hq) (min_le_left _ _)) (by linarith)
    · rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun j => ?_
      fin_cases j
      · simpa [pt₀, inv_mul_cancel₀ hpt.1] using hε
      · simpa [pt₀, inv_mul_eq_div] using lt_trans (lt_of_lt_of_le hpt.2.2.2.1 (min_le_left _ _)) (by linarith)
      · simpa [pt₀, inv_mul_eq_div] using lt_trans (lt_of_lt_of_le hpt.2.2.2.2 (min_le_left _ _)) (by linarith)
  have h2 := hW0c _ (hBε h1) (pt.2 0) hpt.1
  have hEq : pt.2 0 • (pt.2 0)⁻¹ • pt.2 = pt.2 := funext fun j => by
    simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hpt.1]
  simpa [hEq] using h2


/-! ### Part 3: Main Proof of `T_h_4c2d_lorentz_family_std_phase_tube_v1` -/

theorem S_h_4c2d_lorentz_family_std_phase_tube_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2d_lorentz_family_std_phase_tube_v1 := by
  refine ⟨⟨fun hΩo hUo hUc hUSec hVo hVc hCont hHom hμ₀ hq₀ hf₀ =>
      s33b2a1b_conic_nbhd hΩo hUo hUc hUSec hVo hVc hCont hHom hμ₀ hq₀ hf₀,
    fun hΩo hVo hrZ hrTh hWo hWc hCont hHom hμ₀ hq₀ hf₀ =>
      s33b2a1b_tube_nbhd hΩo hVo hrZ hrTh hWo hWc hCont hHom hμ₀ hq₀ hf₀⟩, ?_⟩
  intro k p₀ Ω_in V_tgt q₀_tgt rZ_t rTh_t U_t phi_st phiInv_st
    V_src_raw q₀_src_raw rZ_s rTh_s U_s phi_st_bar phiInv_st_bar
    U_J_src U_J_tgt Φ_J Φ_JInv
  dsimp only
  intro hΩo hp0Ω
    hVto hq0t hrZt hrTht hUto hUtc hUtSec hPhiStAn hPhiInvStAn hStProps
    hVsro hq0sr hrZs hrThs hUso hUsc hUsSec hPhiBarAn hPhiInvBarAn hBarProps
    hUJso hUJsc hUJsSec hUJto hUJtc hUJtSec hPhiJAn hPhiJInvAn hJProps
    hPt0UJt hPt0Us hLam0Ne hBase0 hSky0
  let Ω_in_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_in
  let V_src : Set H3ModQ := s33b2a1b_conjAng ⁻¹' V_src_raw
  let q₀_src : H3ModQ := s33b2a1b_conjAng q₀_src_raw
  let H_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p w => s33b2a1b_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))
  let H_barInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p z => g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (s33b2a1b_swapConjPhase z))
  let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p pt => H_bar p (Φ_J p (phi_st p pt))
  let Φ_stdInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p z => phiInv_st p (Φ_JInv p (H_barInv p z))
  have hP := s33b2a1b_conjParam_lin (k := k)
  have hQ := s33b2a1b_conjPhase_lin
  have hConjAngCont : Continuous s33b2a1b_conjAng := continuous_pi fun j => by
    fin_cases j <;> exact Complex.continuous_conj.comp (continuous_apply _)
  have hVso : IsOpen V_src := hVsro.preimage hConjAngCont
  have hq0s : q₀_src ∈ V_src := by simpa [V_src, q₀_src, s33b2a1b_conjAng_invol] using hq0sr
  have hUsConjO : IsOpen (f1ConjPhaseSet U_s) := hUso.preimage hQ.2.2.2
  have hUsConjC : f1IsConic (f1ConjPhaseSet U_s) := fun q hq c hc => by
    have hEq : conjVec (c • q.2) = star c • conjVec q.2 :=
      funext fun j => by simp [conjVec, Pi.smul_apply, smul_eq_mul]
    simpa [f1ConjPhaseSet, hEq] using hUsc (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
  have hHbarAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => H_bar x.1 x.2)
      (Ω_in ×ˢ f1ConjPhaseSet U_s) := s33b2a1b_schwarz_phase_inv hC2a hΩo hUso hPhiInvBarAn
  have hHbarInvAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => H_barInv x.1 x.2)
      (Ω_in ×ˢ h3Tube V_src rZ_s rTh_s) := by
    have h1 := s33b2a1b_schwarz_phase_fwd hC2a hΩo (s33b2a1b_h3Tube_open hVsro rZ_s rTh_s) hPhiBarAn
    rwa [s33b2a1b_h3Tube_swapConj] at h1
  -- Basic properties of `H_bar` and `H_barInv`.
  have hHbarProps : ∀ p ∈ Ω_in,
      Set.MapsTo (H_barInv p) (h3Tube V_src rZ_s rTh_s) (f1ConjPhaseSet U_s) ∧
      (∀ z ∈ h3Tube V_src rZ_s rTh_s, H_bar p (H_barInv p z) = z) ∧
      (∀ w ∈ f1ConjPhaseSet U_s, H_barInv p (H_bar p w) = w) ∧
      (∀ w ∈ f1ConjPhaseSet U_s, ∀ c : ℂ, c ≠ 0 → H_bar p (w.1, c • w.2) = ((H_bar p w).1, c • (H_bar p w).2)) ∧
      (∀ z ∈ h3Tube V_src rZ_s rTh_s, ∀ c : ℂ, c ≠ 0 →
        H_barInv p (z.1, c • z.2) = ((H_barInv p z).1, c • (H_barInv p z).2)) := by
    intro p hp
    have hbp := hBarProps (h4ConjParamV1 p) (by simpa [Ω_in_bar, s33b2a1b_conjParam_invol] using hp)
    have hSwIn : ∀ z ∈ h3Tube V_src rZ_s rTh_s, s33b2a1b_swapConjPhase z ∈ h3Tube V_src_raw rZ_s rTh_s := fun z hz => by
      rwa [← s33b2a1b_h3Tube_swapConj] at hz
    have hConjVec : ∀ v : F1Coord, conjVec (conjVec v) = v := fun v => funext fun j => by simp [conjVec]
    refine ⟨fun z hz => by simpa [f1ConjPhaseSet, H_barInv, g5ConjPhasePt, hConjVec] using hbp.1 (hSwIn z hz),
      fun z hz => by
        simp only [H_bar, H_barInv, s33b2a1b_conjPhase_invol]
        rw [hbp.2.1 _ (hSwIn z hz), s33b2a1b_swapConjPhase_invol],
      fun w hw => by
        have hw' : g5ConjPhasePt w ∈ U_s := hw
        simp only [H_bar, H_barInv, s33b2a1b_swapConjPhase_invol]
        rw [hbp.2.2.1 _ hw', s33b2a1b_conjPhase_invol],
      fun w hw c hc => by
        have hw' : g5ConjPhasePt w ∈ U_s := hw
        have h1 : g5ConjPhasePt (w.1, c • w.2) = ((g5ConjPhasePt w).1, star c • (g5ConjPhasePt w).2) :=
          Prod.ext rfl (funext fun j => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
        dsimp only [H_bar]
        rw [h1, hbp.2.2.2.2.1 _ hw' (star c) (star_ne_zero.mpr hc)]
        exact Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase, Pi.smul_apply, smul_eq_mul]),
      fun z hz c hc => by
        have h1 : s33b2a1b_swapConjPhase (z.1, c • z.2) =
            ((s33b2a1b_swapConjPhase z).1, star c • (s33b2a1b_swapConjPhase z).2) :=
          Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase, Pi.smul_apply, smul_eq_mul])
        simp only [H_barInv, h1, hbp.2.2.2.1 _ (hSwIn z hz) (star c) (star_ne_zero.mpr hc)]
        exact Prod.ext rfl (funext fun j => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])⟩
  -- Pointwise check at `p₀` for `pt₀_t := (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])` and `pt₀_s := (![0, q₀_src 0, q₀_src 1], ![1, 0, 0])`.
  let pt₀_t : F1PhasePt := (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])
  let pt₀_s : F1PhasePt := (![0, q₀_src 0, q₀_src 1], ![1, 0, 0])
  have hLam0Ne' : (Φ_std p₀ pt₀_t).2 0 ≠ 0 := hLam0Ne
  have hpt0t_tube : pt₀_t ∈ h3Tube V_tgt rZ_t rTh_t := by
    refine ⟨one_ne_zero, ?_, by simpa [pt₀_t] using hrZt, by simpa [pt₀_t] using hrTht, by simpa [pt₀_t] using hrTht⟩
    have hEq : h3BaseQ pt₀_t = q₀_tgt := funext fun j => by fin_cases j <;> simp [h3BaseQ, pt₀_t]
    rwa [hEq]
  have hpt0s_tube : pt₀_s ∈ h3Tube V_src rZ_s rTh_s := by
    refine ⟨one_ne_zero, ?_, by simpa [pt₀_s] using hrZs, by simpa [pt₀_s] using hrThs, by simpa [pt₀_s] using hrThs⟩
    have hEq : h3BaseQ pt₀_s = q₀_src := funext fun j => by fin_cases j <;> simp [h3BaseQ, pt₀_s]
    rwa [hEq]
  have hPhi0_eq : Φ_std p₀ pt₀_t = (pt₀_s.1, (Φ_std p₀ pt₀_t).2 0 • pt₀_s.2) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · fin_cases j
      · simpa [pt₀_s, pt₀_t, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky0.1
      · simpa [pt₀_s, pt₀_t, q₀_src, h3BaseQ, Φ_std, H_bar, s33b2a1b_swapConjPhase, s33b2a1b_conjAng] using congrFun hBase0 0
      · simpa [pt₀_s, pt₀_t, q₀_src, h3BaseQ, Φ_std, H_bar, s33b2a1b_swapConjPhase, s33b2a1b_conjAng] using congrFun hBase0 1
    · fin_cases j
      · simp [pt₀_s, Pi.smul_apply, smul_eq_mul]
      · simpa [pt₀_s, pt₀_t, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky0.2.1
      · simpa [pt₀_s, pt₀_t, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky0.2.2
  have hHbarInv0_UJs : H_barInv p₀ pt₀_s ∈ U_J_src := by
    have h1 : H_barInv p₀ (Φ_std p₀ pt₀_t) = Φ_J p₀ (phi_st p₀ pt₀_t) := (hHbarProps p₀ hp0Ω).2.2.1 _ hPt0Us
    have h2 : H_barInv p₀ (Φ_std p₀ pt₀_t) ∈ U_J_src := h1 ▸ (hJProps p₀ hp0Ω).1 hPt0UJt
    rw [hPhi0_eq, (hHbarProps p₀ hp0Ω).2.2.2.2 pt₀_s hpt0s_tube ((Φ_std p₀ pt₀_t).2 0) hLam0Ne'] at h2
    have h3 := hUJsc _ h2 ((Φ_std p₀ pt₀_t).2 0)⁻¹ (inv_ne_zero hLam0Ne')
    have hEq : ((Φ_std p₀ pt₀_t).2 0)⁻¹ • (Φ_std p₀ pt₀_t).2 0 • (H_barInv p₀ pt₀_s).2 = (H_barInv p₀ pt₀_s).2 := by
      ext j; simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hLam0Ne']
    simpa [hEq] using h3
  have hJInv0_Ut : Φ_JInv p₀ (H_barInv p₀ pt₀_s) ∈ U_t ∩ U_J_tgt := by
    have h1 : Φ_JInv p₀ (H_barInv p₀ (Φ_std p₀ pt₀_t)) = phi_st p₀ pt₀_t := by
      rw [(hHbarProps p₀ hp0Ω).2.2.1 _ hPt0Us, (hJProps p₀ hp0Ω).2.1 _ hPt0UJt]
    have h2 : Φ_JInv p₀ (H_barInv p₀ (Φ_std p₀ pt₀_t)) ∈ U_t ∩ U_J_tgt :=
      h1 ▸ ⟨(hStProps p₀ hp0Ω).1 hpt0t_tube, hPt0UJt⟩
    rw [hPhi0_eq, (hHbarProps p₀ hp0Ω).2.2.2.2 pt₀_s hpt0s_tube ((Φ_std p₀ pt₀_t).2 0) hLam0Ne',
      (hJProps p₀ hp0Ω).2.2.2.2.1 _ hHbarInv0_UJs ((Φ_std p₀ pt₀_t).2 0) hLam0Ne'] at h2
    have hEq : ((Φ_std p₀ pt₀_t).2 0)⁻¹ • (Φ_std p₀ pt₀_t).2 0 • (Φ_JInv p₀ (H_barInv p₀ pt₀_s)).2 =
        (Φ_JInv p₀ (H_barInv p₀ pt₀_s)).2 := by
      ext j; simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hLam0Ne']
    exact ⟨by simpa [hEq] using hUtc _ h2.1 _ (inv_ne_zero hLam0Ne'),
           by simpa [hEq] using hUJtc _ h2.2 _ (inv_ne_zero hLam0Ne')⟩
  have hStdInv0_Tt : Φ_stdInv p₀ pt₀_s ∈ h3Tube V_tgt rZ_t rTh_t := by
    have h1 : Φ_stdInv p₀ (Φ_std p₀ pt₀_t) = pt₀_t := by
      simp only [Φ_stdInv]
      rw [(hHbarProps p₀ hp0Ω).2.2.1 _ hPt0Us, (hJProps p₀ hp0Ω).2.1 _ hPt0UJt,
        (hStProps p₀ hp0Ω).2.1 _ hpt0t_tube]
    have h2 : Φ_stdInv p₀ (Φ_std p₀ pt₀_t) ∈ h3Tube V_tgt rZ_t rTh_t := by rwa [h1]
    have hHom : Φ_stdInv p₀ (Φ_std p₀ pt₀_t) = ((Φ_stdInv p₀ pt₀_s).1, (Φ_std p₀ pt₀_t).2 0 • (Φ_stdInv p₀ pt₀_s).2) := by
      simp only [Φ_stdInv]
      conv_lhs => rw [hPhi0_eq]
      rw [(hHbarProps p₀ hp0Ω).2.2.2.2 pt₀_s hpt0s_tube ((Φ_std p₀ pt₀_t).2 0) hLam0Ne',
        (hJProps p₀ hp0Ω).2.2.2.2.1 _ hHbarInv0_UJs ((Φ_std p₀ pt₀_t).2 0) hLam0Ne',
        (hStProps p₀ hp0Ω).2.2.2.2.1 _ hJInv0_Ut.1 ((Φ_std p₀ pt₀_t).2 0) hLam0Ne']
    rw [hHom] at h2
    have h3 := s33b2a1b_h3Tube_conic V_tgt rZ_t rTh_t _ h2 ((Φ_std p₀ pt₀_t).2 0)⁻¹ (inv_ne_zero hLam0Ne')
    have hEq : ((Φ_std p₀ pt₀_t).2 0)⁻¹ • (Φ_std p₀ pt₀_t).2 0 • (Φ_stdInv p₀ pt₀_s).2 = (Φ_stdInv p₀ pt₀_s).2 := by
      ext j; simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hLam0Ne']
    simpa [hEq] using h3
  -- Step A: Shrink `(Ω_A, V_s2, rZ_s2, rTh_s2)` around `(p₀, q₀_src)` so `Φ_stdInv` maps cleanly into `h3Tube V_tgt rZ_t rTh_t`.
  obtain ⟨Ω_A1, ρ_s1, rZ_s1, rTh_s1, hΩA1o, hp0A1, hΩA1sub, hρs1, hBs1Sub, hrZs1, hrZs1Le, hrThs1, hrThs1Le, hMapA1⟩ :=
    s33b2a1b_tube_nbhd hΩo hVso hrZs hrThs hUJso hUJsc hHbarInvAn.continuousOn
      (fun p hp => (hHbarProps p hp).2.2.2.2) hp0Ω hq0s hHbarInv0_UJs
  have hJInvBarCont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_JInv x.1 (H_barInv x.1 x.2))
      (Ω_A1 ×ˢ h3Tube (Metric.ball q₀_src ρ_s1) rZ_s1 rTh_s1) :=
    hPhiJInvAn.continuousOn.comp (continuousOn_fst.prodMk
      (hHbarInvAn.continuousOn.mono (Set.prod_mono hΩA1sub (s33b2a1b_h3Tube_mono hBs1Sub hrZs1Le hrThs1Le))))
      (fun x hx => ⟨hΩA1sub hx.1, hMapA1 x.1 hx.1 hx.2⟩)
  obtain ⟨Ω_A2, ρ_s2, rZ_s2', rTh_s2', hΩA2o, hp0A2, hΩA2sub, hρs2, hBs2Sub, hrZs2', hrZs2'Le, hrThs2', hrThs2'Le, hMapA2⟩ :=
    s33b2a1b_tube_nbhd (f := fun p z => Φ_JInv p (H_barInv p z)) hΩA1o Metric.isOpen_ball hrZs1 hrThs1 (hUto.inter hUJto)
      (fun q hq c hc => ⟨hUtc q hq.1 c hc, hUJtc q hq.2 c hc⟩) hJInvBarCont
      (fun p hp z hz c hc => by
        rw [(hHbarProps p (hΩA1sub hp)).2.2.2.2 z (s33b2a1b_h3Tube_mono hBs1Sub hrZs1Le hrThs1Le hz) c hc,
          (hJProps p (hΩA1sub hp)).2.2.2.2.1 _ (hMapA1 p hp hz) c hc])
      hp0A1 (Metric.mem_ball_self hρs1) hJInv0_Ut
  have hStdInvContA2 : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2)
      (Ω_A2 ×ˢ h3Tube (Metric.ball q₀_src ρ_s2) rZ_s2' rTh_s2') :=
    hPhiInvStAn.continuousOn.comp (continuousOn_fst.prodMk
      (hJInvBarCont.mono (Set.prod_mono hΩA2sub (s33b2a1b_h3Tube_mono hBs2Sub hrZs2'Le hrThs2'Le))))
      (fun x hx => ⟨hΩA1sub (hΩA2sub hx.1), (hMapA2 x.1 hx.1 hx.2).1⟩)
  obtain ⟨Ω_A, ρ_s, rZ_s2, rTh_s2, hΩAo, hp0A, hΩAsub, hρs, hBsSub, hrZs2, hrZs2Le, hrThs2, hrThs2Le, hMapA⟩ :=
    s33b2a1b_tube_nbhd hΩA2o Metric.isOpen_ball hrZs2' hrThs2'
      (s33b2a1b_h3Tube_open hVto rZ_t rTh_t) (s33b2a1b_h3Tube_conic V_tgt rZ_t rTh_t) hStdInvContA2
      (fun p hp z hz c hc => by
        have hpΩ := hΩA1sub (hΩA2sub hp)
        have hz1 := s33b2a1b_h3Tube_mono hBs2Sub hrZs2'Le hrThs2'Le hz
        simp only [Φ_stdInv]
        rw [(hHbarProps p hpΩ).2.2.2.2 z (s33b2a1b_h3Tube_mono hBs1Sub hrZs1Le hrThs1Le hz1) c hc,
          (hJProps p hpΩ).2.2.2.2.1 _ (hMapA1 p (hΩA2sub hp) hz1) c hc,
          (hStProps p hpΩ).2.2.2.2.1 _ (hMapA2 p hp hz).1 c hc])
      hp0A2 (Metric.mem_ball_self hρs2) hStdInv0_Tt
  let V_s2 : Set H3ModQ := Metric.ball q₀_src ρ_s
  have hΩA_in : Ω_A ⊆ Ω_in := hΩAsub.trans (hΩA2sub.trans hΩA1sub)
  have hVs2_sub : V_s2 ⊆ V_src := hBsSub.trans (hBs2Sub.trans hBs1Sub)
  have hrZs2_le : rZ_s2 ≤ rZ_s := hrZs2Le.trans (hrZs2'Le.trans hrZs1Le)
  have hrThs2_le : rTh_s2 ≤ rTh_s := hrThs2Le.trans (hrThs2'Le.trans hrThs1Le)
  have hA_props : ∀ p ∈ Ω_A, ∀ z ∈ h3Tube V_s2 rZ_s2 rTh_s2,
      H_barInv p z ∈ U_J_src ∧ Φ_JInv p (H_barInv p z) ∈ U_t ∩ U_J_tgt ∧ Φ_stdInv p z ∈ h3Tube V_tgt rZ_t rTh_t := by
    intro p hp z hz
    have hz2 := s33b2a1b_h3Tube_mono hBsSub hrZs2Le hrThs2Le hz
    have hz1 := s33b2a1b_h3Tube_mono hBs2Sub hrZs2'Le hrThs2'Le hz2
    exact ⟨hMapA1 p (hΩA2sub (hΩAsub hp)) hz1, hMapA2 p (hΩAsub hp) hz2, hMapA p hp hz⟩
  -- Step B: Shrink `(Ω_B, V_t2, rZ_t2, rTh_t2)` around `(p₀, q₀_tgt)` so `Φ_std` maps cleanly into `h3Tube V_s2 rZ_s2 rTh_s2`.
  obtain ⟨Ω_B1, ρ_t1, rZ_t1, rTh_t1, hΩB1o, hp0B1, hΩB1sub, hρt1, hBt1Sub, hrZt1, hrZt1Le, hrTht1, hrTht1Le, hMapB1⟩ :=
    s33b2a1b_tube_nbhd hΩAo hVto hrZt hrTht (hUto.inter hUJto)
      (fun q hq c hc => ⟨hUtc q hq.1 c hc, hUJtc q hq.2 c hc⟩)
      (hPhiStAn.continuousOn.mono (Set.prod_mono hΩA_in Subset.rfl))
      (fun p hp => (hStProps p (hΩA_in hp)).2.2.2.1)
      hp0A hq0t ⟨(hStProps p₀ hp0Ω).1 hpt0t_tube, hPt0UJt⟩
  have hJStCont : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J x.1 (phi_st x.1 x.2))
      (Ω_B1 ×ˢ h3Tube (Metric.ball q₀_tgt ρ_t1) rZ_t1 rTh_t1) :=
    hPhiJAn.continuousOn.comp (continuousOn_fst.prodMk
      (hPhiStAn.continuousOn.mono (Set.prod_mono (hΩB1sub.trans hΩA_in) (s33b2a1b_h3Tube_mono hBt1Sub hrZt1Le hrTht1Le))))
      (fun x hx => ⟨hΩA_in (hΩB1sub hx.1), (hMapB1 x.1 hx.1 hx.2).2⟩)
  obtain ⟨Ω_B2, ρ_t2, rZ_t2', rTh_t2', hΩB2o, hp0B2, hΩB2sub, hρt2, hBt2Sub, hrZt2', hrZt2'Le, hrTht2', hrTht2'Le, hMapB2⟩ :=
    s33b2a1b_tube_nbhd (f := fun p pt => Φ_J p (phi_st p pt)) hΩB1o Metric.isOpen_ball hrZt1 hrTht1 (hUJso.inter hUsConjO)
      (fun q hq c hc => ⟨hUJsc q hq.1 c hc, hUsConjC q hq.2 c hc⟩) hJStCont
      (fun p hp pt hpt c hc => by
        have hpΩ := hΩA_in (hΩB1sub hp)
        rw [(hStProps p hpΩ).2.2.2.1 pt (s33b2a1b_h3Tube_mono hBt1Sub hrZt1Le hrTht1Le hpt) c hc,
          (hJProps p hpΩ).2.2.2.1 _ (hMapB1 p hp hpt).2 c hc])
      hp0B1 (Metric.mem_ball_self hρt1) ⟨(hJProps p₀ hp0Ω).1 hPt0UJt, hPt0Us⟩
  have hStdContB2 : ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2)
      (Ω_B2 ×ˢ h3Tube (Metric.ball q₀_tgt ρ_t2) rZ_t2' rTh_t2') :=
    hHbarAn.continuousOn.comp (continuousOn_fst.prodMk
      (hJStCont.mono (Set.prod_mono hΩB2sub (s33b2a1b_h3Tube_mono hBt2Sub hrZt2'Le hrTht2'Le))))
      (fun x hx => ⟨hΩA_in (hΩB1sub (hΩB2sub hx.1)), (hMapB2 x.1 hx.1 hx.2).2⟩)
  have hPhi0_in_Vs2 : Φ_std p₀ pt₀_t ∈ h3Tube V_s2 rZ_s2 rTh_s2 := by
    rw [hPhi0_eq]
    exact s33b2a1b_h3Tube_conic V_s2 rZ_s2 rTh_s2 pt₀_s
      ⟨one_ne_zero, by
        have hEq : h3BaseQ pt₀_s = q₀_src := funext fun j => by fin_cases j <;> simp [h3BaseQ, pt₀_s]
        rw [hEq]; exact Metric.mem_ball_self hρs,
       by simpa [pt₀_s] using hrZs2, by simpa [pt₀_s] using hrThs2, by simpa [pt₀_s] using hrThs2⟩
      ((Φ_std p₀ pt₀_t).2 0) hLam0Ne'
  obtain ⟨Ω_B, ρ_t, rZ_t2, rTh_t2, hΩBo, hp0B, hΩBsub, hρt, hBtSub, hrZt2, hrZt2Le, hrTht2, hrTht2Le, hMapB⟩ :=
    s33b2a1b_tube_nbhd hΩB2o Metric.isOpen_ball hrZt2' hrTht2'
      (s33b2a1b_h3Tube_open Metric.isOpen_ball rZ_s2 rTh_s2) (s33b2a1b_h3Tube_conic V_s2 rZ_s2 rTh_s2) hStdContB2
      (fun p hp pt hpt c hc => by
        have hpΩ := hΩA_in (hΩB1sub (hΩB2sub hp))
        have hpt1 := s33b2a1b_h3Tube_mono hBt2Sub hrZt2'Le hrTht2'Le hpt
        simp only [Φ_std]
        rw [(hStProps p hpΩ).2.2.2.1 pt (s33b2a1b_h3Tube_mono hBt1Sub hrZt1Le hrTht1Le hpt1) c hc,
          (hJProps p hpΩ).2.2.2.1 _ (hMapB1 p (hΩB2sub hp) hpt1).2 c hc,
          (hHbarProps p hpΩ).2.2.2.1 _ (hMapB2 p hp hpt).2 c hc])
      hp0B2 (Metric.mem_ball_self hρt2) hPhi0_in_Vs2
  let V_t2 : Set H3ModQ := Metric.ball q₀_tgt ρ_t
  have hΩB_A : Ω_B ⊆ Ω_A := hΩBsub.trans (hΩB2sub.trans hΩB1sub)
  have hΩB_in : Ω_B ⊆ Ω_in := hΩB_A.trans hΩA_in
  have hVt2_sub : V_t2 ⊆ V_tgt := hBtSub.trans (hBt2Sub.trans hBt1Sub)
  have hrZt2_le : rZ_t2 ≤ rZ_t := hrZt2Le.trans (hrZt2'Le.trans hrZt1Le)
  have hrTht2_le : rTh_t2 ≤ rTh_t := hrTht2Le.trans (hrTht2'Le.trans hrTht1Le)
  have hB_props : ∀ p ∈ Ω_B, ∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2,
      phi_st p pt ∈ U_t ∩ U_J_tgt ∧ Φ_J p (phi_st p pt) ∈ U_J_src ∩ f1ConjPhaseSet U_s ∧
      Φ_std p pt ∈ h3Tube V_s2 rZ_s2 rTh_s2 := by
    intro p hp pt hpt
    have hpt2 := s33b2a1b_h3Tube_mono hBtSub hrZt2Le hrTht2Le hpt
    have hpt1 := s33b2a1b_h3Tube_mono hBt2Sub hrZt2'Le hrTht2'Le hpt2
    exact ⟨hMapB1 p (hΩB2sub (hΩBsub hp)) hpt1, hMapB2 p (hΩBsub hp) hpt2, hMapB p hp hpt⟩
  -- Analyticity, inverse, homogeneity, and symplectic laws of `Φ_std`, `Φ_stdInv` on `Ω_B`.
  have hPhiStdAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2)
      (Ω_B ×ˢ h3Tube V_t2 rZ_t2 rTh_t2) := by
    intro ⟨p, pt⟩ ⟨hp, hpt⟩
    have hP1 := hB_props p hp pt hpt
    have h1 : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, phi_st x.1 x.2)) (p, pt) :=
      analyticAt_fst.prod (hPhiStAn (p, pt) ⟨hΩB_in hp, s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le hpt⟩)
    have h2 : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, Φ_J x.1 (phi_st x.1 x.2))) (p, pt) :=
      analyticAt_fst.prod (AnalyticAt.comp (g := fun y : H1PassiveParameterV1 k × F1PhasePt => Φ_J y.1 y.2)
        (f := fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, phi_st x.1 x.2))
        (hPhiJAn (p, phi_st p pt) ⟨hΩB_in hp, hP1.1.2⟩) h1)
    exact AnalyticAt.comp (g := fun y : H1PassiveParameterV1 k × F1PhasePt => H_bar y.1 y.2)
      (f := fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, Φ_J x.1 (phi_st x.1 x.2)))
      (hHbarAn (p, Φ_J p (phi_st p pt)) ⟨hΩB_in hp, hP1.2.1.2⟩) h2
  have hPhiStdInvAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2)
      (Ω_B ×ˢ h3Tube V_s2 rZ_s2 rTh_s2) := by
    intro ⟨p, z⟩ ⟨hp, hz⟩
    have hP1 := hA_props p (hΩB_A hp) z hz
    have h1 : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, H_barInv x.1 x.2)) (p, z) :=
      analyticAt_fst.prod (hHbarInvAn (p, z) ⟨hΩB_in hp, s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le hz⟩)
    have h2 : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, Φ_JInv x.1 (H_barInv x.1 x.2))) (p, z) :=
      analyticAt_fst.prod (AnalyticAt.comp (g := fun y : H1PassiveParameterV1 k × F1PhasePt => Φ_JInv y.1 y.2)
        (f := fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, H_barInv x.1 x.2))
        (hPhiJInvAn (p, H_barInv p z) ⟨hΩB_in hp, hP1.1⟩) h1)
    exact AnalyticAt.comp (g := fun y : H1PassiveParameterV1 k × F1PhasePt => phiInv_st y.1 y.2)
      (f := fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, Φ_JInv x.1 (H_barInv x.1 x.2)))
      (hPhiInvStAn (p, Φ_JInv p (H_barInv p z)) ⟨hΩB_in hp, hP1.2.1.1⟩) h2
  have hStdLeftInv : ∀ p ∈ Ω_B, ∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2, Φ_stdInv p (Φ_std p pt) = pt := by
    intro p hp pt hpt
    have hP1 := hB_props p hp pt hpt
    simp only [Φ_stdInv, Φ_std]
    rw [(hHbarProps p (hΩB_in hp)).2.2.1 _ hP1.2.1.2, (hJProps p (hΩB_in hp)).2.1 _ hP1.1.2,
      (hStProps p (hΩB_in hp)).2.1 _ (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le hpt)]
  have hStdRightInv : ∀ p ∈ Ω_B, ∀ z ∈ h3Tube V_s2 rZ_s2 rTh_s2, Φ_std p (Φ_stdInv p z) = z := by
    intro p hp z hz
    have hP1 := hA_props p (hΩB_A hp) z hz
    simp only [Φ_std, Φ_stdInv]
    rw [(hStProps p (hΩB_in hp)).2.2.1 _ hP1.2.1.1, (hJProps p (hΩB_in hp)).2.2.1 _ hP1.1,
      (hHbarProps p (hΩB_in hp)).2.1 _ (s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le hz)]
  have hStdHom : ∀ p ∈ Ω_B, ∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2, ∀ c : ℂ, c ≠ 0 →
      Φ_std p (pt.1, c • pt.2) = ((Φ_std p pt).1, c • (Φ_std p pt).2) := by
    intro p hp pt hpt c hc
    have hP1 := hB_props p hp pt hpt
    simp only [Φ_std]
    rw [(hStProps p (hΩB_in hp)).2.2.2.1 pt (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le hpt) c hc,
      (hJProps p (hΩB_in hp)).2.2.2.1 _ hP1.1.2 c hc,
      (hHbarProps p (hΩB_in hp)).2.2.2.1 _ hP1.2.1.2 c hc]
  have hStdSymp : ∀ p ∈ Ω_B, ∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Φ_std p pt).2 a * (fderiv ℂ (Φ_std p) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a := by
    intro p hp pt hpt v
    have hpΩ := hΩB_in hp
    have hpbar : h4ConjParamV1 p ∈ Ω_in_bar := by simpa [Ω_in_bar, s33b2a1b_conjParam_invol] using hpΩ
    have hP1 := hB_props p hp pt hpt
    have hpt_big := s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le hpt
    have hDSt : DifferentiableAt ℂ (phi_st p) pt :=
      ((hPhiStAn (p, pt) ⟨hpΩ, hpt_big⟩).comp (f := fun z : F1PhasePt => (p, z))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hDJ : DifferentiableAt ℂ (Φ_J p) (phi_st p pt) :=
      ((hPhiJAn (p, phi_st p pt) ⟨hpΩ, hP1.1.2⟩).comp (f := fun z : F1PhasePt => (p, z))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hDH : DifferentiableAt ℂ (H_bar p) (Φ_J p (phi_st p pt)) :=
      ((hHbarAn (p, Φ_J p (phi_st p pt)) ⟨hpΩ, hP1.2.1.2⟩).comp (f := fun z : F1PhasePt => (p, z))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hSympBar : ∀ u : F1PhasePt,
        ∑ a : Fin 3, (H_bar p (Φ_J p (phi_st p pt))).2 a * (fderiv ℂ (H_bar p) (Φ_J p (phi_st p pt)) u).1 a =
          ∑ a : Fin 3, (Φ_J p (phi_st p pt)).2 a * u.1 a := by
      let w0 := Φ_J p (phi_st p pt)
      have hInvIn : phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w0) ∈ h3Tube V_src_raw rZ_s rTh_s := by
        have h1 : H_bar p w0 ∈ h3Tube V_src rZ_s rTh_s := s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le hP1.2.2
        rw [← s33b2a1b_h3Tube_swapConj] at h1
        simpa [H_bar, s33b2a1b_swapConjPhase_invol] using h1
      have hW0_open : IsOpen (U_s ∩ phiInv_st_bar (h4ConjParamV1 p) ⁻¹' h3Tube V_src_raw rZ_s rTh_s) :=
        ((hPhiInvBarAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => ⟨hpbar, hz⟩)).isOpen_inter_preimage hUso (s33b2a1b_h3Tube_open hVsro rZ_s rTh_s))
      have hDInv : DifferentiableAt ℂ (phiInv_st_bar (h4ConjParamV1 p)) (g5ConjPhasePt w0) :=
        ((hPhiInvBarAn (h4ConjParamV1 p, g5ConjPhasePt w0) ⟨hpbar, hP1.2.1.2⟩).comp
          (f := fun z : F1PhasePt => (h4ConjParamV1 p, z)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hSympInv : ∀ u : F1PhasePt,
          ∑ a : Fin 3, (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w0)).2 a *
              (fderiv ℂ (phiInv_st_bar (h4ConjParamV1 p)) (g5ConjPhasePt w0) u).1 a =
            ∑ a : Fin 3, (g5ConjPhasePt w0).2 a * u.1 a :=
        s33b2a1b_symp_inv (f := phi_st_bar (h4ConjParamV1 p)) (fInv := phiInv_st_bar (h4ConjParamV1 p))
          hW0_open (fun z hz => hz.2) (fun z hz => (hBarProps _ hpbar).2.2.1 z hz.1)
          (fun q hq => ((hPhiBarAn (h4ConjParamV1 p, q) ⟨hpbar, hq⟩).comp
            (f := fun z : F1PhasePt => (h4ConjParamV1 p, z)) (analyticAt_const.prod analyticAt_id)).differentiableAt)
          (fun z hz => ((hPhiInvBarAn (h4ConjParamV1 p, z) ⟨hpbar, hz.1⟩).comp
            (f := fun z : F1PhasePt => (h4ConjParamV1 p, z)) (analyticAt_const.prod analyticAt_id)).differentiableAt)
          (hBarProps _ hpbar).2.2.2.2.2 ⟨hP1.2.1.2, hInvIn⟩
      exact s33b2a1b_symp_conj hDInv hSympInv
    exact s33b2a1b_symp_comp (f := H_bar p) (g := fun z => Φ_J p (phi_st p z)) hDH (hDJ.comp pt hDSt) hSympBar
      (s33b2a1b_symp_comp (f := Φ_J p) (g := phi_st p) hDJ hDSt ((hJProps p hpΩ).2.2.2.2.2 _ hP1.1.2)
        ((hStProps p hpΩ).2.2.2.2.2 pt hpt_big)) v
  exact ⟨Ω_B, ρ_t, ρ_s, rZ_t2, rTh_t2, rZ_s2, rTh_s2,
    hΩBo, hp0B, hΩB_in, hρt, hVt2_sub, hρs, hVs2_sub,
    hrZt2, hrZt2_le, hrTht2, hrTht2_le, hrZs2, hrZs2_le, hrThs2, hrThs2_le,
    hHbarAn, hHbarInvAn, hPhiStdAn, hPhiStdInvAn, hHbarProps,
    fun p hp =>
      ⟨fun pt hpt =>
        let h1 := hB_props p hp pt hpt
        ⟨h1.1, h1.2.1, h1.2.2, hStdLeftInv p hp pt hpt, hStdHom p hp pt hpt, hStdSymp p hp pt hpt⟩,
       fun z hz =>
        let h1 := hA_props p (hΩB_A hp) z hz
        ⟨h1.1, h1.2.1, h1.2.2, hStdRightInv p hp z hz⟩⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
