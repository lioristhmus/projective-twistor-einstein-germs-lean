module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2a_leading_and_conj_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2b_inter_engine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2c_evol_properties_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of Stage-2c of Appendix G.2 (`S_g_2c_evol_properties_v1_v1`)

Constructive Stage-2c proof of `T_g_2c_evol_properties_v1` (Part 3a–3f of Lemma G.2):
analytic filtered tangent evolution `S_a`, ODE `S' = B S`, uniqueness, linearity, joint
holomorphy & uniform Gevrey-1 bounds, two-sided analytic reverse inverse `S_a^{-1}`,
exact semilinearity `S_a(P · m) = φ_a(P) · S_a(m)`, and locality.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

private lemma sg2Fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp


private def sg2DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)


private def sg2DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)


private def sg2DirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)


private def sg2DirT : G1ModPt := (0, 1)


private def sg2DirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) : E → ℂ :=
  fun x => fderiv ℂ f x v


private lemma sg2DY_eq (i : Fin 3) : f1DY i = sg2DirD (sg2DirY i) := rfl


private lemma sg2DP_eq (i : Fin 3) : f1DP i = sg2DirD (sg2DirP i) := rfl


private lemma sg2ModDq_eq (i : Fin 2) : g1ModDq i = sg2DirD (sg2DirQ i) := rfl


private lemma sg2ModDt_eq : g1ModDt = sg2DirD sg2DirT := rfl


private lemma sg2DirD_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    ∀ ⦃x⦄, x ∈ U → sg2DirD v f x = sg2DirD v g x := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hfg⟩
  simp only [sg2DirD, hev.fderiv_eq]


private lemma sg2DirD_iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    ∀ ⦃x⦄, x ∈ U → (sg2DirD v)^[k] f x = (sg2DirD v)^[k] g x := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sg2DirD_congr v hU (fun y hy => ih hy) hx


private lemma sg2DirD_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (c : ℂ) (x : E) : sg2DirD v (fun _ : E => c) x = 0 := by
  simp [sg2DirD]


private lemma sg2DirD_iter_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) (x : E) : (sg2DirD v)^[k] (fun _ : E => (0 : ℂ)) x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (sg2DirD v)^[k] (fun _ : E => (0 : ℂ)) = fun _ => 0 := funext ih
    rw [hfun]
    exact sg2DirD_const v 0 x


private lemma sg2DirD_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (sg2DirD v f) x := by
  have h1 : AnalyticAt ℂ (fderiv ℂ f) x := hf.fderiv
  exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h1


private lemma sg2DirD_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (sg2DirD v f) U :=
  fun x hx => sg2DirD_analyticAt v (hf x hx)


private lemma sg2DirD_iter_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((sg2DirD v)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ']
    exact sg2DirD_analyticOnNhd v ih


private lemma sg2DirD_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    sg2DirD v (sg2DirD w f) x = sg2DirD w (sg2DirD v f) x := by
  have hcont : ContDiffAt ℂ 2 f x := hf.contDiffAt.of_le le_top
  have hfd : fderiv ℂ (sg2DirD w f) x = (fderiv ℂ (fderiv ℂ f) x).flip w := by
    have h1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℂ ℂ w) (fderiv ℂ f y))
        ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
      ((ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt).comp x hf.fderiv.differentiableAt.hasFDerivAt
    exact h1.fderiv
  have hfd2 : fderiv ℂ (sg2DirD v f) x = (fderiv ℂ (fderiv ℂ f) x).flip v := by
    have h1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℂ ℂ v) (fderiv ℂ f y))
        ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
      ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt).comp x hf.fderiv.differentiableAt.hasFDerivAt
    exact h1.fderiv
  simp only [sg2DirD, hfd, hfd2, ContinuousLinearMap.flip_apply]
  exact hcont.isSymmSndFDerivAt (by simp) v w


private lemma sg2DirD_iter_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : E) (a b : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃x⦄, x ∈ U → (sg2DirD v)^[a] ((sg2DirD w)^[b] f) x = (sg2DirD w)^[b] ((sg2DirD v)^[a] f) x := by
  have hstep : ∀ {g : E → ℂ}, AnalyticOnNhd ℂ g U →
      Set.EqOn (sg2DirD v ((sg2DirD w)^[b] g)) ((sg2DirD w)^[b] (sg2DirD v g)) U := by
    induction b with
    | zero => intro _ _ _ _; rfl
    | succ b ihb =>
      intro g hg y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [sg2DirD_comm v w (sg2DirD_iter_analyticOnNhd w b hg y hy)]
      exact sg2DirD_congr w hU (fun z hz => ihb hg hz) hy
  induction a generalizing f with
  | zero => intro x _; rfl
  | succ a iha =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg2DirD_congr v hU (fun y hy => iha hf hy) hx]
    exact hstep (sg2DirD_iter_analyticOnNhd v a hf) hx


private lemma sg2Deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {g : ℂ → E} {w0 : ℂ} {x v : E}
    (hg0 : g w0 = x) (hf : DifferentiableAt ℂ f x) (hg : HasDerivAt g v w0) :
    deriv (fun w => f (g w)) w0 = fderiv ℂ f x v := by
  subst hg0
  exact (hf.hasFDerivAt.comp_hasDerivAt w0 hg).deriv


private lemma sg2DirD_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    sg2DirD v f x = deriv (fun w : ℂ => f (x + w • v)) 0 := by
  let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
  have hL : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have hM : HasDerivAt (fun w : ℂ => x + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add x).hasDerivAt
    have hMeq : (fun w : ℂ => x + M w) = fun w : ℂ => x + w • v := funext fun w => by simp [M]
    have hM1 : M 1 = v := by simp [M]
    rwa [hMeq, hM1] at hM
  exact (sg2Deriv_comp (by simp) hf hL).symm


private lemma sg2AnalyticAt_zpow (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => w ^ k) z := by
  cases k with
  | ofNat n =>
    have heq : (fun w : ℂ => w ^ (Int.ofNat n)) = fun w => w ^ n := funext fun w => zpow_natCast w n
    rw [heq]; exact analyticAt_id.pow n
  | negSucc n =>
    have heq : (fun w : ℂ => w ^ Int.negSucc n) = fun w => (w ^ (n + 1))⁻¹ :=
      funext fun w => zpow_negSucc w n
    rw [heq]
    exact (analyticAt_id.pow (n + 1)).inv (pow_ne_zero (n + 1) hz)


private lemma sg2Snd_zpow_analyticAt (k : ℤ) {qt : G1ModPt} (ht : qt.2 ≠ 0) :
    AnalyticAt ℂ (fun x : G1ModPt => x.2 ^ k) qt :=
  AnalyticAt.comp (g := fun w : ℂ => w ^ k) (f := Prod.snd) (sg2AnalyticAt_zpow k ht) analyticAt_snd


private def sg2BaseQCLM (i : Fin 2) : G1Q →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i


private def sg2CoordYCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)


private def sg2CoordPCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)


private lemma sg2ConeDom_isOpen {V : Set G1Q} (hV : IsOpen V) : IsOpen (g1ConeDom V) :=
  hV.prod isOpen_ne


private lemma sg2Tube_isOpen {V : Set G1Q} (hV : IsOpen V) {rZ rTheta : ℝ} :
    IsOpen (g1Tube V rZ rTheta) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage (sg2CoordPCLM 0).continuous
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := by
    have hcont : Continuous g1BaseQ := by
      rw [continuous_pi_iff]
      intro i; rcases sg2Fin2_cases i with rfl | rfl
      · exact (sg2CoordYCLM 1).continuous
      · exact (sg2CoordYCLM 2).continuous
    exact hV.preimage hcont
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt (sg2CoordYCLM 0).continuous.norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} :=
    (ContinuousOn.isOpen_inter_preimage
      ((sg2CoordPCLM 1).continuous.continuousOn.div (sg2CoordPCLM 0).continuous.continuousOn
        fun pt hpt => hpt).norm h1 isOpen_Iio)
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta} :=
    (ContinuousOn.isOpen_inter_preimage
      ((sg2CoordPCLM 2).continuous.continuousOn.div (sg2CoordPCLM 0).continuous.continuousOn
        fun pt hpt => hpt).norm h1 isOpen_Iio)
  have heq : g1Tube V rZ rTheta =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | g1BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩
       ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} ∩
        {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta})) := by
    ext pt; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, ⟨⟨h.1, h.2.2.2.1⟩, ⟨h.1, h.2.2.2.2⟩⟩⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2.1.2, h.2.2.2.2⟩⟩
  rw [heq]
  exact (h1.inter h2).inter (h3.inter (h4.inter h5))


private lemma sg2Tube_isConic {V : Set G1Q} {rZ rTheta : ℝ} :
    f1IsConic (g1Tube V rZ rTheta) := by
  intro pt hpt c hc
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2


private lemma sg2Embed_mem_tube {V : Set G1Q} {rZ rTheta : ℝ} (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {q : G1Q} (hq : q ∈ V) : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube V rZ rTheta := by
  refine ⟨by simp, ?_, by simpa using hrZ, by simpa using hrTheta, by simpa using hrTheta⟩
  have hqeq : g1BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by
    ext i; rcases sg2Fin2_cases i with rfl | rfl <;> simp [g1BaseQ]
  rwa [hqeq]


private lemma sg2B_ana_mono {V1 V2 : Set G1Q} (hV1 : IsOpen V1) (hsubV : V1 ⊆ V2)
    {rZ rTheta : ℝ} {B : F1ZSym} (hb : f1ZIsAnalytic 1 (g1Tube V2 rZ rTheta) B) :
    f1ZIsAnalytic 1 (g1Tube V1 rZ rTheta) B := by
  have hsub : g1Tube V1 rZ rTheta ⊆ g1Tube V2 rZ rTheta :=
    fun x hx => ⟨hx.1, hsubV hx.2.1, hx.2.2⟩
  exact ⟨fun deg hd q hq => hb.1 deg hd q (hsub hq), sg2Tube_isOpen hV1, sg2Tube_isConic,
    fun l => ⟨(hb.2.2.2.1 l).1.mono hsub, fun q hq c hc => (hb.2.2.2.1 l).2 q (hsub hq) c hc⟩,
    fun K hK hKU => hb.2.2.2.2 K hK (hKU.trans hsub)⟩


private lemma sg2B_skew_mono {V1 V2 : Set G1Q} (hV1 : IsOpen V1) (hsubV : V1 ⊆ V2)
    {rZ rTheta : ℝ} {B : F1ZSym} (hb : g2IsTangentSkewOp (g1Tube V2 rZ rTheta) B) :
    g2IsTangentSkewOp (g1Tube V1 rZ rTheta) B := by
  have hsub : g1Tube V1 rZ rTheta ⊆ g1Tube V2 rZ rTheta :=
    fun x hx => ⟨hx.1, hsubV hx.2.1, hx.2.2⟩
  exact ⟨sg2B_ana_mono hV1 hsubV hb.1,
    fun deg q hq => hb.2.1 deg q (hsub hq),
    fun q hq => hb.2.2 q ⟨hsub hq.1, hq.2⟩⟩


private lemma sg2HasDerivAt_fin2 {f : ℂ → G1Q} {d0 d1 x : ℂ}
    (h0 : HasDerivAt (fun w => f w 0) d0 x) (h1 : HasDerivAt (fun w => f w 1) d1 x) :
    HasDerivAt f ![d0, d1] x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f (ContinuousLinearMap.pi fun k =>
      ContinuousLinearMap.toSpanSingleton ℂ (![d0, d1] k)) x := by
    rw [hasFDerivAt_pi]
    intro k; rcases sg2Fin2_cases k with rfl | rfl
    · exact h0.hasFDerivAt
    · exact h1.hasFDerivAt
  convert hpi using 1
  apply ContinuousLinearMap.ext; intro w; funext k; simp


private lemma sg2FDeriv_one_eq_deriv {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x) :
    fderiv ℂ f x 1 = deriv f x := by
  rw [hf.hasDerivAt.hasFDerivAt.fderiv]; simp


private lemma sg2ModIterQ_congr {W : Set G1ModPt} (hW : IsOpen W) (β : Fin 2 → ℕ)
    {f g : G1ModPt → ℂ} (hfg : Set.EqOn f g W) :
    ∀ ⦃qt⦄, qt ∈ W → g1ModIterQ β f qt = g1ModIterQ β g qt := by
  intro qt hqt
  unfold g1ModIterQ
  exact sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW
    (fun x hx => sg2DirD_iter_congr (sg2DirQ 0) (β 0) hW hfg hx) hqt


private lemma sg2Deriv_star_integral {D : Set ℂ} (hDopen : IsOpen D)
    (hDstar : ∀ a ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D)
    {G : ℂ → ℂ} (hGA : AnalyticOnNhd ℂ G D) {a : ℂ} (ha : a ∈ D)
    (hIntFDeriv : T_holo_interval_integral_fderiv) :
    deriv (fun u : ℂ => ∫ s in (0 : ℝ)..1, u * G ((s : ℂ) * u)) a = G a := by
  let F : ℂ → ℝ → ℂ := fun u s => u * G ((s : ℂ) * u)
  -- Pick radius r2 > 0 such that ball a r2 ⊆ D and s * u ∈ D for all s ∈ [0,1] and u ∈ ball a r2
  obtain ⟨r, hrpos, _⟩ := Metric.isOpen_iff.mp hDopen a ha
  have hopen_pre : IsOpen {p : ℝ × ℂ | (p.1 : ℂ) * p.2 ∈ D} :=
    hDopen.preimage ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  obtain ⟨r1, hr1pos, hr1sub⟩ : ∃ r1 > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.ball a r1,
      (s : ℂ) * u ∈ D := by
    have hcov : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
        Metric.ball s δ ×ˢ Metric.ball a δ ⊆ {p : ℝ × ℂ | (p.1 : ℂ) * p.2 ∈ D} := by
      intro s hs
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hopen_pre (s, a) (hDstar a ha s hs)
      refine ⟨δ, hδpos, fun p hp => hδsub ?_⟩
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
      exact hp
    choose δ hδpos hδsub using hcov
    obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
      (fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then Metric.ball s (δ s h) else ∅)
      (fun s hs => by simp only [hs, ↓reduceDIte]; exact Metric.ball_mem_nhds s (hδpos s hs))
    have ht_ne : t.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      have := ht_cov h0
      simp [hempty] at this
    let r1 : ℝ := t.inf' ht_ne (fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then δ s h else 1)
    have hr1pos : 0 < r1 := by
      rw [Finset.lt_inf'_iff]
      intro s hs
      have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ht_sub s hs
      simp only [hsm, ↓reduceDIte]
      exact hδpos s hsm
    refine ⟨r1, hr1pos, fun s hs u hu => ?_⟩
    have hmem := ht_cov hs
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨s0, hs0t, hsball⟩
    have hs0m : s0 ∈ Set.Icc (0 : ℝ) 1 := ht_sub s0 hs0t
    simp only [hs0m, ↓reduceDIte] at hsball
    have hr1le : r1 ≤ δ s0 hs0m := by
      dsimp only [r1]
      have hle := Finset.inf'_le (f := fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then δ s h else 1) hs0t
      simp only [hs0m, ↓reduceDIte] at hle
      exact hle
    exact hδsub s0 hs0m (show (s, u) ∈ Metric.ball s0 (δ s0 hs0m) ×ˢ Metric.ball a (δ s0 hs0m) from
      ⟨hsball, Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hu) hr1le)⟩)
  let r2 := min r r1
  have hr2pos : 0 < r2 := lt_min hrpos hr1pos
  have hBallSub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.ball a r2, (s : ℂ) * u ∈ D :=
    fun s hs u hu => hr1sub s hs u (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _)))
  -- Use hIntFDeriv on U0 = Metric.ball a r2
  have hcont_F : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (Metric.ball a r2 ×ˢ Set.Icc 0 1) := by
    intro ⟨u, s⟩ ⟨hu, hs⟩
    have hGcont : ContinuousAt G ((s : ℂ) * u) := (hGA _ (hBallSub s hs u hu)).continuousAt
    have h1 : ContinuousAt (fun p : ℂ × ℝ => p.1 * G ((p.2 : ℂ) * p.1)) (u, s) :=
      continuousAt_fst.mul
        (ContinuousAt.comp (g := G) (f := fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) hGcont
          ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).mul continuousAt_fst))
    exact h1.continuousWithinAt
  have hdiff_F : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun u => F u s) (Metric.ball a r2) := by
    intro s hs u hu
    exact (analyticAt_id.mul ((hGA _ (hBallSub s hs u hu)).comp
      (analyticAt_const.mul analyticAt_id))).differentiableAt.differentiableWithinAt
  have hF_deriv_eq : ∀ u ∈ Metric.ball a r2, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      deriv (fun w => F w s) u = G ((s : ℂ) * u) + u * ((s : ℂ) * deriv G ((s : ℂ) * u)) := by
    intro u hu s hs
    have h1 : HasDerivAt (fun w : ℂ => (s : ℂ) * w) (s : ℂ) u := by
      simpa using (hasDerivAt_id u).const_mul (s : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => G ((s : ℂ) * w)) (deriv G ((s : ℂ) * u) * (s : ℂ)) u :=
      (hGA _ (hBallSub s hs u hu)).differentiableAt.hasDerivAt.comp u h1
    have h3 : HasDerivAt (fun w : ℂ => w * G ((s : ℂ) * w))
        (1 * G ((s : ℂ) * u) + u * (deriv G ((s : ℂ) * u) * (s : ℂ))) u :=
      (hasDerivAt_id u).mul h2
    rw [h3.deriv]; ring
  have hIntRes := hIntFDeriv ℂ (Metric.ball a r2) F 0 1 Metric.isOpen_ball (by norm_num) hcont_F hdiff_F
  have hderiv_int : deriv (fun u => ∫ s in (0 : ℝ)..1, F u s) a =
      ∫ s in (0 : ℝ)..1, deriv (fun w => F w s) a := by
    have hdiff_int : DifferentiableAt ℂ (fun u => ∫ s in (0 : ℝ)..1, F u s) a :=
      (hIntRes.1 a (Metric.mem_ball_self hr2pos)).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr2pos))
    rw [← sg2FDeriv_one_eq_deriv hdiff_int, hIntRes.2 a (Metric.mem_ball_self hr2pos) (1 : ℂ)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact sg2FDeriv_one_eq_deriv ((hdiff_F s hs a (Metric.mem_ball_self hr2pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr2pos)))
  rw [hderiv_int]
  -- Now apply 1D FTC in s to H(s) = s * G(s * a)
  let H : ℝ → ℂ := fun s => (s : ℂ) * G ((s : ℂ) * a)
  have hH_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H (deriv (fun w => F w s) a) s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [hF_deriv_eq a (Metric.mem_ball_self hr2pos) s hs]
    have hofR : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s :=
      Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun x : ℝ => (x : ℂ) * a) a s := by
      simpa using hofR.mul_const a
    have hG' : HasDerivAt (fun x : ℝ => G ((x : ℂ) * a)) (deriv G ((s : ℂ) * a) * a) s := by
      have hfd := (hGA _ (hDstar a ha s hs)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have hc := hfd.comp_hasDerivAt s hmul
      change HasDerivAt (fun x : ℝ => G ((x : ℂ) * a)) _ s at hc
      have hder : (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv G ((s : ℂ) * a)))) a =
          deriv G ((s : ℂ) * a) * a := by
        simp [mul_comm]
      rwa [hder] at hc
    have hprod := hofR.mul hG'
    convert hprod using 1
    ring
  have hint_d : IntervalIntegrable (fun s => deriv (fun w => F w s) a) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have heq : Set.EqOn (fun s : ℝ => deriv (fun w => F w s) a)
        (fun s : ℝ => G ((s : ℂ) * a) + a * ((s : ℂ) * deriv G ((s : ℂ) * a))) (Set.Icc 0 1) :=
      fun s hs => hF_deriv_eq a (Metric.mem_ball_self hr2pos) s hs
    refine ContinuousOn.congr ?_ heq
    intro s hs
    have hGana : AnalyticAt ℂ G ((s : ℂ) * a) := hGA _ (hDstar a ha s hs)
    have hmul : ContinuousAt (fun x : ℝ => (x : ℂ) * a) s :=
      Complex.continuous_ofReal.continuousAt.mul continuousAt_const
    exact ((ContinuousAt.comp (g := G) (f := fun x : ℝ => (x : ℂ) * a) hGana.continuousAt hmul).add
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.mul
        (ContinuousAt.comp (g := deriv G) (f := fun x : ℝ => (x : ℂ) * a) hGana.deriv.continuousAt hmul)))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint_d]
  simp [H]


private lemma sg2Eq_zero_of_deriv_zero_convex {D : Set ℂ} (_hDopen : IsOpen D) (hDconv : Convex ℝ D)
    {a0 : ℂ} (ha0 : a0 ∈ D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (h0 : f a0 = 0) (hd : ∀ a ∈ D, deriv f a = 0) :
    ∀ a ∈ D, f a = 0 := by
  intro a ha
  let γ : ℝ → ℂ := fun t => a0 + (t : ℂ) * (a - a0)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := by
    intro t ht
    have hcomb : γ t = (1 - t) • a0 + t • a := by
      simp only [γ, Complex.real_smul]; push_cast; ring
    rw [hcomb]
    exact hDconv ha0 ha (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hγd : HasDerivAt γ (a - a0) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * (a - a0)) (a - a0) t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const (a - a0)
      simpa [γ] using h1.const_add a0
    have hfd := ((hf _ (hγ_mem t ht)).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
    have hc := hfd.comp_hasDerivAt t hγd
    rw [hd (γ t) (hγ_mem t ht)] at hc
    simpa [Function.comp] using hc
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Function.comp_apply, γ, Complex.ofReal_one,
    one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero, h0, sub_zero] at hval
  exact hval.symm


private lemma sg2Nagumo_step_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (hv : ‖v‖ = 1) {W : Set E} (_hW : IsOpen W) {K : Set E}
    {δ : ℝ} (_hδ : 0 < δ)
    (hKsub : ∀ x ∈ K, ∀ y : E, ‖y - x‖ ≤ δ → y ∈ W)
    {f : E → ℂ} (hf : AnalyticOnNhd ℂ f W)
    {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hbound : ∀ ρ : ℝ, 0 ≤ ρ → ρ < δ → ∀ y : E, (∃ x ∈ K, ‖y - x‖ ≤ ρ) →
      ‖f y‖ ≤ C * (δ - ρ) ^ (-(p : ℤ))) :
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < δ → ∀ y : E, (∃ x ∈ K, ‖y - x‖ ≤ ρ) →
      ‖sg2DirD v f y‖ ≤ (2 * Real.exp 1) * C * ((p + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + 1 : ℕ) : ℤ)) := by
  intro ρ hρ0 hρlt y ⟨x, hxK, hyx⟩
  have hδρ : 0 < δ - ρ := sub_pos.mpr hρlt
  let ε : ℝ := (δ - ρ) / ((p + 2 : ℕ) : ℝ)
  have hp2pos : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) := by positivity
  have hεpos : 0 < ε := div_pos hδρ hp2pos
  have hρε : ρ + ε < δ := by
    have : ε < δ - ρ := by
      dsimp only [ε]
      rw [div_lt_iff₀ hp2pos]
      have h1 : (1 : ℝ) < ((p + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos p)
      nlinarith
    linarith
  have hδρε : δ - (ρ + ε) = (δ - ρ) * (((p + 1 : ℕ) : ℝ) / ((p + 2 : ℕ) : ℝ)) := by
    dsimp only [ε]
    have hne : ((p + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hp2pos
    push_cast
    field_simp [hne]
    ring
  let g : ℂ → ℂ := fun w => f (y + w • v)
  have hg_diff : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) ε) := by
    have hsub : Metric.closedBall (0 : ℂ) ε ⊆ {w : ℂ | y + w • v ∈ W} := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      refine hKsub x hxK (y + w • v) ?_
      calc ‖y + w • v - x‖ = ‖(y - x) + w • v‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ ρ + ε := by rw [hv, mul_one]; linarith
        _ ≤ δ := le_of_lt hρε
    have hAna : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) ε) := by
      intro w hw
      have hlin : AnalyticAt ℂ (fun z : ℂ => y + z • v) w :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact AnalyticAt.comp (g := f) (f := fun z : ℂ => y + z • v) (hf _ (hsub hw)) hlin
    exact ⟨fun w hw => (hAna w (Metric.ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt,
      fun w hw => (hAna w (Metric.closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt⟩
  have hM : ∀ w ∈ Metric.sphere (0 : ℂ) ε, ‖g w‖ ≤ C * (δ - (ρ + ε)) ^ (-(p : ℤ)) := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    refine hbound (ρ + ε) (by linarith) hρε (y + w • v) ⟨x, hxK, ?_⟩
    calc ‖y + w • v - x‖ = ‖(y - x) + w • v‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖w • v‖ := norm_add_le _ _
      _ = ‖y - x‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
      _ ≤ ρ + ε := by rw [hv, mul_one, hw]; linarith
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hεpos hg_diff hM
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hcauchy
  have hyW : y ∈ W := hKsub x hxK y (le_trans hyx (le_of_lt hρlt))
  rw [sg2DirD_eq_deriv v (hf y hyW).differentiableAt]
  have hratio : (((p + 2 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ p ≤ Real.exp 1 := by
    have hp1pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((p + 2 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) = 1 + 1 / ((p + 1 : ℕ) : ℝ) := by
      have hne : ((p + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hp1pos
      push_cast; field_simp [hne]; ring
    rw [hstep]
    calc (1 + 1 / ((p + 1 : ℕ) : ℝ)) ^ p
        ≤ (Real.exp (1 / ((p + 1 : ℕ) : ℝ))) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((p + 1 : ℕ) : ℝ))]) p
      _ = Real.exp ((p : ℝ) * (1 / ((p + 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ p).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_one hp1pos]
          exact_mod_cast Nat.le_succ p
  have hfactor : ε⁻¹ * (δ - (ρ + ε)) ^ (-(p : ℤ)) ≤
      (2 * Real.exp 1) * ((p + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + 1 : ℕ) : ℤ)) := by
    have hεinv : ε⁻¹ = ((p + 2 : ℕ) : ℝ) * (δ - ρ)⁻¹ := by
      dsimp only [ε]; rw [inv_div, div_eq_mul_inv]
    rw [hεinv, hδρε, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      mul_pow, div_pow, mul_inv, inv_div]
    have hp2le : ((p + 2 : ℕ) : ℝ) ≤ 2 * ((p + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hpow_succ : ((δ - ρ) ^ (p + 1))⁻¹ = (δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹ := by
      rw [pow_succ', mul_inv]
    rw [hpow_succ]
    have hnonneg : 0 ≤ (δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹ := by positivity
    calc ((p + 2 : ℕ) : ℝ) * (δ - ρ)⁻¹ * (((δ - ρ) ^ p)⁻¹ * (((p + 2 : ℕ) : ℝ) ^ p / ((p + 1 : ℕ) : ℝ) ^ p))
        = ((p + 2 : ℕ) : ℝ) * ((((p + 2 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ p) *
            ((δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹) := by rw [div_pow]; ring
      _ ≤ (2 * ((p + 1 : ℕ) : ℝ)) * Real.exp 1 * ((δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ hnonneg
          exact mul_le_mul hp2le hratio (by positivity) (by positivity)
      _ = (2 * Real.exp 1) * ((p + 1 : ℕ) : ℝ) * ((δ - ρ)⁻¹ * ((δ - ρ) ^ p)⁻¹) := by ring
  calc ‖deriv g 0‖
      ≤ C * (δ - (ρ + ε)) ^ (-(p : ℤ)) / ε := hcauchy
    _ = C * (ε⁻¹ * (δ - (ρ + ε)) ^ (-(p : ℤ))) := by rw [div_eq_mul_inv]; ring
    _ ≤ C * ((2 * Real.exp 1) * ((p + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + 1 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_left hfactor hC
    _ = (2 * Real.exp 1) * C * ((p + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((p + 1 : ℕ) : ℤ)) := by ring


private lemma sg2DirQ_norm (i : Fin 2) : ‖sg2DirQ i‖ = 1 := by
  simp only [sg2DirQ, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  rw [Pi.norm_single, norm_one]


private lemma sg2DirT_norm : ‖sg2DirT‖ = 1 := by
  simp [sg2DirT, Prod.norm_def]


private lemma sg2DirD_param_analyticOnNhd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {Ω : Set (P × E)} (hΩ : IsOpen Ω) {F : P × E → ℂ} (hF : AnalyticOnNhd ℂ F Ω) :
    AnalyticOnNhd ℂ (fun px : P × E => sg2DirD v (fun y => F (px.1, y)) px.2) Ω := by
  have heq : Set.EqOn (fun px : P × E => sg2DirD v (fun y => F (px.1, y)) px.2)
      (sg2DirD ((0 : P), v) F) Ω := by
    intro px hpx
    have hL : HasFDerivAt (fun y : E => (px.1, y))
        ((0 : E →L[ℂ] P).prod (ContinuousLinearMap.id ℂ E)) px.2 :=
      (hasFDerivAt_const px.1 px.2).prodMk (hasFDerivAt_id px.2)
    have hcomp : HasFDerivAt (fun y : E => F (px.1, y))
        ((fderiv ℂ F px).comp ((0 : E →L[ℂ] P).prod (ContinuousLinearMap.id ℂ E))) px.2 :=
      (hF px hpx).differentiableAt.hasFDerivAt.comp px.2 hL
    have hfd := congrArg (fun L : E →L[ℂ] ℂ => L v) hcomp.fderiv
    simpa [sg2DirD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using hfd
  intro px hpx
  exact (sg2DirD_analyticOnNhd ((0 : P), v) hF px hpx).congr
    (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hpx) fun y hy => (heq hy).symm)


private lemma sg2DirD_param_iter_analyticOnNhd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {Ω : Set (P × E)} (hΩ : IsOpen Ω) {F : P × E → ℂ} (hF : AnalyticOnNhd ℂ F Ω) :
    AnalyticOnNhd ℂ (fun px : P × E => (sg2DirD v)^[k] (fun y => F (px.1, y)) px.2) Ω := by
  induction k generalizing F with
  | zero => simpa using hF
  | succ k ih =>
    have h1 := sg2DirD_param_analyticOnNhd v hΩ hF
    have h2 := ih h1
    intro px hpx
    have heq : (fun qx : P × E => (sg2DirD v)^[k + 1] (fun y => F (qx.1, y)) qx.2) =
        fun qx : P × E => (sg2DirD v)^[k] (fun y => sg2DirD v (fun z => F (qx.1, z)) y) qx.2 := by
      ext qx; rw [Function.iterate_succ_apply]
    rw [heq]; exact h2 px hpx


private lemma sg2DirD_param_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {D : Set ℂ} {W : Set E} (hD : IsOpen D) (hW : IsOpen W)
    {F : ℂ × E → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ W)) (k : ℕ)
    {a : ℂ} {x : E} (ha : a ∈ D) (hx : x ∈ W) :
    deriv (fun u : ℂ => (sg2DirD v)^[k] (fun y => F (u, y)) x) a =
      (sg2DirD v)^[k] (fun y => deriv (fun u : ℂ => F (u, y)) a) x := by
  have hΩ : IsOpen (D ×ˢ W) := hD.prod hW
  have hdu : ∀ (G : ℂ × E → ℂ), AnalyticOnNhd ℂ G (D ×ˢ W) →
      Set.EqOn (fun p : ℂ × E => deriv (fun u => G (u, p.2)) p.1) (sg2DirD ((1 : ℂ), (0 : E)) G) (D ×ˢ W) := by
    intro G hG p hp
    have hL : HasDerivAt (fun u : ℂ => (u, p.2)) ((1 : ℂ), (0 : E)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hG p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hL).deriv
  have hdv : ∀ (m : ℕ) (G : ℂ × E → ℂ), AnalyticOnNhd ℂ G (D ×ˢ W) →
      Set.EqOn (fun p : ℂ × E => (sg2DirD v)^[m] (fun y => G (p.1, y)) p.2)
        ((sg2DirD ((0 : ℂ), v))^[m] G) (D ×ˢ W) := by
    intro m
    induction m with
    | zero => intro G _ p _; rfl
    | succ m ih =>
      intro G hG p hp
      have h1 : Set.EqOn (fun q : ℂ × E => sg2DirD v (fun y => G (q.1, y)) q.2)
          (sg2DirD ((0 : ℂ), v) G) (D ×ˢ W) := by
        intro q hq
        have hL : HasFDerivAt (fun y : E => (q.1, y))
            ((0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ E)) q.2 :=
          (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
        have hcomp : HasFDerivAt (fun y : E => G (q.1, y))
            ((fderiv ℂ G q).comp ((0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ E))) q.2 :=
          (hG q hq).differentiableAt.hasFDerivAt.comp q.2 hL
        simpa [sg2DirD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
          congrArg (fun L : E →L[ℂ] ℂ => L v) hcomp.fderiv
      have h1_ana : AnalyticOnNhd ℂ (fun q : ℂ × E => sg2DirD v (fun y => G (q.1, y)) q.2) (D ×ˢ W) :=
        sg2DirD_param_analyticOnNhd v hΩ hG
      dsimp only
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact (ih _ h1_ana hp).trans (sg2DirD_iter_congr ((0 : ℂ), v) m hΩ h1 hp)
  have hax : (a, x) ∈ D ×ˢ W := ⟨ha, hx⟩
  have hLHS : deriv (fun u : ℂ => (sg2DirD v)^[k] (fun y => F (u, y)) x) a =
      sg2DirD ((1 : ℂ), (0 : E)) ((sg2DirD ((0 : ℂ), v))^[k] F) (a, x) := by
    have hA := sg2DirD_param_iter_analyticOnNhd v k hΩ hF
    have hdu_ax := hdu _ hA hax
    dsimp only at hdu_ax
    rw [hdu_ax]
    exact sg2DirD_congr ((1 : ℂ), (0 : E)) hΩ (hdv k F hF) hax
  have hRHS : (sg2DirD v)^[k] (fun y => deriv (fun u : ℂ => F (u, y)) a) x =
      ((sg2DirD ((0 : ℂ), v))^[k] (sg2DirD ((1 : ℂ), (0 : E)) F)) (a, x) := by
    have hA : AnalyticOnNhd ℂ (fun p : ℂ × E => deriv (fun u => F (u, p.2)) p.1) (D ×ˢ W) := by
      intro p hp
      exact (sg2DirD_analyticOnNhd ((1 : ℂ), (0 : E)) hF p hp).congr
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) fun q hq => (hdu F hF hq).symm)
    have hdv_ax := hdv k _ hA hax
    dsimp only at hdv_ax
    rw [hdv_ax]
    exact sg2DirD_iter_congr ((0 : ℂ), v) k hΩ (hdu F hF) hax
  rw [hLHS, hRHS]
  have hcomm := sg2DirD_iter_comm ((1 : ℂ), (0 : E)) ((0 : ℂ), v) 1 k hΩ hF (show (a, x) ∈ D ×ˢ W from ⟨ha, hx⟩)
  simpa only [Function.iterate_one] using hcomm


private lemma sg2HigherDropOp_congr {W : Set G1ModPt} (hW : IsOpen W)
    (B : F1ZSym) (Δ : ℕ) {g₁ g₂ : G1ModPt → ℂ} (hfg : Set.EqOn g₁ g₂ W) :
    Set.EqOn (g2HigherDropOp B Δ g₁) (g2HigherDropOp B Δ g₂) W := by
  intro qt hqt
  unfold g2HigherDropOp
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun b0 _ => ?_
  dsimp only
  congr 1
  have hWeyl_congr : ∀ k : ℕ, ∀ {u v : G1ModPt → ℂ}, Set.EqOn u v W →
      Set.EqOn (g1WeylZ^[k] u) (g1WeylZ^[k] v) W := by
    intro k
    induction k with
    | zero => intro u v huv; exact huv
    | succ k ih =>
      intro u v huv x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hd : g1ModDt (g1WeylZ^[k] u) x = g1ModDt (g1WeylZ^[k] v) x :=
        sg2DirD_congr sg2DirT hW (ih huv) hx
      change -g1ModDt (g1WeylZ^[k] u) x + 1 / (2 * x.2) * (g1WeylZ^[k] u x) =
        -g1ModDt (g1WeylZ^[k] v) x + 1 / (2 * x.2) * (g1WeylZ^[k] v x)
      rw [hd, ih huv hx]
  exact hWeyl_congr h (fun x hx => by
    rw [sg2ModIterQ_congr hW ![b0, Δ + 1 - l - h - b0] hfg hx]) hqt


private lemma sg2HigherDropOp_zero (B : F1ZSym) (Δ : ℕ) (qt : G1ModPt) :
    g2HigherDropOp B Δ (fun _ => 0) qt = 0 := by
  unfold g2HigherDropOp
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
    Finset.sum_eq_zero fun b0 _ => ?_
  have hQ0 : g1ModIterQ ![b0, Δ + 1 - l - h - b0] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
    unfold g1ModIterQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2ModDq_eq]
    have hiter0 : ∀ (v : G1ModPt) (k : ℕ), (sg2DirD v)^[k] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
      intro v k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        funext x; simp [sg2DirD]
    rw [hiter0, hiter0]
  have hW0 : ∀ k : ℕ, g1WeylZ^[k] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x; simp [g1WeylZ, g1ModDt]
  dsimp only
  have hmul0 : (fun x : G1ModPt => x.2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) *
      g1ModIterQ ![b0, Δ + 1 - l - h - b0] (fun _ => 0) x) = fun _ => 0 := by
    rw [hQ0]; funext x; simp
  rw [hmul0, hW0 h, mul_zero]


private lemma sg2Pull_deriv
    {D_a : Set ℂ} {V_1 V_2 V_B : Set G1Q}
    (_hDa : IsOpen D_a) (_hV1 : IsOpen V_1) (_hV2 : IsOpen V_2)
    {B : ℂ → F1ZSym} {χ : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hV1V2 : V_1 ⊆ V_2) (hV2VB : V_2 ⊆ V_B)
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χ aq.1 aq.2 i) (D_a ×ˢ V_B))
    (hlamA : AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => lam aq.1 aq.2) (D_a ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => J aq.1 aq.2) (D_a ×ˢ V_B))
    (hχ_mem : ∀ a ∈ D_a, ∀ q ∈ V_1, χ a q ∈ V_2)
    (hlam0 : ∀ a ∈ D_a, ∀ q ∈ V_B, lam a q ≠ 0)
    (hODE : ∀ a ∈ D_a, ∀ q ∈ V_B,
      (∀ k : Fin 2,
        deriv (fun u => χ u q k) a =
          g2CoeffV (B a) 0 q * fderiv ℂ (fun x => χ a x k) q (Pi.single 0 1) +
          g2CoeffV (B a) 1 q * fderiv ℂ (fun x => χ a x k) q (Pi.single 1 1)) ∧
      deriv (fun u => lam u q) a =
        g2CoeffV (B a) 0 q * fderiv ℂ (lam a) q (Pi.single 0 1) +
        g2CoeffV (B a) 1 q * fderiv ℂ (lam a) q (Pi.single 1 1) -
        g2CoeffB (B a) q * lam a q ∧
      deriv (fun u => J u q) a =
        g2CoeffV (B a) 0 q * fderiv ℂ (J a) q (Pi.single 0 1) +
        g2CoeffV (B a) 1 q * fderiv ℂ (J a) q (Pi.single 1 1) +
        (1 / 2 : ℂ) * g2DivV (B a) q * J a q)
    {g : ℂ → G1ModPt → ℂ}
    (hgA : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => g p.1 p.2) (D_a ×ˢ g1ConeDom V_2))
    {a : ℂ} (ha : a ∈ D_a) {qt : G1ModPt} (hqt : qt ∈ g1ConeDom V_1) :
    deriv (fun u => g2HalfFormPull (χ u) (lam u) (J u) (g u) qt) a =
      g2LeadingL0 (B a) (g2HalfFormPull (χ a) (lam a) (J a) (g a)) qt +
        g2HalfFormPull (χ a) (lam a) (J a) (fun w => deriv (fun u => g u w) a) qt := by
  let q := qt.1
  let t := qt.2
  have hqVB : q ∈ V_B := hV2VB (hV1V2 hqt.1)
  have hΨ_mem : (χ a q, lam a q * t) ∈ g1ConeDom V_2 :=
    ⟨hχ_mem a ha q hqt.1, mul_ne_zero (hlam0 a ha q hqVB) hqt.2⟩
  let Ψ : ℂ × G1ModPt → ℂ × G1ModPt := fun p => (p.1, (χ p.1 p.2.1, lam p.1 p.2.1 * p.2.2))
  have hΨ_ana : AnalyticAt ℂ Ψ (a, qt) := by
    refine analyticAt_fst.prod ?_
    refine (AnalyticAt.pi fun k => ?_).prod ?_
    · exact AnalyticAt.comp (g := fun aq : ℂ × G1Q => χ aq.1 aq.2 k)
        (f := fun p : ℂ × G1ModPt => (p.1, p.2.1))
        (hχA k (a, q) ⟨ha, hqVB⟩) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
    · exact (AnalyticAt.comp (g := fun aq : ℂ × G1Q => lam aq.1 aq.2)
        (f := fun p : ℂ × G1ModPt => (p.1, p.2.1))
        (hlamA (a, q) ⟨ha, hqVB⟩) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).mul
        (analyticAt_snd.comp analyticAt_snd)
  have hG_ana : AnalyticAt ℂ (fun p : ℂ × G1ModPt => g p.1 p.2) (Ψ (a, qt)) :=
    hgA (a, (χ a q, lam a q * t)) ⟨ha, hΨ_mem⟩
  -- Basis decomposition of fderiv ℂ (fun p => g p.1 p.2) at (a, Ψ_pt)
  let L := fderiv ℂ (fun p : ℂ × G1ModPt => g p.1 p.2) (a, (χ a q, lam a q * t))
  have hL_apply : ∀ (du : ℂ) (dq0 dq1 dt : ℂ),
      L (du, (![dq0, dq1], dt)) =
        du * deriv (fun u => g u (χ a q, lam a q * t)) a +
        dq0 * g1ModDq 0 (g a) (χ a q, lam a q * t) +
        dq1 * g1ModDq 1 (g a) (χ a q, lam a q * t) +
        dt * g1ModDt (g a) (χ a q, lam a q * t) := by
    intro du dq0 dq1 dt
    have hv_eq : ((du, (![dq0, dq1], dt)) : ℂ × G1ModPt) =
        du • ((1 : ℂ), (0 : G1ModPt)) + dq0 • ((0 : ℂ), sg2DirQ 0) +
        dq1 • ((0 : ℂ), sg2DirQ 1) + dt • ((0 : ℂ), sg2DirT) := by
      ext
      · simp [sg2DirQ, sg2DirT]
      · rename_i i; rcases sg2Fin2_cases i with rfl | rfl <;> simp [sg2DirQ, sg2DirT]
      · simp [sg2DirQ, sg2DirT]
    rw [hv_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    have hdu : L ((1 : ℂ), (0 : G1ModPt)) = deriv (fun u => g u (χ a q, lam a q * t)) a := by
      have h1 : HasDerivAt (fun u : ℂ => (u, (χ a q, lam a q * t))) ((1 : ℂ), (0 : G1ModPt)) a :=
        (hasDerivAt_id a).prodMk (hasDerivAt_const a _)
      exact (hG_ana.differentiableAt.hasFDerivAt.comp_hasDerivAt a h1).deriv.symm
    have hdq : ∀ i : Fin 2, L ((0 : ℂ), sg2DirQ i) = g1ModDq i (g a) (χ a q, lam a q * t) := by
      intro i
      have h1 : HasFDerivAt (fun w : G1ModPt => (a, w))
          ((0 : G1ModPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ G1ModPt)) (χ a q, lam a q * t) :=
        (hasFDerivAt_const a _).prodMk (hasFDerivAt_id _)
      have hc : HasFDerivAt (g a)
          (L.comp ((0 : G1ModPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ G1ModPt))) (χ a q, lam a q * t) :=
        hG_ana.differentiableAt.hasFDerivAt.comp (χ a q, lam a q * t) h1
      simpa [L, g1ModDq, sg2DirQ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
        (congrArg (fun M : G1ModPt →L[ℂ] ℂ => M (sg2DirQ i)) hc.fderiv).symm
    have hdt : L ((0 : ℂ), sg2DirT) = g1ModDt (g a) (χ a q, lam a q * t) := by
      have h1 : HasFDerivAt (fun w : G1ModPt => (a, w))
          ((0 : G1ModPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ G1ModPt)) (χ a q, lam a q * t) :=
        (hasFDerivAt_const a _).prodMk (hasFDerivAt_id _)
      have hc : HasFDerivAt (g a)
          (L.comp ((0 : G1ModPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ G1ModPt))) (χ a q, lam a q * t) :=
        hG_ana.differentiableAt.hasFDerivAt.comp (χ a q, lam a q * t) h1
      simpa [L, g1ModDt, sg2DirT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
        (congrArg (fun M : G1ModPt →L[ℂ] ℂ => M sg2DirT) hc.fderiv).symm
    rw [hdu, hdq 0, hdq 1, hdt]
  -- Compute ∂_u, ∂_{q_0}, ∂_{q_1}, ∂_t of H(u, w) = J u w.1 * g u (χ u w.1, lam u w.1 * w.2)!
  have hχ_du : ∀ k : Fin 2, HasDerivAt (fun u => χ u q k) (deriv (fun u => χ u q k) a) a := fun k =>
    (AnalyticAt.comp (g := fun aq : ℂ × G1Q => χ aq.1 aq.2 k) (f := fun u : ℂ => (u, q))
      (hχA k (a, q) ⟨ha, hqVB⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hlam_du : HasDerivAt (fun u => lam u q) (deriv (fun u => lam u q) a) a :=
    (AnalyticAt.comp (g := fun aq : ℂ × G1Q => lam aq.1 aq.2) (f := fun u : ℂ => (u, q))
      (hlamA (a, q) ⟨ha, hqVB⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hJ_du : HasDerivAt (fun u => J u q) (deriv (fun u => J u q) a) a :=
    (AnalyticAt.comp (g := fun aq : ℂ × G1Q => J aq.1 aq.2) (f := fun u : ℂ => (u, q))
      (hJA (a, q) ⟨ha, hqVB⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hΨ_du : HasDerivAt (fun u => Ψ (u, qt))
      ((1 : ℂ), (![deriv (fun u => χ u q 0) a, deriv (fun u => χ u q 1) a], deriv (fun u => lam u q) a * t)) a :=
    (hasDerivAt_id a).prodMk ((sg2HasDerivAt_fin2 (hχ_du 0) (hχ_du 1)).prodMk (hlam_du.mul_const t))
  have hLHS : deriv (fun u => g2HalfFormPull (χ u) (lam u) (J u) (g u) qt) a =
      deriv (fun u => J u q) a * g a (χ a q, lam a q * t) +
        J a q * L ((1 : ℂ), (![deriv (fun u => χ u q 0) a, deriv (fun u => χ u q 1) a],
          deriv (fun u => lam u q) a * t)) := by
    have hcomp := hG_ana.differentiableAt.hasFDerivAt.comp_hasDerivAt a hΨ_du
    exact (hJ_du.mul hcomp).deriv
  have hUana : AnalyticAt ℂ (g2HalfFormPull (χ a) (lam a) (J a) (g a)) qt := by
    have hJat := AnalyticAt.comp (g := fun aq : ℂ × G1Q => J aq.1 aq.2)
      (f := fun w : G1ModPt => (a, w.1)) (hJA (a, q) ⟨ha, hqVB⟩) (analyticAt_const.prod analyticAt_fst)
    have hΨat : AnalyticAt ℂ (fun w : G1ModPt => Ψ (a, w)) qt :=
      AnalyticAt.comp (g := Ψ) (f := fun w : G1ModPt => (a, w)) hΨ_ana (analyticAt_const.prod analyticAt_id)
    exact hJat.mul (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => g p.1 p.2)
      (f := fun w : G1ModPt => Ψ (a, w)) hG_ana hΨat)
  have hDq : ∀ i : Fin 2, g1ModDq i (g2HalfFormPull (χ a) (lam a) (J a) (g a)) qt =
      fderiv ℂ (J a) q (Pi.single i 1) * g a (χ a q, lam a q * t) +
        J a q * L ((0 : ℂ), (![fderiv ℂ (fun x => χ a x 0) q (Pi.single i 1),
          fderiv ℂ (fun x => χ a x 1) q (Pi.single i 1)],
          fderiv ℂ (lam a) q (Pi.single i 1) * t)) := by
    intro i
    have hlin : HasDerivAt (fun w : ℂ => q + w • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i 1 : G1Q)).const_add q
    have hJ_ana : AnalyticAt ℂ (J a) q :=
      AnalyticAt.comp (g := fun aq : ℂ × G1Q => J aq.1 aq.2) (f := fun x : G1Q => (a, x))
        (hJA (a, q) ⟨ha, hqVB⟩) (analyticAt_const.prod analyticAt_id)
    have hJi : HasDerivAt (fun w : ℂ => J a (q + w • Pi.single i 1))
        (fderiv ℂ (J a) q (Pi.single i 1)) 0 := by
      have hfd : HasFDerivAt (J a) (fderiv ℂ (J a) q) (q + (0 : ℂ) • Pi.single i 1) := by
        simpa using hJ_ana.differentiableAt.hasFDerivAt
      exact hfd.comp_hasDerivAt (0 : ℂ) hlin
    have hχi : ∀ k : Fin 2, HasDerivAt (fun w : ℂ => χ a (q + w • Pi.single i 1) k)
        (fderiv ℂ (fun x => χ a x k) q (Pi.single i 1)) 0 := fun k => by
      have hχ_ana : AnalyticAt ℂ (fun x => χ a x k) q :=
        AnalyticAt.comp (g := fun aq : ℂ × G1Q => χ aq.1 aq.2 k) (f := fun x : G1Q => (a, x))
          (hχA k (a, q) ⟨ha, hqVB⟩) (analyticAt_const.prod analyticAt_id)
      have hfd : HasFDerivAt (fun x => χ a x k) (fderiv ℂ (fun x => χ a x k) q) (q + (0 : ℂ) • Pi.single i 1) := by
        simpa using hχ_ana.differentiableAt.hasFDerivAt
      exact hfd.comp_hasDerivAt (0 : ℂ) hlin
    have hlami : HasDerivAt (fun w : ℂ => lam a (q + w • Pi.single i 1))
        (fderiv ℂ (lam a) q (Pi.single i 1)) 0 := by
      have hlam_ana : AnalyticAt ℂ (lam a) q :=
        AnalyticAt.comp (g := fun aq : ℂ × G1Q => lam aq.1 aq.2) (f := fun x : G1Q => (a, x))
          (hlamA (a, q) ⟨ha, hqVB⟩) (analyticAt_const.prod analyticAt_id)
      have hfd : HasFDerivAt (lam a) (fderiv ℂ (lam a) q) (q + (0 : ℂ) • Pi.single i 1) := by
        simpa using hlam_ana.differentiableAt.hasFDerivAt
      exact hfd.comp_hasDerivAt (0 : ℂ) hlin
    have hΨi : HasDerivAt (fun w : ℂ => Ψ (a, qt + w • sg2DirQ i))
        ((0 : ℂ), (![fderiv ℂ (fun x => χ a x 0) q (Pi.single i 1),
          fderiv ℂ (fun x => χ a x 1) q (Pi.single i 1)],
          fderiv ℂ (lam a) q (Pi.single i 1) * t)) 0 := by
      have hfun : (fun w : ℂ => Ψ (a, qt + w • sg2DirQ i)) =
          fun w : ℂ => (a, (χ a (q + w • Pi.single i 1), lam a (q + w • Pi.single i 1) * t)) := by
        funext w; simp [Ψ, sg2DirQ, q, t]
      rw [hfun]
      exact (hasDerivAt_const (0 : ℂ) a).prodMk
        ((sg2HasDerivAt_fin2 (hχi 0) (hχi 1)).prodMk (hlami.mul_const t))
    have hG_at : HasFDerivAt (fun p : ℂ × G1ModPt => g p.1 p.2) L (Ψ (a, qt + (0 : ℂ) • sg2DirQ i)) := by
      simpa [Ψ] using hG_ana.differentiableAt.hasFDerivAt
    have hcomp := hG_at.comp_hasDerivAt (0 : ℂ) hΨi
    rw [sg2ModDq_eq, sg2DirD_eq_deriv (sg2DirQ i) hUana.differentiableAt]
    have hprod : HasDerivAt
        (fun w : ℂ => J a (q + w • Pi.single i 1) * g (Ψ (a, qt + w • sg2DirQ i)).1 (Ψ (a, qt + w • sg2DirQ i)).2)
        (fderiv ℂ (J a) q (Pi.single i 1) * g (Ψ (a, qt + (0 : ℂ) • sg2DirQ i)).1 (Ψ (a, qt + (0 : ℂ) • sg2DirQ i)).2 +
          J a (q + (0 : ℂ) • Pi.single i 1) * L ((0 : ℂ), (![fderiv ℂ (fun x => χ a x 0) q (Pi.single i 1),
            fderiv ℂ (fun x => χ a x 1) q (Pi.single i 1)],
            fderiv ℂ (lam a) q (Pi.single i 1) * t))) (0 : ℂ) := hJi.mul hcomp
    have hfn : (fun w : ℂ => g2HalfFormPull (χ a) (lam a) (J a) (g a) (qt + w • sg2DirQ i)) =
        fun w => J a (q + w • Pi.single i 1) * g (Ψ (a, qt + w • sg2DirQ i)).1 (Ψ (a, qt + w • sg2DirQ i)).2 := by
      funext w; simp [g2HalfFormPull, Ψ, sg2DirQ, q]
    rw [hfn, hprod.deriv]
    simp [Ψ, q, t]
  have hDt : g1ModDt (g2HalfFormPull (χ a) (lam a) (J a) (g a)) qt =
      J a q * (lam a q * g1ModDt (g a) (χ a q, lam a q * t)) := by
    have hΨt : HasDerivAt (fun w : ℂ => Ψ (a, qt + w • sg2DirT))
        ((0 : ℂ), (![0, 0], lam a q)) 0 := by
      have hfun : (fun w : ℂ => Ψ (a, qt + w • sg2DirT)) =
          fun w : ℂ => (a, (χ a q, lam a q * (t + w))) := by
        funext w; simp [Ψ, sg2DirT, q, t]
      rw [hfun]
      have hconstQ : HasDerivAt (fun _ : ℂ => χ a q) ![0, 0] (0 : ℂ) :=
        sg2HasDerivAt_fin2 (hasDerivAt_const (0 : ℂ) (χ a q 0)) (hasDerivAt_const (0 : ℂ) (χ a q 1))
      have hlinT : HasDerivAt (fun w : ℂ => lam a q * (t + w)) (lam a q) (0 : ℂ) := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_add t).const_mul (lam a q)
      exact (hasDerivAt_const (0 : ℂ) a).prodMk (hconstQ.prodMk hlinT)
    have hG_at : HasFDerivAt (fun p : ℂ × G1ModPt => g p.1 p.2) L (Ψ (a, qt + (0 : ℂ) • sg2DirT)) := by
      simpa [Ψ] using hG_ana.differentiableAt.hasFDerivAt
    have hcomp0 := hG_at.comp_hasDerivAt (0 : ℂ) hΨt
    change HasDerivAt (fun w : ℂ => g (Ψ (a, qt + w • sg2DirT)).1 (Ψ (a, qt + w • sg2DirT)).2)
      (L ((0 : ℂ), (![0, 0], lam a q))) (0 : ℂ) at hcomp0
    have hcomp := hcomp0.const_mul (J a q)
    rw [sg2ModDt_eq, sg2DirD_eq_deriv sg2DirT hUana.differentiableAt]
    have hfn : (fun w : ℂ => g2HalfFormPull (χ a) (lam a) (J a) (g a) (qt + w • sg2DirT)) =
        fun w => J a q * g (Ψ (a, qt + w • sg2DirT)).1 (Ψ (a, qt + w • sg2DirT)).2 := by
      funext w; simp [g2HalfFormPull, Ψ, sg2DirT, q]
    rw [hfn, hcomp.deriv, hL_apply, sg2ModDt_eq]
    ring
  obtain ⟨hODE_χ, hODE_lam, hODE_J⟩ := hODE a ha q hqVB
  rw [hLHS, hL_apply]
  unfold g2LeadingL0
  rw [hDq 0, hDq 1, hDt, hL_apply, hL_apply, hODE_χ 0, hODE_χ 1, hODE_lam, hODE_J]
  unfold g2HalfFormPull
  dsimp only [q, t]
  ring


private lemma sg2Transport_coeff_ana
    {D_a : Set ℂ} {V_B : Set G1Q} {rZ rTheta : ℝ}
    (hDa : IsOpen D_a) (hVB : IsOpen V_B)
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : ℂ → F1ZSym}
    (hBA0 : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => B p.1 1 p.2.1 p.2.2) (D_a ×ˢ g1Tube V_B rZ rTheta)) :
    (∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => g2CoeffV (B aq.1) i aq.2) (D_a ×ˢ V_B)) ∧
    AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => g2CoeffB (B aq.1) aq.2) (D_a ×ˢ V_B) ∧
    AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => g2DivV (B aq.1) aq.2) (D_a ×ˢ V_B) := by
  have hUB : IsOpen (g1Tube V_B rZ rTheta) := sg2Tube_isOpen hVB
  have hcoeffV_ana : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun aq : ℂ × G1Q => g2CoeffV (B aq.1) i aq.2) (D_a ×ˢ V_B) := by
    intro i ⟨a, q⟩ ⟨ha, hq⟩
    have hD1 := sg2DirD_param_analyticOnNhd (sg2DirP i.succ) (hDa.prod hUB) hBA0
    have hemb : AnalyticAt ℂ (fun aq : ℂ × G1Q => (aq.1, ((![0, aq.2 0, aq.2 1], ![1, 0, 0]) : F1PhasePt))) (a, q) := by
      refine analyticAt_fst.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
      fin_cases j
      · change AnalyticAt ℂ (fun _ : ℂ × G1Q => (0 : ℂ)) (a, q); exact analyticAt_const
      · change AnalyticAt ℂ (fun aq : ℂ × G1Q => sg2BaseQCLM 0 aq.2) (a, q)
        exact ((sg2BaseQCLM 0).analyticAt q).comp analyticAt_snd
      · change AnalyticAt ℂ (fun aq : ℂ × G1Q => sg2BaseQCLM 1 aq.2) (a, q)
        exact ((sg2BaseQCLM 1).analyticAt q).comp analyticAt_snd
    have hfn : (fun aq : ℂ × G1Q => g2CoeffV (B aq.1) i aq.2) =
        fun aq => sg2DirD (sg2DirP i.succ) (fun x : F1PhasePt => B aq.1 1 x.1 x.2)
          (![0, aq.2 0, aq.2 1], ![1, 0, 0]) := funext fun aq => by
      unfold g2CoeffV g1SymTaylorCoeff f1ZPiece
      rcases sg2Fin2_cases i with rfl | rfl <;> simp [sg2DP_eq]
    rw [hfn]
    exact AnalyticAt.comp
      (g := fun p : ℂ × F1PhasePt => sg2DirD (sg2DirP i.succ) (fun x : F1PhasePt => B p.1 1 x.1 x.2) p.2)
      (f := fun aq : ℂ × G1Q => (aq.1, ((![0, aq.2 0, aq.2 1], ![1, 0, 0]) : F1PhasePt)))
      (hD1 _ ⟨ha, sg2Embed_mem_tube hrZ hrTheta hq⟩) hemb
  have hcoeffB_ana : AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => g2CoeffB (B aq.1) aq.2) (D_a ×ˢ V_B) := by
    intro ⟨a, q⟩ ⟨ha, hq⟩
    have hD1 := sg2DirD_param_analyticOnNhd (sg2DirY 0) (hDa.prod hUB) hBA0
    have hemb : AnalyticAt ℂ (fun aq : ℂ × G1Q => (aq.1, ((![0, aq.2 0, aq.2 1], ![1, 0, 0]) : F1PhasePt))) (a, q) := by
      refine analyticAt_fst.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
      fin_cases j
      · change AnalyticAt ℂ (fun _ : ℂ × G1Q => (0 : ℂ)) (a, q); exact analyticAt_const
      · change AnalyticAt ℂ (fun aq : ℂ × G1Q => sg2BaseQCLM 0 aq.2) (a, q)
        exact ((sg2BaseQCLM 0).analyticAt q).comp analyticAt_snd
      · change AnalyticAt ℂ (fun aq : ℂ × G1Q => sg2BaseQCLM 1 aq.2) (a, q)
        exact ((sg2BaseQCLM 1).analyticAt q).comp analyticAt_snd
    have hfn : (fun aq : ℂ × G1Q => g2CoeffB (B aq.1) aq.2) =
        fun aq => sg2DirD (sg2DirY 0) (fun x : F1PhasePt => B aq.1 1 x.1 x.2)
          (![0, aq.2 0, aq.2 1], ![1, 0, 0]) := funext fun aq => by
      unfold g2CoeffB g1SymTaylorCoeff f1ZPiece; simp [sg2DY_eq]
    rw [hfn]
    exact AnalyticAt.comp
      (g := fun p : ℂ × F1PhasePt => sg2DirD (sg2DirY 0) (fun x : F1PhasePt => B p.1 1 x.1 x.2) p.2)
      (f := fun aq : ℂ × G1Q => (aq.1, ((![0, aq.2 0, aq.2 1], ![1, 0, 0]) : F1PhasePt)))
      (hD1 _ ⟨ha, sg2Embed_mem_tube hrZ hrTheta hq⟩) hemb
  have hdivV_ana : AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => g2DivV (B aq.1) aq.2) (D_a ×ˢ V_B) := by
    have hDi : ∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun aq : ℂ × G1Q => g1ModDq i (fun qt => g2CoeffV (B aq.1) i qt.1) (aq.2, 1)) (D_a ×ˢ V_B) := by
      intro i
      have hLift : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => g2CoeffV (B p.1) i p.2.1) (D_a ×ˢ (V_B ×ˢ Set.univ)) :=
        fun p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => g2CoeffV (B aq.1) i aq.2)
          (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
          (hcoeffV_ana i (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
      have hD := sg2DirD_param_analyticOnNhd (sg2DirQ i) (hDa.prod (hVB.prod isOpen_univ)) hLift
      intro ⟨a, q⟩ ⟨ha, hq⟩
      have hD' : AnalyticAt ℂ (fun p : ℂ × G1ModPt => sg2DirD (sg2DirQ i) (fun qt => g2CoeffV (B p.1) i qt.1) p.2) (a, (q, 1)) :=
        hD (a, (q, 1)) ⟨ha, hq, trivial⟩
      have hmap : AnalyticAt ℂ (fun aq : ℂ × G1Q => (aq.1, (aq.2, (1 : ℂ)))) (a, q) :=
        analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
      have hcomp : AnalyticAt ℂ (fun aq : ℂ × G1Q =>
          sg2DirD (sg2DirQ i) (fun qt => g2CoeffV (B aq.1) i qt.1) (aq.2, (1 : ℂ))) (a, q) :=
        AnalyticAt.comp
          (g := fun p : ℂ × G1ModPt => sg2DirD (sg2DirQ i) (fun qt => g2CoeffV (B p.1) i qt.1) p.2)
          (f := fun aq : ℂ × G1Q => (aq.1, (aq.2, (1 : ℂ)))) hD' hmap
      simpa only [sg2ModDq_eq] using hcomp
    intro aq haq
    exact (hDi 0 aq haq).add (hDi 1 aq haq)
  exact ⟨hcoeffV_ana, hcoeffB_ana, hdivV_ana⟩

private lemma sg2Transport_nagumo_ind
    {D_a : Set ℂ} {V_1 : Set G1Q} {B : ℂ → F1ZSym} {H : ℂ → G1ModPt → ℂ}
    {r_a δ C_0 C_L : ℝ} {N : ℕ} {y_0 : G1ModPt}
    (hW1 : IsOpen (g1ConeDom V_1)) (hδ : 0 < δ) (hδle1 : δ ≤ 1)
    (hBall_a : Metric.closedBall (0 : ℂ) r_a ⊆ D_a)
    (hδ_W1 : Metric.closedBall y_0 δ ⊆ g1ConeDom V_1)
    (hHx : ∀ a ∈ D_a, AnalyticOnNhd ℂ (H a) (g1ConeDom V_1))
    (hH_bd0 : ∀ u ∈ Metric.closedBall (0 : ℂ) r_a, ∀ y ∈ Metric.closedBall y_0 δ, ‖H u y‖ ≤ (N : ℝ))
    (hC0_1 : 1 ≤ C_0) (hCL_eq : C_L = C_0 * (3 * (2 * Real.exp 1) + 1)) (hCL_pos : 0 < C_L)
    (hC0_v0 : ∀ p ∈ Metric.closedBall (0 : ℂ) r_a ×ˢ Metric.closedBall y_0 δ, ‖g2CoeffV (B p.1) 0 p.2.1‖ ≤ C_0)
    (hC0_v1 : ∀ p ∈ Metric.closedBall (0 : ℂ) r_a ×ˢ Metric.closedBall y_0 δ, ‖g2CoeffV (B p.1) 1 p.2.1‖ ≤ C_0)
    (hC0_bt : ∀ p ∈ Metric.closedBall (0 : ℂ) r_a ×ˢ Metric.closedBall y_0 δ, ‖g2CoeffB (B p.1) p.2.1 * p.2.2‖ ≤ C_0)
    (hC0_dv : ∀ p ∈ Metric.closedBall (0 : ℂ) r_a ×ˢ Metric.closedBall y_0 δ, ‖(1 / 2 : ℂ) * g2DivV (B p.1) p.2.1‖ ≤ C_0)
    (hFTC : ∀ u ∈ Metric.closedBall (0 : ℂ) r_a, ∀ y ∈ Metric.closedBall y_0 δ,
      H u y = ∫ s in (0 : ℝ)..1, u * g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y) :
    ∀ (n : ℕ) (ρ : ℝ), 0 ≤ ρ → ρ < δ →
      ∀ u ∈ Metric.closedBall (0 : ℂ) r_a, ∀ y : G1ModPt, (∃ x ∈ ({y_0} : Set G1ModPt), ‖y - x‖ ≤ ρ) →
        ‖H u y‖ ≤ (N : ℝ) * (C_L * ‖u‖) ^ n * (δ - ρ) ^ (-(n : ℤ)) := by
  have hKsub_y0 : ∀ x ∈ ({y_0} : Set G1ModPt), ∀ y : G1ModPt, ‖y - x‖ ≤ δ → y ∈ g1ConeDom V_1 := by
    intro x hx y hyx
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact hδ_W1 (by rwa [Metric.mem_closedBall, dist_eq_norm])
  intro n
  induction n with
  | zero =>
    intro ρ _ hρlt u hu y ⟨x, hx, hyx⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    simp only [pow_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    exact hH_bd0 u hu y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hyx.trans hρlt.le)
  | succ n ih =>
    intro ρ hρ0 hρlt u hu y ⟨x, hx, hyx⟩
    rw [Set.mem_singleton_iff] at hx; subst x
    have hy_δ : y ∈ Metric.closedBall y_0 δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hyx.trans hρlt.le
    have hδρ_pos : 0 < δ - ρ := sub_pos.mpr hρlt
    have hδρ_le1 : δ - ρ ≤ 1 := by linarith
    rw [hFTC u hu y hy_δ]
    have hsub_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖u * g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y‖ ≤
          ((n + 1 : ℕ) : ℝ) * s ^ n * ((N : ℝ) * (C_L * ‖u‖) ^ (n + 1) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ))) := by
      intro s hs
      have hsu : (s : ℂ) * u ∈ Metric.closedBall (0 : ℂ) r_a := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        calc s * ‖u‖ ≤ 1 * r_a := mul_le_mul hs.2 hu (norm_nonneg _) zero_le_one
          _ = r_a := one_mul _
      have hsu_K : ((s : ℂ) * u, y) ∈ Metric.closedBall (0 : ℂ) r_a ×ˢ Metric.closedBall y_0 δ := ⟨hsu, hy_δ⟩
      have hnorm_su : ‖(s : ℂ) * u‖ = s * ‖u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      obtain ⟨C_in, hCin_eq, hCin0⟩ : ∃ C_in : ℝ, C_in = (N : ℝ) * (C_L * ‖(s : ℂ) * u‖) ^ n ∧ 0 ≤ C_in :=
        ⟨(N : ℝ) * (C_L * ‖(s : ℂ) * u‖) ^ n, rfl, by positivity⟩
      have hbd_in : ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < δ → ∀ w : G1ModPt,
          (∃ x' ∈ ({y_0} : Set G1ModPt), ‖w - x'‖ ≤ ρ') → ‖H ((s : ℂ) * u) w‖ ≤ C_in * (δ - ρ') ^ (-(n : ℤ)) :=
        fun ρ' hρ'0 hρ'lt w hw => hCin_eq ▸ ih ρ' hρ'0 hρ'lt _ hsu w hw
      have hD0 := sg2Nagumo_step_dir (sg2DirQ 0) (sg2DirQ_norm 0) hW1 hδ hKsub_y0
        (hHx _ (hBall_a hsu)) hCin0 (p := n) hbd_in ρ hρ0 hρlt y ⟨y_0, rfl, hyx⟩
      have hD1 := sg2Nagumo_step_dir (sg2DirQ 1) (sg2DirQ_norm 1) hW1 hδ hKsub_y0
        (hHx _ (hBall_a hsu)) hCin0 (p := n) hbd_in ρ hρ0 hρlt y ⟨y_0, rfl, hyx⟩
      have hDt := sg2Nagumo_step_dir sg2DirT sg2DirT_norm hW1 hδ hKsub_y0
        (hHx _ (hBall_a hsu)) hCin0 (p := n) hbd_in ρ hρ0 hρlt y ⟨y_0, rfl, hyx⟩
      have hH0_step : ‖H ((s : ℂ) * u) y‖ ≤ C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ)) := by
        have h1 := hbd_in ρ hρ0 hρlt y ⟨y_0, rfl, hyx⟩
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hpow : (δ - ρ) ^ (-(n : ℤ)) ≤ (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
          exact pow_le_pow_right₀ ((one_le_inv₀ hδρ_pos).mpr hδρ_le1) (Nat.le_succ n)
        calc ‖H ((s : ℂ) * u) y‖ ≤ C_in * (δ - ρ) ^ (-(n : ℤ)) := h1
          _ = C_in * 1 * (δ - ρ) ^ (-(n : ℤ)) := by ring
          _ ≤ C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ)) := by gcongr
      unfold g2LeadingL0
      rw [sg2ModDq_eq, sg2ModDq_eq, sg2ModDt_eq, norm_mul]
      have hC0_nonneg : 0 ≤ C_0 := zero_le_one.trans hC0_1
      have h1_le : ‖g2CoeffV (B ((s : ℂ) * u)) 0 y.1 * sg2DirD (sg2DirQ 0) (H ((s : ℂ) * u)) y‖ ≤
          C_0 * ((2 * Real.exp 1) * C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ))) := by
        have hv0 := hC0_v0 ((s : ℂ) * u, y) hsu_K
        rw [norm_mul]; exact mul_le_mul hv0 hD0 (norm_nonneg _) hC0_nonneg
      have h2_le : ‖g2CoeffV (B ((s : ℂ) * u)) 1 y.1 * sg2DirD (sg2DirQ 1) (H ((s : ℂ) * u)) y‖ ≤
          C_0 * ((2 * Real.exp 1) * C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ))) := by
        have hv1 := hC0_v1 ((s : ℂ) * u, y) hsu_K
        rw [norm_mul]; exact mul_le_mul hv1 hD1 (norm_nonneg _) hC0_nonneg
      have h3_le : ‖g2CoeffB (B ((s : ℂ) * u)) y.1 * y.2 * sg2DirD sg2DirT (H ((s : ℂ) * u)) y‖ ≤
          C_0 * ((2 * Real.exp 1) * C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ))) := by
        have hbt := hC0_bt ((s : ℂ) * u, y) hsu_K
        rw [norm_mul]; exact mul_le_mul hbt hDt (norm_nonneg _) hC0_nonneg
      have h4_le : ‖(1 / 2 : ℂ) * g2DivV (B ((s : ℂ) * u)) y.1 * H ((s : ℂ) * u) y‖ ≤
          C_0 * (C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ))) := by
        have hdv := hC0_dv ((s : ℂ) * u, y) hsu_K
        rw [norm_mul]; exact mul_le_mul hdv hH0_step (norm_nonneg _) hC0_nonneg
      have hL_bd : ‖g2CoeffV (B ((s : ℂ) * u)) 0 y.1 * sg2DirD (sg2DirQ 0) (H ((s : ℂ) * u)) y +
            g2CoeffV (B ((s : ℂ) * u)) 1 y.1 * sg2DirD (sg2DirQ 1) (H ((s : ℂ) * u)) y -
            g2CoeffB (B ((s : ℂ) * u)) y.1 * y.2 * sg2DirD sg2DirT (H ((s : ℂ) * u)) y +
            1 / 2 * g2DivV (B ((s : ℂ) * u)) y.1 * H ((s : ℂ) * u) y‖ ≤
          C_L * C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ)) := by
        calc _ ≤ ‖g2CoeffV (B ((s : ℂ) * u)) 0 y.1 * sg2DirD (sg2DirQ 0) (H ((s : ℂ) * u)) y +
                  g2CoeffV (B ((s : ℂ) * u)) 1 y.1 * sg2DirD (sg2DirQ 1) (H ((s : ℂ) * u)) y -
                  g2CoeffB (B ((s : ℂ) * u)) y.1 * y.2 * sg2DirD sg2DirT (H ((s : ℂ) * u)) y‖ +
                ‖(1 / 2 : ℂ) * g2DivV (B ((s : ℂ) * u)) y.1 * H ((s : ℂ) * u) y‖ := norm_add_le _ _
          _ ≤ (‖g2CoeffV (B ((s : ℂ) * u)) 0 y.1 * sg2DirD (sg2DirQ 0) (H ((s : ℂ) * u)) y +
                  g2CoeffV (B ((s : ℂ) * u)) 1 y.1 * sg2DirD (sg2DirQ 1) (H ((s : ℂ) * u)) y‖ +
                ‖g2CoeffB (B ((s : ℂ) * u)) y.1 * y.2 * sg2DirD sg2DirT (H ((s : ℂ) * u)) y‖) +
                ‖(1 / 2 : ℂ) * g2DivV (B ((s : ℂ) * u)) y.1 * H ((s : ℂ) * u) y‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ (‖g2CoeffV (B ((s : ℂ) * u)) 0 y.1 * sg2DirD (sg2DirQ 0) (H ((s : ℂ) * u)) y‖ +
                ‖g2CoeffV (B ((s : ℂ) * u)) 1 y.1 * sg2DirD (sg2DirQ 1) (H ((s : ℂ) * u)) y‖ +
                ‖g2CoeffB (B ((s : ℂ) * u)) y.1 * y.2 * sg2DirD sg2DirT (H ((s : ℂ) * u)) y‖) +
                ‖(1 / 2 : ℂ) * g2DivV (B ((s : ℂ) * u)) y.1 * H ((s : ℂ) * u) y‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ ≤ _ := add_le_add (add_le_add (add_le_add h1_le h2_le) h3_le) h4_le
          _ = C_L * C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ)) := by
              rw [hCL_eq]; ring
      calc ‖u‖ * ‖g2CoeffV (B ((s : ℂ) * u)) 0 y.1 * sg2DirD (sg2DirQ 0) (H ((s : ℂ) * u)) y +
              g2CoeffV (B ((s : ℂ) * u)) 1 y.1 * sg2DirD (sg2DirQ 1) (H ((s : ℂ) * u)) y -
              g2CoeffB (B ((s : ℂ) * u)) y.1 * y.2 * sg2DirD sg2DirT (H ((s : ℂ) * u)) y +
              1 / 2 * g2DivV (B ((s : ℂ) * u)) y.1 * H ((s : ℂ) * u) y‖
          ≤ ‖u‖ * (C_L * C_in * ((n + 1 : ℕ) : ℝ) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left hL_bd (norm_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) * s ^ n * ((N : ℝ) * (C_L * ‖u‖) ^ (n + 1) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ))) := by
            rw [hCin_eq, hnorm_su, ← mul_assoc, mul_pow, pow_succ]; ring
    have hint_le : ‖∫ s in (0 : ℝ)..1, u * g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y‖ ≤
        ∫ s in (0 : ℝ)..1, ((n + 1 : ℕ) : ℝ) * s ^ n *
          ((N : ℝ) * (C_L * ‖u‖) ^ (n + 1) * (δ - ρ) ^ (-((n + 1 : ℕ) : ℤ))) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun s hs => hsub_bd s (Set.Ioc_subset_Icc_self hs)) ?_
      exact ((continuous_const.mul (continuous_id.pow n)).mul continuous_const).intervalIntegrable 0 1
    have hIs : ∫ s in (0 : ℝ)..1, ((n + 1 : ℕ) : ℝ) * s ^ n = 1 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x :=
        fun x _ => hasDerivAt_pow (n + 1) x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 1)]
      simp
    rw [intervalIntegral.integral_mul_const, hIs, one_mul] at hint_le
    exact hint_le

private lemma sg2Transport_unique_piece
    {D_a : Set ℂ} {V_1 V_B : Set G1Q} {rZ rTheta : ℝ}
    (hDa : IsOpen D_a) (hDa0 : (0 : ℂ) ∈ D_a) (hDaConv : Convex ℝ D_a)
    (hV1 : IsOpen V_1) (hVB : IsOpen V_B) (hV1VB : V_1 ⊆ V_B)
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : ℂ → F1ZSym}
    (hBA0 : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => B p.1 1 p.2.1 p.2.2) (D_a ×ˢ g1Tube V_B rZ rTheta))
    {H : ℂ → G1ModPt → ℂ}
    (hHt : ∀ qt ∈ g1ConeDom V_1, AnalyticOnNhd ℂ (fun u => H u qt) D_a)
    (hHx : ∀ a ∈ D_a, AnalyticOnNhd ℂ (H a) (g1ConeDom V_1))
    (hH0 : ∀ qt ∈ g1ConeDom V_1, H 0 qt = 0)
    (hODE : ∀ a ∈ D_a, ∀ qt ∈ g1ConeDom V_1,
      deriv (fun u => H u qt) a = g2LeadingL0 (B a) (H a) qt) :
    ∀ a ∈ D_a, ∀ qt ∈ g1ConeDom V_1, H a qt = 0 := by
  have hW1 : IsOpen (g1ConeDom V_1) := sg2ConeDom_isOpen hV1
  obtain ⟨hcoeffV_ana, hcoeffB_ana, hdivV_ana⟩ := sg2Transport_coeff_ana hDa hVB hrZ hrTheta hBA0
  -- Main claim: for any a ∈ D_a and qt ∈ g1ConeDom V_1, H a qt = 0!
  intro a_tgt ha_tgt qt_tgt hqt_tgt
  by_contra hne
  let U_0 : Set G1ModPt := {w ∈ g1ConeDom V_1 | H a_tgt w ≠ 0}
  have hU0_open : IsOpen U_0 :=
    (hHx a_tgt ha_tgt).continuousOn.isOpen_inter_preimage hW1 isOpen_ne
  have hqt_U0 : qt_tgt ∈ U_0 := ⟨hqt_tgt, hne⟩
  obtain ⟨r_c, hr_c, hr_c_sub⟩ := Metric.isOpen_iff.mp hU0_open qt_tgt hqt_U0
  obtain ⟨r_a0, hr_a0, hr_a0_sub⟩ := Metric.isOpen_iff.mp hDa 0 hDa0
  let r_a : ℝ := r_a0 / 2
  have hr_a : 0 < r_a := half_pos hr_a0
  have hBall_a : Metric.closedBall (0 : ℂ) r_a ⊆ D_a :=
    (Metric.closedBall_subset_ball (by dsimp only [r_a]; linarith)).trans hr_a0_sub
  let r_0 : ℝ := r_c / 2
  have hr_0 : 0 < r_0 := half_pos hr_c
  have hBall_x : Metric.closedBall qt_tgt r_0 ⊆ U_0 :=
    (Metric.closedBall_subset_ball (by dsimp only [r_0]; linarith)).trans hr_c_sub
  -- Baire category on G1ModPt for F_N = (ball qt_tgt r_0)ᶜ ∪ {y ∈ closedBall qt_tgt r_0 | ∀ u ∈ closedBall 0 r_a, ‖H u y‖ ≤ N}
  let F : ℕ → Set G1ModPt := fun N =>
    (Metric.ball qt_tgt r_0)ᶜ ∪
      ⋂ u ∈ Metric.closedBall (0 : ℂ) r_a,
        (Metric.closedBall qt_tgt r_0 ∩ {y : G1ModPt | ‖H u y‖ ≤ (N : ℝ)})
  have hF_closed : ∀ N : ℕ, IsClosed (F N) := by
    intro N
    refine Metric.isOpen_ball.isClosed_compl.union (isClosed_biInter fun u hu => ?_)
    have hHu_cont : ContinuousOn (fun y => ‖H u y‖) (Metric.closedBall qt_tgt r_0) :=
      ((hHx u (hBall_a hu)).continuousOn.mono (hBall_x.trans fun _ hw => hw.1)).norm
    exact hHu_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
  have hF_cover : ⋃ N : ℕ, F N = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hy : y ∈ Metric.ball qt_tgt r_0
    · have hyW : y ∈ g1ConeDom V_1 := (hBall_x (Metric.ball_subset_closedBall hy)).1
      have hcont_u : ContinuousOn (fun u => ‖H u y‖) (Metric.closedBall (0 : ℂ) r_a) :=
        ((hHt y hyW).continuousOn.mono hBall_a).norm
      obtain ⟨uMax, _, huMax⟩ := (isCompact_closedBall (0 : ℂ) r_a).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self hr_a.le⟩ hcont_u
      obtain ⟨N, hN⟩ := exists_nat_ge ‖H uMax y‖
      refine ⟨N, Or.inr (Set.mem_iInter₂.mpr fun u hu => ⟨Metric.ball_subset_closedBall hy, ?_⟩)⟩
      exact (huMax hu).trans hN
    · exact ⟨0, Or.inl hy⟩
  have hDense : Dense (⋃ N : ℕ, interior (F N)) :=
    dense_iUnion_interior_of_closed hF_closed hF_cover
  obtain ⟨y_0, hy_0_ball, hy_0_int⟩ := hDense.inter_open_nonempty (Metric.ball qt_tgt r_0)
    Metric.isOpen_ball ⟨qt_tgt, Metric.mem_ball_self hr_0⟩
  rw [Set.mem_iUnion] at hy_0_int
  obtain ⟨N, hy_0_N⟩ := hy_0_int
  have hopen_inter : IsOpen (Metric.ball qt_tgt r_0 ∩ interior (F N)) :=
    Metric.isOpen_ball.inter isOpen_interior
  obtain ⟨δ0, hδ0, hδ0_sub⟩ := Metric.isOpen_iff.mp hopen_inter y_0 ⟨hy_0_ball, hy_0_N⟩
  let δ : ℝ := min (δ0 / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hδ0) zero_lt_one
  have hδle1 : δ ≤ 1 := min_le_right _ _
  have hδ_sub : Metric.closedBall y_0 δ ⊆ Metric.ball qt_tgt r_0 ∩ interior (F N) :=
    (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith [min_le_left (δ0 / 2) 1])).trans hδ0_sub
  have hδ_W1 : Metric.closedBall y_0 δ ⊆ g1ConeDom V_1 :=
    hδ_sub.trans fun w hw => (hBall_x (Metric.ball_subset_closedBall hw.1)).1
  have hH_bd0 : ∀ u ∈ Metric.closedBall (0 : ℂ) r_a, ∀ y ∈ Metric.closedBall y_0 δ, ‖H u y‖ ≤ (N : ℝ) := by
    intro u hu y hy
    have hmem := hδ_sub hy
    have hFN : y ∈ F N := interior_subset hmem.2
    rcases hFN with hnot | hbd
    · exact False.elim (hnot hmem.1)
    · exact (Set.mem_iInter₂.mp hbd u hu).2
  -- Bound coefficients v^0, v^1, b * t, (1/2) * div_q v on closedBall 0 r_a ×ˢ closedBall y_0 δ
  let K_prod : Set (ℂ × G1ModPt) := Metric.closedBall (0 : ℂ) r_a ×ˢ Metric.closedBall y_0 δ
  have hKprod : IsCompact K_prod := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKprod_ne : K_prod.Nonempty := ⟨(0, y_0), Metric.mem_closedBall_self hr_a.le, Metric.mem_closedBall_self hδ.le⟩
  have hKprod_sub : K_prod ⊆ D_a ×ˢ g1ConeDom V_1 := Set.prod_mono hBall_a hδ_W1
  have hv0_cont : ContinuousOn (fun p : ℂ × G1ModPt => ‖g2CoeffV (B p.1) 0 p.2.1‖) K_prod :=
    fun p hp => (AnalyticAt.comp (g := fun aq : ℂ × G1Q => g2CoeffV (B aq.1) 0 aq.2)
      (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
      (hcoeffV_ana 0 (p.1, p.2.1) ⟨(hKprod_sub hp).1, hV1VB (hKprod_sub hp).2.1⟩)
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).continuousAt.norm.continuousWithinAt
  have hv1_cont : ContinuousOn (fun p : ℂ × G1ModPt => ‖g2CoeffV (B p.1) 1 p.2.1‖) K_prod :=
    fun p hp => (AnalyticAt.comp (g := fun aq : ℂ × G1Q => g2CoeffV (B aq.1) 1 aq.2)
      (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
      (hcoeffV_ana 1 (p.1, p.2.1) ⟨(hKprod_sub hp).1, hV1VB (hKprod_sub hp).2.1⟩)
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).continuousAt.norm.continuousWithinAt
  have hbt_cont : ContinuousOn (fun p : ℂ × G1ModPt => ‖g2CoeffB (B p.1) p.2.1 * p.2.2‖) K_prod :=
    fun p hp => ((AnalyticAt.comp (g := fun aq : ℂ × G1Q => g2CoeffB (B aq.1) aq.2)
      (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
      (hcoeffB_ana (p.1, p.2.1) ⟨(hKprod_sub hp).1, hV1VB (hKprod_sub hp).2.1⟩)
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).mul
      (analyticAt_snd.comp analyticAt_snd)).continuousAt.norm.continuousWithinAt
  have hdv_cont : ContinuousOn (fun p : ℂ × G1ModPt => ‖(1 / 2 : ℂ) * g2DivV (B p.1) p.2.1‖) K_prod :=
    fun p hp => (analyticAt_const.mul (AnalyticAt.comp (g := fun aq : ℂ × G1Q => g2DivV (B aq.1) aq.2)
      (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
      (hdivV_ana (p.1, p.2.1) ⟨(hKprod_sub hp).1, hV1VB (hKprod_sub hp).2.1⟩)
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)))).continuousAt.norm.continuousWithinAt
  obtain ⟨p0, _, hp0⟩ := hKprod.exists_isMaxOn hKprod_ne hv0_cont
  obtain ⟨p1, _, hp1⟩ := hKprod.exists_isMaxOn hKprod_ne hv1_cont
  obtain ⟨p2, _, hp2⟩ := hKprod.exists_isMaxOn hKprod_ne hbt_cont
  obtain ⟨p3, _, hp3⟩ := hKprod.exists_isMaxOn hKprod_ne hdv_cont
  obtain ⟨C_0, hC0_1, hC0_v0, hC0_v1, hC0_bt, hC0_dv⟩ : ∃ C_0 : ℝ,
      1 ≤ C_0 ∧
      (∀ p ∈ K_prod, ‖g2CoeffV (B p.1) 0 p.2.1‖ ≤ C_0) ∧
      (∀ p ∈ K_prod, ‖g2CoeffV (B p.1) 1 p.2.1‖ ≤ C_0) ∧
      (∀ p ∈ K_prod, ‖g2CoeffB (B p.1) p.2.1 * p.2.2‖ ≤ C_0) ∧
      (∀ p ∈ K_prod, ‖(1 / 2 : ℂ) * g2DivV (B p.1) p.2.1‖ ≤ C_0) :=
    ⟨max 1 (max (max ‖g2CoeffV (B p0.1) 0 p0.2.1‖ ‖g2CoeffV (B p1.1) 1 p1.2.1‖)
      (max ‖g2CoeffB (B p2.1) p2.2.1 * p2.2.2‖ ‖(1 / 2 : ℂ) * g2DivV (B p3.1) p3.2.1‖)),
      le_max_left _ _,
      fun p hp => (hp0 hp).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
      fun p hp => (hp1 hp).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
      fun p hp => (hp2 hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      fun p hp => (hp3 hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  -- 1D FTC: H u y = ∫ s in 0..1, u * g2LeadingL0 (B (s * u)) (H (s * u)) y
  have hFTC : ∀ u ∈ Metric.closedBall (0 : ℂ) r_a, ∀ y ∈ Metric.closedBall y_0 δ,
      H u y = ∫ s in (0 : ℝ)..1, u * g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y := by
    intro u hu y hy
    have hsu : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * u ∈ Metric.closedBall (0 : ℂ) r_a := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      calc s * ‖u‖ ≤ 1 * r_a := mul_le_mul hs.2 hu (norm_nonneg _) zero_le_one
        _ = r_a := one_mul _
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => H ((x : ℂ) * u) y)
          (u * g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u s := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const u
      have hfd := ((hHt y (hδ_W1 hy) _ (hBall_a (hsu s hs))).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have hcomp := hfd.comp_hasDerivAt s hlin
      rw [hODE _ (hBall_a (hsu s hs)) y (hδ_W1 hy)] at hcomp
      change HasDerivAt (fun x : ℝ => H ((x : ℂ) * u) y) _ s at hcomp
      have hder : (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y))) u =
          u * g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y := by
        simp
      rwa [hder] at hcomp
    have hint : IntervalIntegrable (fun s : ℝ => u * g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y)
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have heq : Set.EqOn (fun s : ℝ => u * g2LeadingL0 (B ((s : ℂ) * u)) (H ((s : ℂ) * u)) y)
          (fun s : ℝ => u * deriv (fun w => H w y) ((s : ℂ) * u)) (Set.Icc 0 1) :=
        fun s hs => by dsimp only; rw [hODE _ (hBall_a (hsu s hs)) y (hδ_W1 hy)]
      refine ContinuousOn.congr ?_ heq
      intro s hs
      have hda := (hHt y (hδ_W1 hy) _ (hBall_a (hsu s hs))).deriv.continuousAt
      exact (continuousAt_const.mul (ContinuousAt.comp (g := deriv (fun w => H w y)) (f := fun x : ℝ => (x : ℂ) * u) hda (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hH0 y (hδ_W1 hy), sub_zero] at hval
    exact hval.symm
  -- Nagumo induction on n!
  obtain ⟨C_L, hCL_eq, hCL_pos⟩ : ∃ C_L : ℝ, C_L = C_0 * (3 * (2 * Real.exp 1) + 1) ∧ 0 < C_L :=
    ⟨C_0 * (3 * (2 * Real.exp 1) + 1), rfl, by positivity⟩
  have hNag := sg2Transport_nagumo_ind hW1 hδ hδle1 hBall_a hδ_W1 hHx hH_bd0
    hC0_1 hCL_eq hCL_pos hC0_v0 hC0_v1 hC0_bt hC0_dv hFTC
  -- Deduce H u y_0 = 0  -- Deduce H u y_0 = 0 on ball 0 r_small, hence on all of D_a, contradicting y_0 ∈ U_0!
  let r_small : ℝ := min r_a (δ / (2 * C_L))
  have hr_small : 0 < r_small := lt_min hr_a (by positivity)
  have hvan_small : ∀ u ∈ Metric.ball (0 : ℂ) r_small, H u y_0 = 0 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu_ra : u ∈ Metric.closedBall (0 : ℂ) r_a := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hu.trans_le (min_le_left _ _)).le
    have hq_lt : C_L * ‖u‖ / δ < 1 / 2 := by
      have hlt : ‖u‖ < δ / (2 * C_L) := hu.trans_le (min_le_right _ _)
      rw [div_lt_div_iff₀ hδ (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * C_L * ‖u‖ < δ := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hlt
      linarith
    have hle_n : ∀ n : ℕ, ‖H u y_0‖ ≤ (N : ℝ) * (1 / 2 : ℝ) ^ n := by
      intro n
      have h0 := hNag n 0 le_rfl hδ u hu_ra y_0 ⟨y_0, rfl, by simp⟩
      rw [sub_zero, zpow_neg, zpow_natCast, ← div_eq_mul_inv, mul_div_assoc, ← div_pow] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_lt.le n) (by positivity))
    have htend : Filter.Tendsto (fun n : ℕ => (N : ℝ) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (N : ℝ)
    have hle0 : ‖H u y_0‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle_n)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  have hvan_all : Set.EqOn (fun u => H u y_0) 0 D_a :=
    (hHt y_0 (hδ_W1 (Metric.mem_closedBall_self hδ.le))).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hDaConv.isPreconnected hDa0
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hr_small) fun u hu => hvan_small u hu)
  have hy0_U0 : y_0 ∈ U_0 := hBall_x (Metric.ball_subset_closedBall hy_0_ball)
  exact hy0_U0.2 (hvan_all ha_tgt)


/-! ### 5B. Helper Lemmas for `g2HalfFormPull`, `g2InteractionPrefix` Derivatives, and Parts 3a–3c -/

private lemma sg2Pull_modAnalytic
    {V_1 V_2 : Set G1Q} (hV1 : IsOpen V_1) {d : ℤ}
    {χ : G1Q → G1Q} {lam J : G1Q → ℂ} {g : G1ModForm}
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ q i) V_1)
    (hlamA : AnalyticOnNhd ℂ lam V_1) (hJA : AnalyticOnNhd ℂ J V_1)
    (hχ_mem : ∀ q ∈ V_1, χ q ∈ V_2)
    (hlam0 : ∀ q ∈ V_1, lam q ≠ 0)
    (hg : g1ModIsAnalytic d (g1ConeDom V_2) g) :
    g1ModIsAnalytic d (g1ConeDom V_1)
      (fun r q t => g2HalfFormPull χ lam J (g1ModPiece g r) (q, t)) := by
  have hW1 : IsOpen (g1ConeDom V_1) := sg2ConeDom_isOpen hV1
  have hW1c : g1ModIsConic (g1ConeDom V_1) := fun _ hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩
  have hW10 : ∀ qt ∈ g1ConeDom V_1, qt.2 ≠ 0 := fun _ h => h.2
  have hΨ_ana : ∀ qt ∈ g1ConeDom V_1, AnalyticAt ℂ (fun w : G1ModPt => (χ w.1, lam w.1 * w.2)) qt := by
    intro qt hqt
    refine (AnalyticAt.pi fun k => (hχA k qt.1 hqt.1).comp analyticAt_fst).prod ?_
    exact ((hlamA qt.1 hqt.1).comp analyticAt_fst).mul analyticAt_snd
  refine ⟨hW1, hW1c, hW10, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_⟩
    · intro qt hqt
      have hΨ_mem : (χ qt.1, lam qt.1 * qt.2) ∈ g1ConeDom V_2 :=
        ⟨hχ_mem qt.1 hqt.1, mul_ne_zero (hlam0 qt.1 hqt.1) hqt.2⟩
      exact ((hJA qt.1 hqt.1).comp analyticAt_fst).mul
        (AnalyticAt.comp (g := g1ModPiece g r) (f := fun w : G1ModPt => (χ w.1, lam w.1 * w.2))
          ((hg.2.2.2.1 r).1 _ hΨ_mem) (hΨ_ana qt hqt))
    · intro qt hqt u hu
      change J qt.1 * g r (χ qt.1) (lam qt.1 * (u * qt.2)) =
        u ^ (d - (r : ℤ)) * (J qt.1 * g r (χ qt.1) (lam qt.1 * qt.2))
      have hΨ_mem : (χ qt.1, lam qt.1 * qt.2) ∈ g1ConeDom V_2 :=
        ⟨hχ_mem qt.1 hqt.1, mul_ne_zero (hlam0 qt.1 hqt.1) hqt.2⟩
      have hmul : lam qt.1 * (u * qt.2) = u * (lam qt.1 * qt.2) := by ring
      have hhom := (hg.2.2.2.1 r).2 _ hΨ_mem u hu
      unfold g1ModPiece at hhom; dsimp only at hhom
      rw [hmul, hhom]; ring
  · intro K hK hKW1
    let Ψ : G1ModPt → G1ModPt := fun w => (χ w.1, lam w.1 * w.2)
    have hΨ_cont : ContinuousOn Ψ K := fun w hw => (hΨ_ana w (hKW1 hw)).continuousAt.continuousWithinAt
    have hK2 : IsCompact (Ψ '' K) := hK.image_of_continuousOn hΨ_cont
    have hK2_sub : Ψ '' K ⊆ g1ConeDom V_2 := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hχ_mem w.1 (hKW1 hw).1, mul_ne_zero (hlam0 w.1 (hKW1 hw).1) (hKW1 hw).2⟩
    obtain ⟨M, A, hM, hA, hgb⟩ := hg.2.2.2.2 (Ψ '' K) hK2 hK2_sub
    by_cases hKne : K.Nonempty
    · have hJ_cont : ContinuousOn (fun w : G1ModPt => ‖J w.1‖) K :=
        fun w hw => ((hJA w.1 (hKW1 hw).1).comp analyticAt_fst).continuousAt.norm.continuousWithinAt
      obtain ⟨wMax, _, hwMax⟩ := hK.exists_isMaxOn hKne hJ_cont
      let M_J : ℝ := ‖J wMax.1‖
      refine ⟨M_J * M, A, by positivity, hA, fun r qt hqt => ?_⟩
      change ‖J qt.1 * g r (χ qt.1) (lam qt.1 * qt.2)‖ ≤ M_J * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖J qt.1‖ * ‖g r (χ qt.1) (lam qt.1 * qt.2)‖
          ≤ M_J * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul (hwMax hqt) (hgb r (Ψ qt) ⟨qt, hqt, rfl⟩) (norm_nonneg _) (norm_nonneg _)
        _ = M_J * M * A ^ r * (r.factorial : ℝ) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨0, 1, le_rfl, zero_lt_one, fun _ qt hqt => ?_⟩
      rw [hKne] at hqt; exact False.elim hqt

private lemma sg2PullInv_modAnalytic
    {W_dom V_n V_B : Set G1Q} (hWdom : IsOpen W_dom) {d : ℤ}
    {χInv : G1Q → G1Q} {lam J : G1Q → ℂ} {n : G1ModForm}
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χInv q i) W_dom)
    (hlamA : AnalyticOnNhd ℂ lam V_B) (hJA : AnalyticOnNhd ℂ J V_B)
    (hχInv_V : ∀ q ∈ W_dom, χInv q ∈ V_n)
    (hχInv_VB : ∀ q ∈ W_dom, χInv q ∈ V_B)
    (hlam0 : ∀ q ∈ V_B, lam q ≠ 0) (hJ0 : ∀ q ∈ V_B, J q ≠ 0)
    (hn : g1ModIsAnalytic d (g1ConeDom V_n) n) :
    g1ModIsAnalytic d (g1ConeDom W_dom)
      (fun r q t => g2HalfFormPullInv χInv lam J (g1ModPiece n r) (q, t)) := by
  have hχInv_ana : ∀ q ∈ W_dom, AnalyticAt ℂ χInv q := fun q hq =>
    AnalyticAt.pi fun k => hχInvA k q hq
  have hlamInvA : AnalyticOnNhd ℂ (fun q => (lam (χInv q))⁻¹) W_dom := fun q hq =>
    ((hlamA _ (hχInv_VB q hq)).comp (hχInv_ana q hq)).inv (hlam0 _ (hχInv_VB q hq))
  have hJInvA : AnalyticOnNhd ℂ (fun q => (J (χInv q))⁻¹) W_dom := fun q hq =>
    ((hJA _ (hχInv_VB q hq)).comp (hχInv_ana q hq)).inv (hJ0 _ (hχInv_VB q hq))
  have hlamInv0 : ∀ q ∈ W_dom, (lam (χInv q))⁻¹ ≠ 0 := fun q hq =>
    inv_ne_zero (hlam0 _ (hχInv_VB q hq))
  exact sg2Pull_modAnalytic hWdom hχInvA hlamInvA hJInvA hχInv_V hlamInv0 hn

private lemma sg2HigherDropOp_analytic_param
    (hG1 : T_g_1_local_model_v1)
    {D_t : Set ℂ} {V_B : Set G1Q} {rZ rTheta : ℝ}
    (hDt : IsOpen D_t) (hVB : IsOpen V_B) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : ℂ → F1ZSym}
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × F1PhasePt => B p.1 (1 - (l : ℤ)) p.2.1 p.2.2)
      (D_t ×ˢ g1Tube V_B rZ rTheta))
    (Δ : ℕ) {g : ℂ → G1ModPt → ℂ}
    (hgA : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => g p.1 p.2) (D_t ×ˢ g1ConeDom V_B)) :
    AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => g2HigherDropOp (B p.1) Δ (g p.1) p.2)
      (D_t ×ˢ g1ConeDom V_B) := by
  have hUB : IsOpen (g1Tube V_B rZ rTheta) := sg2Tube_isOpen hVB
  have hW : IsOpen (g1ConeDom V_B) := sg2ConeDom_isOpen hVB
  have hW0 : ∀ qt ∈ g1ConeDom V_B, qt.2 ≠ 0 := fun _ h => h.2
  have htcA : ∀ (l h : ℕ) (β : Fin 2 → ℕ), AnalyticOnNhd ℂ
      (fun p : ℂ × G1Q => g1SymTaylorCoeff 1 (B p.1) l h β p.2) (D_t ×ˢ V_B) := by
    intro l h β ⟨a, q⟩ ⟨ha, hq⟩
    have hD1 := sg2DirD_param_iter_analyticOnNhd (sg2DirP 2) (β 1) (hDt.prod hUB) (hBA l)
    have hD2 := sg2DirD_param_iter_analyticOnNhd (sg2DirP 1) (β 0) (hDt.prod hUB) hD1
    have hD3 := sg2DirD_param_iter_analyticOnNhd (sg2DirY 0) h (hDt.prod hUB) hD2
    have hemb : AnalyticAt ℂ
        (fun p : ℂ × G1Q => (p.1, ((![0, p.2 0, p.2 1], ![1, 0, 0]) : F1PhasePt))) (a, q) := by
      refine analyticAt_fst.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
      fin_cases j
      · change AnalyticAt ℂ (fun _ : ℂ × G1Q => (0 : ℂ)) (a, q); exact analyticAt_const
      · change AnalyticAt ℂ (fun p : ℂ × G1Q => sg2BaseQCLM 0 p.2) (a, q)
        exact ((sg2BaseQCLM 0).analyticAt q).comp analyticAt_snd
      · change AnalyticAt ℂ (fun p : ℂ × G1Q => sg2BaseQCLM 1 p.2) (a, q)
        exact ((sg2BaseQCLM 1).analyticAt q).comp analyticAt_snd
    have hfn : (fun p : ℂ × G1Q => g1SymTaylorCoeff 1 (B p.1) l h β p.2) =
        fun p => ((h.factorial * (β 0).factorial * (β 1).factorial : ℂ))⁻¹ *
          ((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[β 0]
            ((sg2DirD (sg2DirP 2))^[β 1] (fun x : F1PhasePt => B p.1 (1 - (l : ℤ)) x.1 x.2))))
          (![0, p.2 0, p.2 1], ![1, 0, 0]) := funext fun p => by
      unfold g1SymTaylorCoeff f1ZPiece; simp only [sg2DY_eq, sg2DP_eq]
    rw [hfn]
    exact analyticAt_const.mul (AnalyticAt.comp
      (g := fun p : ℂ × F1PhasePt =>
        ((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[β 0]
          ((sg2DirD (sg2DirP 2))^[β 1] (fun x : F1PhasePt => B p.1 (1 - (l : ℤ)) x.1 x.2)))) p.2)
      (f := fun p : ℂ × G1Q => (p.1, ((![0, p.2 0, p.2 1], ![1, 0, 0]) : F1PhasePt)))
      (hD3 _ ⟨ha, sg2Embed_mem_tube hrZ hrTheta hq⟩) hemb)
  have hQ_ana : ∀ (β : Fin 2 → ℕ), AnalyticOnNhd ℂ
      (fun p : ℂ × G1ModPt => g1ModIterQ β (g p.1) p.2) (D_t ×ˢ g1ConeDom V_B) := by
    intro β
    have h1 := sg2DirD_param_iter_analyticOnNhd (sg2DirQ 0) (β 0) (hDt.prod hW) hgA
    have h2 := sg2DirD_param_iter_analyticOnNhd (sg2DirQ 1) (β 1) (hDt.prod hW) h1
    simpa only [g1ModIterQ, sg2ModDq_eq] using h2
  intro p hp
  have hWeyl_eq : ∀ (h : ℕ) (s : ℤ) (β : Fin 2 → ℕ),
      AnalyticAt ℂ (fun x : ℂ × G1ModPt =>
        (g1WeylZ^[h] (fun w => w.2 ^ s * g1ModIterQ β (g x.1) w)) x.2) p := by
    intro h s β
    have hsum : AnalyticAt ℂ (fun x : ℂ × G1ModPt =>
        (-1 : ℂ) ^ h * ∑ a ∈ Finset.range (h + 1),
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            x.2.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a (g1ModIterQ β (g x.1)) x.2) p := by
      refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a _ => ?_)
      have hT := sg2DirD_param_iter_analyticOnNhd sg2DirT a (hDt.prod hW) (hQ_ana β) p hp
      have hpow := (sg2Snd_zpow_analyticAt (s - (h : ℤ) + (a : ℤ)) hp.2.2).comp analyticAt_snd
      exact ((analyticAt_const.mul analyticAt_const).mul hpow).mul (by simpa only [g1ModIterT, sg2ModDt_eq] using hT)
    refine hsum.congr (Filter.eventuallyEq_of_mem ((hDt.prod hW).mem_nhds hp) fun x hx => ?_)
    have hgxA : AnalyticOnNhd ℂ (g1ModIterQ β (g x.1)) (g1ConeDom V_B) := fun w hw =>
      AnalyticAt.comp (g := fun y : ℂ × G1ModPt => g1ModIterQ β (g y.1) y.2)
        (f := fun w' : G1ModPt => (x.1, w')) (hQ_ana β (x.1, w) ⟨hx.1, hw⟩)
        (analyticAt_const.prod analyticAt_id)
    exact (hG1.2.1.2.2.2.2 (g1ConeDom V_B) (g1ModIterQ β (g x.1)) h s hW hW0 hgxA x.2 hx.2).symm
  unfold g2HigherDropOp
  refine Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun h _ =>
    Finset.analyticAt_fun_sum _ fun b0 _ => ?_
  have hc := AnalyticAt.comp (g := fun x : ℂ × G1Q => g1SymTaylorCoeff 1 (B x.1) l h ![b0, Δ + 1 - l - h - b0] x.2)
    (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
    (htcA l h ![b0, Δ + 1 - l - h - b0] (p.1, p.2.1) ⟨hp.1, hp.2.1⟩)
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  exact hc.mul (hWeyl_eq h (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) ![b0, Δ + 1 - l - h - b0])

private lemma sg2Inter_deriv
    (hG1 : T_g_1_local_model_v1) (hG2b : T_g_2b_inter_engine_v1)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    {D_t : Set ℂ} {W_dom V_B : Set G1Q} {rZ rTheta : ℝ}
    (hDt : IsOpen D_t) (hDstar : ∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t)
    (hWdom : IsOpen W_dom) (hVB : IsOpen V_B) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ} {m : G1ModForm}
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × F1PhasePt => B p.1 (1 - (l : ℤ)) p.2.1 p.2.2) (D_t ×ˢ g1Tube V_B rZ rTheta))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χ aq.1 aq.2 i) (D_t ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χInv aq.1 aq.2 i) (D_t ×ˢ W_dom))
    (hlamA : AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => lam aq.1 aq.2) (D_t ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => J aq.1 aq.2) (D_t ×ˢ V_B))
    (hχInv_mem : ∀ u ∈ D_t, ∀ q ∈ W_dom, χInv u q ∈ V_B)
    (hχ_inv : ∀ u ∈ D_t, ∀ q ∈ W_dom, χ u (χInv u q) = q)
    (hlam0 : ∀ u ∈ D_t, ∀ q ∈ V_B, lam u q ≠ 0)
    (hJ0 : ∀ u ∈ D_t, ∀ q ∈ V_B, J u q ≠ 0)
    (hmA : ∀ r : ℕ, AnalyticOnNhd ℂ (g1ModPiece m r) (g1ConeDom W_dom))
    (r : ℕ) {a : ℂ} (ha : a ∈ D_t) {qt : G1ModPt} (hqt : qt ∈ g1ConeDom W_dom) :
    deriv (fun u => g2InteractionPrefix B χ χInv lam J m r r u qt) a =
      ∑ d ∈ Finset.range r,
        g2HalfFormPullInv (χInv a) (lam a) (J a)
          (g2HigherDropOp (B a) (d + 1)
            (g2HalfFormPull (χ a) (lam a) (J a)
              (g2InteractionPrefix B χ χInv lam J m (r - 1 - d) (r - 1 - d) a))) qt := by
  cases r with
  | zero =>
    have hfun : (fun u : ℂ => g2InteractionPrefix B χ χInv lam J m 0 0 u qt) = fun _ => m 0 qt.1 qt.2 := by
      funext u; simp [g2InteractionPrefix]
    rw [hfun, deriv_const]; simp
  | succ r =>
    have hPrefA : ∀ k : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × G1ModPt => g2InteractionPrefix B χ χInv lam J m k k p.1 p.2)
        (D_t ×ˢ g1ConeDom W_dom) := by
      have h1 := hG2b.2.2.1 ℂ Set.univ D_t W_dom V_B rZ rTheta
        (fun _ => B) (fun _ => χ) (fun _ => χInv) (fun _ => lam) (fun _ => J) (fun _ => m)
        isOpen_univ hDt hDstar hWdom hVB hrZ hrTheta
        (fun l p hp => AnalyticAt.comp (g := fun x : ℂ × F1PhasePt => B x.1 (1 - (l : ℤ)) x.2.1 x.2.2)
          (f := fun x : (ℂ × ℂ) × F1PhasePt => (x.1.2, x.2)) (hBA l (p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
        (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χ x.1 x.2 i)
          (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hχA i (p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
        (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χInv x.1 x.2 i)
          (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hχInvA i (p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
        (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => lam x.1 x.2)
          (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hlamA (p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
        (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => J x.1 x.2)
          (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hJA (p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
        (fun _ _ => hχInv_mem) (fun _ _ => hχ_inv) (fun _ _ => hlam0) (fun _ _ => hJ0)
        (fun k p hp => (hmA k p.2 hp.2).comp analyticAt_snd)
      intro k p hp
      exact AnalyticAt.comp
        (g := fun x : (ℂ × ℂ) × G1ModPt => g2InteractionPrefix B χ χInv lam J m k k x.1.2 x.2)
        (f := fun x : ℂ × G1ModPt => (((0 : ℂ), x.1), x.2))
        (h1 k ((0, p.1), p.2) ⟨⟨trivial, hp.1⟩, hp.2⟩)
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
    -- F(u) = ∑ d < r+1, U_u^{-1} B(u)^{(d+1)} U_u (V_u(m)_{r-d}) qt is analytic on D_t!
    let F : ℂ → ℂ := fun u =>
      ∑ d ∈ Finset.range (r + 1),
        g2HalfFormPullInv (χInv u) (lam u) (J u)
          (g2HigherDropOp (B u) (d + 1)
            (g2HalfFormPull (χ u) (lam u) (J u)
              (g2InteractionPrefix B χ χInv lam J m (r - d) (r - d) u))) qt
    have hFA : AnalyticOnNhd ℂ F D_t := by
      intro u0 hu0
      refine Finset.analyticAt_fun_sum _ fun d _ => ?_
      -- On an open nbhd of (u0, χInv u0 qt.1), χ u w ∈ W_dom!
      let O : Set (ℂ × G1Q) := {p ∈ D_t ×ˢ V_B | χ p.1 p.2 ∈ W_dom}
      have hχ_cont : ContinuousOn (fun p : ℂ × G1Q => χ p.1 p.2) (D_t ×ˢ V_B) :=
        continuousOn_pi.mpr fun k => (hχA k).continuousOn
      have hO_open : IsOpen O := hχ_cont.isOpen_inter_preimage (hDt.prod hVB) hWdom
      have hq1_O : (u0, χInv u0 qt.1) ∈ O :=
        ⟨⟨hu0, hχInv_mem u0 hu0 qt.1 hqt.1⟩, by rw [hχ_inv u0 hu0 qt.1 hqt.1]; exact hqt.1⟩
      obtain ⟨D0, V0, hD0, hV0, hu0D0, hq1V0, hDV_sub⟩ := isOpen_prod_iff.mp hO_open u0 (χInv u0 qt.1) hq1_O
      have hD0_sub : D0 ⊆ D_t := fun u hu => (hDV_sub (show (u, χInv u0 qt.1) ∈ D0 ×ˢ V0 from ⟨hu, hq1V0⟩)).1.1
      have hV0_sub : V0 ⊆ V_B := fun w hw => (hDV_sub (show (u0, w) ∈ D0 ×ˢ V0 from ⟨hu0D0, hw⟩)).1.2
      -- g(u, w) := g2HalfFormPull (χ u) (lam u) (J u) (V_u(m)_{r-d}) w is analytic on D0 ×ˢ g1ConeDom V0
      have hgA : AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt =>
          g2HalfFormPull (χ p.1) (lam p.1) (J p.1)
            (g2InteractionPrefix B χ χInv lam J m (r - d) (r - d) p.1) p.2) (D0 ×ˢ g1ConeDom V0) := by
        intro p hp
        have hpO : (p.1, p.2.1) ∈ O := hDV_sub ⟨hp.1, hp.2.1⟩
        have hJat := AnalyticAt.comp (g := fun x : ℂ × G1Q => J x.1 x.2)
          (f := fun x : ℂ × G1ModPt => (x.1, x.2.1))
          (hJA (p.1, p.2.1) hpO.1) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
        have hΨat : AnalyticAt ℂ (fun x : ℂ × G1ModPt => (x.1, (χ x.1 x.2.1, lam x.1 x.2.1 * x.2.2))) p := by
          refine analyticAt_fst.prod ((AnalyticAt.pi fun k => ?_).prod ?_)
          · exact AnalyticAt.comp (g := fun x : ℂ × G1Q => χ x.1 x.2 k)
              (f := fun x : ℂ × G1ModPt => (x.1, x.2.1)) (hχA k (p.1, p.2.1) hpO.1)
              (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
          · exact (AnalyticAt.comp (g := fun x : ℂ × G1Q => lam x.1 x.2)
              (f := fun x : ℂ × G1ModPt => (x.1, x.2.1)) (hlamA (p.1, p.2.1) hpO.1)
              (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).mul
              (analyticAt_snd.comp analyticAt_snd)
        have hΨmem : (p.1, (χ p.1 p.2.1, lam p.1 p.2.1 * p.2.2)) ∈ D_t ×ˢ g1ConeDom W_dom :=
          ⟨hpO.1.1, hpO.2, mul_ne_zero (hlam0 p.1 hpO.1.1 p.2.1 hpO.1.2) hp.2.2⟩
        exact hJat.mul (AnalyticAt.comp
          (g := fun x : ℂ × G1ModPt => g2InteractionPrefix B χ χInv lam J m (r - d) (r - d) x.1 x.2)
          (f := fun x : ℂ × G1ModPt => (x.1, (χ x.1 x.2.1, lam x.1 x.2.1 * x.2.2)))
          (hPrefA (r - d) _ hΨmem) hΨat)
      have hBA0 : ∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => B p.1 (1 - (l : ℤ)) p.2.1 p.2.2) (D0 ×ˢ g1Tube V0 rZ rTheta) :=
        fun l => (hBA l).mono (Set.prod_mono hD0_sub fun x hx => ⟨hx.1, hV0_sub hx.2.1, hx.2.2⟩)
      have hHDA := sg2HigherDropOp_analytic_param hG1 hD0 hV0 hrZ hrTheta hBA0 (d + 1)
        (g := fun u w => g2HalfFormPull (χ u) (lam u) (J u)
          (g2InteractionPrefix B χ χInv lam J m (r - d) (r - d) u) w) hgA
      have hq1_ana : AnalyticAt ℂ (fun u => χInv u qt.1) u0 :=
        AnalyticAt.pi fun k => AnalyticAt.comp (g := fun x : ℂ × G1Q => χInv x.1 x.2 k)
          (f := fun u : ℂ => (u, qt.1)) (hχInvA k (u0, qt.1) ⟨hu0, hqt.1⟩) (analyticAt_id.prod analyticAt_const)
      have hlam1_ana : AnalyticAt ℂ (fun u => lam u (χInv u qt.1)) u0 :=
        AnalyticAt.comp (g := fun x : ℂ × G1Q => lam x.1 x.2)
          (f := fun u : ℂ => (u, χInv u qt.1))
          (hlamA (u0, χInv u0 qt.1) ⟨hu0, hχInv_mem u0 hu0 qt.1 hqt.1⟩) (analyticAt_id.prod hq1_ana)
      have hJ1_ana : AnalyticAt ℂ (fun u => J u (χInv u qt.1)) u0 :=
        AnalyticAt.comp (g := fun x : ℂ × G1Q => J x.1 x.2)
          (f := fun u : ℂ => (u, χInv u qt.1))
          (hJA (u0, χInv u0 qt.1) ⟨hu0, hχInv_mem u0 hu0 qt.1 hqt.1⟩) (analyticAt_id.prod hq1_ana)
      have hpt1_ana : AnalyticAt ℂ (fun u => (u, (χInv u qt.1, (lam u (χInv u qt.1))⁻¹ * qt.2))) u0 :=
        analyticAt_id.prod (hq1_ana.prod ((hlam1_ana.inv (hlam0 u0 hu0 _ (hχInv_mem u0 hu0 qt.1 hqt.1))).mul analyticAt_const))
      have hpt1_mem : (u0, (χInv u0 qt.1, (lam u0 (χInv u0 qt.1))⁻¹ * qt.2)) ∈ D0 ×ˢ g1ConeDom V0 :=
        ⟨hu0D0, hq1V0, mul_ne_zero (inv_ne_zero (hlam0 u0 hu0 _ (hχInv_mem u0 hu0 qt.1 hqt.1))) hqt.2⟩
      exact (hJ1_ana.inv (hJ0 u0 hu0 _ (hχInv_mem u0 hu0 qt.1 hqt.1))).mul
        (AnalyticAt.comp
          (g := fun p : ℂ × G1ModPt => g2HigherDropOp (B p.1) (d + 1)
            (fun w => g2HalfFormPull (χ p.1) (lam p.1) (J p.1)
              (g2InteractionPrefix B χ χInv lam J m (r - d) (r - d) p.1) w) p.2)
          (f := fun u : ℂ => (u, (χInv u qt.1, (lam u (χInv u qt.1))⁻¹ * qt.2)))
          (hHDA _ hpt1_mem) hpt1_ana)
    have hfun : (fun u => g2InteractionPrefix B χ χInv lam J m (r + 1) (r + 1) u qt) =
        fun u => m (r + 1) qt.1 qt.2 + ∫ s in (0 : ℝ)..1, u * F ((s : ℂ) * u) :=
      funext fun u => hG2b.1.2.1 B χ χInv lam J m r u qt
    rw [hfun]
    have hd_int := sg2Deriv_star_integral hDt hDstar hFA ha hIntFDeriv
    rw [deriv_const_add, hd_int]
    exact Finset.sum_congr rfl fun d _ => by simp only [Nat.add_sub_cancel]

private lemma sg2Part3a
    (hG1 : T_g_1_local_model_v1) (hG2a : T_g_2a_leading_and_conj_v1)
    (hG2b : T_g_2b_inter_engine_v1) (hIntFDeriv : T_holo_interval_integral_fderiv)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hS : IsOpen S_μ) (hDaConv : Convex ℝ D_a) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B μ a))
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hFlow : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hlamA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B)) :
    ∀ μ ∈ S_μ, ∀ (d : ℤ) (m : G1ModForm), g1ModIsAnalytic d (g1ConeDom V_2) m →
      g1ModEqOn (g1ConeDom V_1) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m 0) m ∧
      (∀ a ∈ D_a,
        g1ModIsAnalytic d (g1ConeDom V_1) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) ∧
        (∀ qt ∈ g1ConeDom V_1,
          g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a 0 qt.1 qt.2 =
            g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (g1ModPiece m 0) qt) ∧
        (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
          deriv (fun u => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u r qt.1 qt.2) a =
            g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) r qt.1 qt.2)) ∧
      (∀ F : ℂ → G1ModForm,
        (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1, AnalyticOnNhd ℂ (fun u => F u r qt.1 qt.2) D_a) →
        (∀ a ∈ D_a, g1ModIsAnalytic d (g1ConeDom V_1) (F a)) →
        g1ModEqOn (g1ConeDom V_1) (F 0) m →
        (∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
          deriv (fun u => F u r qt.1 qt.2) a = g1TangentAct (B μ a) (F a) r qt.1 qt.2) →
        ∀ a ∈ D_a, g1ModEqOn (g1ConeDom V_1) (F a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) := by
  intro μ hμ d m hm
  obtain ⟨hDa, hDa0, hDaStar, _hV0, hV1, hV2, hVB, _hV01, hV12, hV2B, hχA_f, hχInvA_f,
    hlamA_f, hJA_f, _hV0_map, hV1_map, hV2_map, hNonZero, hInit0, hODE_flow⟩ := hFlow μ hμ
  -- First establish properties of V_a(m) on g1ConeDom V_2 via hG2b!
  have hχInv_mem : ∀ μ' ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_2, χInv μ' a q ∈ V_B := fun μ' hμ' a ha q hq =>
    ((hFlow μ' hμ').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).2.1
  have hχ_inv : ∀ μ' ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_2, χ μ' a (χInv μ' a q) = q := fun μ' hμ' a ha q hq =>
    ((hFlow μ' hμ').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).2.2.2
  have hlam0 : ∀ μ' ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_B, lam μ' a q ≠ 0 := fun μ' hμ' a ha q hq =>
    ((hFlow μ' hμ').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).1
  have hJ0 : ∀ μ' ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_B, J μ' a q ≠ 0 := fun μ' hμ' a ha q hq =>
    ((hFlow μ' hμ').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).2.1
  have hχInvA_V2 : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_2) :=
    fun i => (hχInvA i).mono (Set.prod_mono Set.Subset.rfl hV2B)
  have hVA_joint := hG2b.2.2.1 E_μ S_μ D_a V_2 V_B rZ rTheta B χ χInv lam J (fun _ => m)
    hS hDa hDaStar hV2 hVB hrZ hrTheta hBA hχA hχInvA_V2 hlamA hJA
    hχInv_mem hχ_inv hlam0 hJ0 (fun r p hp => (hm.2.2.2.1 r).1 p.2 hp.2 |>.comp analyticAt_snd)
  have hVA_t : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × G1ModPt => g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m r r p.1 p.2)
      (D_a ×ˢ g1ConeDom V_2) := fun r p hp =>
    AnalyticAt.comp
      (g := fun x : (E_μ × ℂ) × G1ModPt =>
        g2InteractionPrefix (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1) m r r x.1.2 x.2)
      (f := fun x : ℂ × G1ModPt => ((μ, x.1), x.2))
      (hVA_joint r ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩)
      ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
  have hVA_x : ∀ r : ℕ, ∀ a ∈ D_a,
      AnalyticOnNhd ℂ (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m r r a) (g1ConeDom V_2) :=
    fun r a ha qt hqt => (hVA_t r (a, qt) ⟨ha, hqt⟩).comp (analyticAt_const.prod analyticAt_id)
  have hV_hom : ∀ r : ℕ, ∀ a ∈ D_a,
      g1ModIsHomog (d - (r : ℤ)) (g1ConeDom V_2)
        (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m r r a) :=
    hG2b.2.2.2.1 V_2 V_B D_a (B μ) (χ μ) (χInv μ) (lam μ) (J μ) d m hV2 hVB hDaStar
      (fun u hu => continuousOn_pi.mpr fun k => fun q hq =>
        ((hχA_f k (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
      (fun u hu q hq => (hV2_map u hu q hq).2.1)
      (fun u hu q hq => (hV2_map u hu q hq).2.2.2)
      (fun u hu q hq => (hNonZero u hu q hq).1)
      (fun r => (hm.2.2.2.1 r).2) hVA_x
      (fun u hu k q hq => (hχA_f k (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
      (fun u hu q hq => (hlamA_f (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
      (fun u hu q hq => (hJA_f (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
  have hV_modA : ∀ a ∈ D_a,
      g1ModIsAnalytic d (g1ConeDom V_2) (g2InteractionEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) := by
    intro a ha
    refine ⟨sg2ConeDom_isOpen hV2, fun _ h c hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
      fun r => ⟨hVA_x r a ha, hV_hom r a ha⟩, fun K hK hKW2 => ?_⟩
    let K_a : Set ℂ := (fun s : ℝ => (s : ℂ) * a) '' Set.Icc (0 : ℝ) 1
    have hKa : IsCompact K_a := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
    have hKaD : K_a ⊆ D_a := by rintro _ ⟨s, hs, rfl⟩; exact hDaStar a ha s hs
    have hKaStar : ∀ b ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * b ∈ K_a := by
      rintro _ ⟨t, ht, rfl⟩ s hs
      refine ⟨s * t, ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩, ?_⟩
      push_cast; ring
    have haKa : a ∈ K_a := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    obtain ⟨M', A', hM', hA', hbd⟩ := hG2b.2.2.2.2 E_μ S_μ D_a V_2 V_B rZ rTheta B χ χInv lam J (fun _ => m)
      {μ} K_a K hS hDa hDaStar hV2 hVB hrZ hrTheta
      (fun μ' hμ' a' ha' => (hB_skew μ' hμ' a' ha').1) hBA hB_gev hχA hχInvA_V2 hlamA hJA
      hχInv_mem hχ_inv hlam0 hJ0
      (fun r p hp => ((hm.2.2.2.1 r).1 p.2 hp.2).comp analyticAt_snd)
      (fun K_μ' K_W' _ _ hKW' hKW'sub => by
        obtain ⟨M0, A0, hM0, hA0, h0⟩ := hm.2.2.2.2 K_W' hKW' hKW'sub
        exact ⟨M0, A0, hM0, hA0, fun _ _ => ⟨hM0, hA0, h0⟩⟩)
      isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hKa hKaD hKaStar hK hKW2
    exact ⟨M', A', hM', hA', (hbd (μ, a) ⟨rfl, haKa⟩).2.2⟩
  -- Initial value S_0(m) = m on g1ConeDom V_1
  have hS0 : g1ModEqOn (g1ConeDom V_1) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m 0) m := by
    intro r qt hqt
    unfold g2TangentEvol g2HalfFormPull g2InteractionEvol g1ModPiece
    obtain ⟨hχ0, hlam00, hJ00⟩ := hInit0 qt.1 (hV2B (hV12 hqt.1))
    rw [hχ0, hlam00, hJ00, one_mul, one_mul]
    exact hG2b.1.2.2 (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m r qt
  -- Analyticity, leading term, and ODE S' = B S on g1ConeDom V_1
  have hS_props : ∀ a ∈ D_a,
      g1ModIsAnalytic d (g1ConeDom V_1) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) ∧
      (∀ qt ∈ g1ConeDom V_1,
        g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a 0 qt.1 qt.2 =
          g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (g1ModPiece m 0) qt) ∧
      (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
        deriv (fun u => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u r qt.1 qt.2) a =
          g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) r qt.1 qt.2) := by
    intro a ha
    have hSA : g1ModIsAnalytic d (g1ConeDom V_1) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) :=
      sg2Pull_modAnalytic hV1
        (fun k q hq => (hχA_f k (a, q) ⟨ha, hV2B (hV12 hq)⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => (hlamA_f (a, q) ⟨ha, hV2B (hV12 hq)⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => (hJA_f (a, q) ⟨ha, hV2B (hV12 hq)⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => (hV1_map a ha q hq).1)
        (fun q hq => (hNonZero a ha q (hV2B (hV12 hq))).1)
        (hV_modA a ha)
    have hLead : ∀ qt ∈ g1ConeDom V_1,
        g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a 0 qt.1 qt.2 =
          g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (g1ModPiece m 0) qt := by
      intro qt _; unfold g2TangentEvol g2HalfFormPull g2InteractionEvol g1ModPiece g2InteractionPrefix; simp
    have hODE_S : ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
        deriv (fun u => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u r qt.1 qt.2) a =
          g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) r qt.1 qt.2 := by
      intro r qt hqt
      have hpull := sg2Pull_deriv hDa hV1 hV2 hV12 hV2B hχA_f hlamA_f hJA_f
        (fun u hu q hq => (hV1_map u hu q hq).1) (fun u hu q hq => (hNonZero u hu q hq).1)
        hODE_flow (hVA_t r) ha hqt
      change deriv (fun u => g2HalfFormPull (χ μ u) (lam μ u) (J μ u)
        (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m r r u) qt) a = _
      rw [hpull]
      have hB_skew_V1 : g2IsTangentSkewOp (g1Tube V_1 rZ rTheta) (B μ a) :=
        sg2B_skew_mono hV1 (hV12.trans hV2B) (hB_skew μ hμ a ha)
      have hdecomp := ((hG2a.1 V_1 rZ rTheta (B μ a) hV1 hrZ hrTheta hB_skew_V1).2.1 d _ hSA).2.2.1 r qt hqt
      rw [hdecomp]
      congr 1
      have hΨ_mem : (χ μ a qt.1, lam μ a qt.1 * qt.2) ∈ g1ConeDom V_2 :=
        ⟨(hV1_map a ha qt.1 hqt.1).1, mul_ne_zero (hNonZero a ha qt.1 (hV2B (hV12 hqt.1))).1 hqt.2⟩
      have hBA_μ : ∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => B μ p.1 (1 - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ g1Tube V_B rZ rTheta) :=
        fun l p hp => AnalyticAt.comp
          (g := fun x : (E_μ × ℂ) × F1PhasePt => B x.1.1 x.1.2 (1 - (l : ℤ)) x.2.1 x.2.2)
          (f := fun x : ℂ × F1PhasePt => ((μ, x.1), x.2))
          (hBA l ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩)
          ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
      have hVderiv := sg2Inter_deriv hG1 hG2b hIntFDeriv hDa hDaStar hV2 hVB hrZ hrTheta
        hBA_μ hχA_f (fun i => (hχInvA_f i).mono (Set.prod_mono Set.Subset.rfl hV2B)) hlamA_f hJA_f
        (fun u hu q hq => (hV2_map u hu q hq).2.1) (fun u hu q hq => (hV2_map u hu q hq).2.2.2)
        (fun u hu q hq => (hNonZero u hu q hq).1) (fun u hu q hq => (hNonZero u hu q hq).2.1)
        (fun k => (hm.2.2.2.1 k).1) r ha hΨ_mem
      unfold g2HalfFormPull
      dsimp only
      rw [hVderiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dIdx _ => ?_
      unfold g2HalfFormPullInv
      dsimp only
      have hinvq : χInv μ a (χ μ a qt.1) = qt.1 := (hV2_map a ha qt.1 (hV12 hqt.1)).2.2.1
      have hJne : J μ a qt.1 ≠ 0 := (hNonZero a ha qt.1 (hV2B (hV12 hqt.1))).2.1
      have hlamne : lam μ a qt.1 ≠ 0 := (hNonZero a ha qt.1 (hV2B (hV12 hqt.1))).1
      rw [hinvq, ← mul_assoc, mul_inv_cancel₀ hJne, one_mul, ← mul_assoc, inv_mul_cancel₀ hlamne, one_mul]
      rfl
    exact ⟨hSA, hLead, hODE_S⟩
  -- Uniqueness via induction on r and sg2Transport_unique_piece!
  have hUniq : ∀ F : ℂ → G1ModForm,
      (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1, AnalyticOnNhd ℂ (fun u => F u r qt.1 qt.2) D_a) →
      (∀ a ∈ D_a, g1ModIsAnalytic d (g1ConeDom V_1) (F a)) →
      g1ModEqOn (g1ConeDom V_1) (F 0) m →
      (∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
        deriv (fun u => F u r qt.1 qt.2) a = g1TangentAct (B μ a) (F a) r qt.1 qt.2) →
      ∀ a ∈ D_a, g1ModEqOn (g1ConeDom V_1) (F a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) := by
    intro F hFt hFx hF0 hFODE
    have hSA_t : ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
        AnalyticOnNhd ℂ (fun u => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u r qt.1 qt.2) D_a := by
      intro r qt hqt u hu
      have hJat := AnalyticAt.comp (g := fun aq : ℂ × G1Q => J μ aq.1 aq.2) (f := fun v : ℂ => (v, qt.1))
        (hJA_f (u, qt.1) ⟨hu, hV2B (hV12 hqt.1)⟩) (analyticAt_id.prod analyticAt_const)
      have hΨat : AnalyticAt ℂ (fun v : ℂ => (v, (χ μ v qt.1, lam μ v qt.1 * qt.2))) u := by
        refine analyticAt_id.prod ((AnalyticAt.pi fun k => ?_).prod ?_)
        · exact AnalyticAt.comp (g := fun aq : ℂ × G1Q => χ μ aq.1 aq.2 k) (f := fun v : ℂ => (v, qt.1))
            (hχA_f k (u, qt.1) ⟨hu, hV2B (hV12 hqt.1)⟩) (analyticAt_id.prod analyticAt_const)
        · exact (AnalyticAt.comp (g := fun aq : ℂ × G1Q => lam μ aq.1 aq.2) (f := fun v : ℂ => (v, qt.1))
            (hlamA_f (u, qt.1) ⟨hu, hV2B (hV12 hqt.1)⟩) (analyticAt_id.prod analyticAt_const)).mul analyticAt_const
      have hΨmem : (u, (χ μ u qt.1, lam μ u qt.1 * qt.2)) ∈ D_a ×ˢ g1ConeDom V_2 :=
        ⟨hu, (hV1_map u hu qt.1 hqt.1).1, mul_ne_zero (hNonZero u hu qt.1 (hV2B (hV12 hqt.1))).1 hqt.2⟩
      exact hJat.mul (AnalyticAt.comp
        (g := fun p : ℂ × G1ModPt => g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m r r p.1 p.2)
        (f := fun v : ℂ => (v, (χ μ v qt.1, lam μ v qt.1 * qt.2)))
        (hVA_t r _ hΨmem) hΨat)
    have hBA0 : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => B μ p.1 1 p.2.1 p.2.2) (D_a ×ˢ g1Tube V_B rZ rTheta) :=
      fun p hp => by
        have h : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => B μ x.1 (1 - ((0 : ℕ) : ℤ)) x.2.1 x.2.2) p :=
          AnalyticAt.comp
            (g := fun x : (E_μ × ℂ) × F1PhasePt => B x.1.1 x.1.2 (1 - ((0 : ℕ) : ℤ)) x.2.1 x.2.2)
            (f := fun x : ℂ × F1PhasePt => ((μ, x.1), x.2))
            (hBA 0 ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩) ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
        simpa only [Nat.cast_zero, sub_zero] using h
    have hB_skew_V1 : ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_1 rZ rTheta) (B μ a) :=
      fun a ha => sg2B_skew_mono hV1 (hV12.trans hV2B) (hB_skew μ hμ a ha)
    have hEq_r : ∀ r : ℕ, ∀ a ∈ D_a, ∀ qt ∈ g1ConeDom V_1,
        F a r qt.1 qt.2 = g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a r qt.1 qt.2 := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        let H : ℂ → G1ModPt → ℂ := fun u qt =>
          F u r qt.1 qt.2 - g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u r qt.1 qt.2
        have hH0 : ∀ a ∈ D_a, ∀ qt ∈ g1ConeDom V_1, H a qt = 0 :=
          sg2Transport_unique_piece hDa hDa0 hDaConv hV1 hVB (hV12.trans hV2B) hrZ hrTheta hBA0
            (fun qt hqt u hu => (hFt r qt hqt u hu).sub (hSA_t r qt hqt u hu))
            (fun a ha qt hqt => ((hFx a ha).2.2.2.1 r).1 qt hqt |>.sub (((hS_props a ha).1.2.2.2.1 r).1 qt hqt))
            (fun qt hqt => by dsimp only [H]; rw [hF0 r qt hqt, hS0 r qt hqt, sub_self])
            (fun a ha qt hqt => by
              dsimp only [H]
              have hd1 := (hFt r qt hqt a ha).differentiableAt
              have hd2 := (hSA_t r qt hqt a ha).differentiableAt
              rw [deriv_fun_sub hd1 hd2, hFODE a ha r qt hqt, (hS_props a ha).2.2 r qt hqt]
              have hdecF := ((hG2a.1 V_1 rZ rTheta (B μ a) hV1 hrZ hrTheta (hB_skew_V1 a ha)).2.1 d (F a) (hFx a ha)).2.2.1 r qt hqt
              have hdecS := ((hG2a.1 V_1 rZ rTheta (B μ a) hV1 hrZ hrTheta (hB_skew_V1 a ha)).2.1 d _ (hS_props a ha).1).2.2.1 r qt hqt
              rw [hdecF, hdecS]
              have hsum_eq : ∑ dIdx ∈ Finset.range r,
                    g2HigherDropOp (B μ a) (dIdx + 1) (g1ModPiece (F a) (r - 1 - dIdx)) qt =
                  ∑ dIdx ∈ Finset.range r,
                    g2HigherDropOp (B μ a) (dIdx + 1)
                      (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) (r - 1 - dIdx)) qt := by
                refine Finset.sum_congr rfl fun dIdx hdIdx => ?_
                have hlt : r - 1 - dIdx < r := by have := Finset.mem_range.mp hdIdx; omega
                exact sg2HigherDropOp_congr (sg2ConeDom_isOpen hV1) (B μ a) (dIdx + 1)
                  (fun w hw => ih (r - 1 - dIdx) hlt a ha w hw) hqt
              rw [hsum_eq, add_sub_add_right_eq_sub]
              -- g2LeadingL0 is linear in its function argument!
              unfold g2LeadingL0
              have hfA := ((hFx a ha).2.2.2.1 r).1 qt hqt
              have hsA := (((hS_props a ha).1.2.2.2.1 r).1 qt hqt)
              have hsubD : ∀ v : G1ModPt, sg2DirD v (fun x => F a r x.1 x.2 -
                    g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a r x.1 x.2) qt =
                  sg2DirD v (g1ModPiece (F a) r) qt -
                    sg2DirD v (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) r) qt := by
                intro v
                change fderiv ℂ (fun x => g1ModPiece (F a) r x -
                    g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) r x) qt v = _
                rw [fderiv_fun_sub hfA.differentiableAt hsA.differentiableAt]; rfl
              rw [sg2ModDq_eq, sg2ModDq_eq, sg2ModDt_eq, hsubD, hsubD, hsubD]
              unfold g1ModPiece; ring)
        intro a ha qt hqt
        exact sub_eq_zero.mp (hH0 a ha qt hqt)
    intro a ha r qt hqt
    exact hEq_r r a ha qt hqt
  exact ⟨hS0, hS_props, hUniq⟩

private lemma sg2Part3b
    (hG1 : T_g_1_local_model_v1) (hG2a : T_g_2a_leading_and_conj_v1)
    (hG2b : T_g_2b_inter_engine_v1) (hIntFDeriv : T_holo_interval_integral_fderiv)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hS : IsOpen S_μ) (hDaConv : Convex ℝ D_a) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B μ a))
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hFlow : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hlamA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B)) :
    ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (c : ℂ) (m₁ m₂ : G1ModForm),
      g1ModIsAnalytic d (g1ConeDom V_2) m₁ → g1ModIsAnalytic d (g1ConeDom V_2) m₂ →
      g1ModEqOn (g1ConeDom V_1)
        (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1ModAdd m₁ m₂) a)
        (g1ModAdd (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₁ a)
          (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₂ a)) ∧
      g1ModEqOn (g1ConeDom V_1)
        (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1ModSmul c m₁) a)
        (g1ModSmul c (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₁ a)) := by
  intro μ hμ a ha d c m₁ m₂ hm₁ hm₂
  obtain ⟨hDa, _hDa0, hDaStar, _hV0, hV1, hV2, hVB, _hV01, hV12, hV2B, hχA_f, hχInvA_f,
    hlamA_f, hJA_f, _hV0_map, hV1_map, hV2_map, hNonZero, _hInit0, _hODE_flow⟩ := hFlow μ hμ
  have hModAddA : ∀ (V : Set G1Q) {f₁ f₂ : G1ModForm},
      g1ModIsAnalytic d (g1ConeDom V) f₁ → g1ModIsAnalytic d (g1ConeDom V) f₂ →
      g1ModIsAnalytic d (g1ConeDom V) (g1ModAdd f₁ f₂) := by
    intro V f₁ f₂ hf₁ hf₂
    refine ⟨hf₁.1, hf₁.2.1, hf₁.2.2.1, fun r => ⟨fun qt hqt => ((hf₁.2.2.2.1 r).1 qt hqt).add ((hf₂.2.2.2.1 r).1 qt hqt),
      fun qt hqt u hu => by
        change f₁ r qt.1 (u * qt.2) + f₂ r qt.1 (u * qt.2) = u ^ (d - (r : ℤ)) * (f₁ r qt.1 qt.2 + f₂ r qt.1 qt.2)
        have h1 := (hf₁.2.2.2.1 r).2 qt hqt u hu
        have h2 := (hf₂.2.2.2.1 r).2 qt hqt u hu
        unfold g1ModPiece at h1 h2; dsimp only at h1 h2
        rw [h1, h2]; ring⟩,
      fun K hK hKW => by
        obtain ⟨M1, A1, hM1, hA1, h1⟩ := hf₁.2.2.2.2 K hK hKW
        obtain ⟨M2, A2, hM2, hA2, h2⟩ := hf₂.2.2.2.2 K hK hKW
        refine ⟨M1 + M2, max A1 A2, by positivity, lt_max_of_lt_left hA1, fun r qt hqt => ?_⟩
        unfold g1ModAdd
        calc ‖f₁ r qt.1 qt.2 + f₂ r qt.1 qt.2‖ ≤ ‖f₁ r qt.1 qt.2‖ + ‖f₂ r qt.1 qt.2‖ := norm_add_le _ _
          _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add (h1 r qt hqt) (h2 r qt hqt)
          _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by
                have hA1m := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r
                have hA2m := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r
                gcongr
          _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩
  have hModSmulA : ∀ (V : Set G1Q) {f₁ : G1ModForm},
      g1ModIsAnalytic d (g1ConeDom V) f₁ →
      g1ModIsAnalytic d (g1ConeDom V) (g1ModSmul c f₁) := by
    intro V f₁ hf₁
    refine ⟨hf₁.1, hf₁.2.1, hf₁.2.2.1, fun r => ⟨fun qt hqt => analyticAt_const.mul ((hf₁.2.2.2.1 r).1 qt hqt),
      fun qt hqt u hu => by
        change c * f₁ r qt.1 (u * qt.2) = u ^ (d - (r : ℤ)) * (c * f₁ r qt.1 qt.2)
        have h1 := (hf₁.2.2.2.1 r).2 qt hqt u hu
        unfold g1ModPiece at h1; dsimp only at h1
        rw [h1]; ring⟩,
      fun K hK hKW => by
        obtain ⟨M1, A1, hM1, hA1, h1⟩ := hf₁.2.2.2.2 K hK hKW
        refine ⟨‖c‖ * M1, A1, by positivity, hA1, fun r qt hqt => ?_⟩
        unfold g1ModSmul; rw [norm_mul]
        calc ‖c‖ * ‖f₁ r qt.1 qt.2‖ ≤ ‖c‖ * (M1 * A1 ^ r * (r.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (h1 r qt hqt) (norm_nonneg _)
          _ = ‖c‖ * M1 * A1 ^ r * (r.factorial : ℝ) := by ring⟩
  have h3a := sg2Part3a hG1 hG2a hG2b hIntFDeriv hS hDaConv hrZ hrTheta hB_skew hBA hB_gev hFlow hχA hχInvA hlamA hJA
  have h1 := h3a μ hμ d m₁ hm₁
  have h2 := h3a μ hμ d m₂ hm₂
  have hadd := h3a μ hμ d (g1ModAdd m₁ m₂) (hModAddA V_2 hm₁ hm₂)
  have hsmul := h3a μ hμ d (g1ModSmul c m₁) (hModSmulA V_2 hm₁)
  have hSA_t : ∀ (m : G1ModForm), g1ModIsAnalytic d (g1ConeDom V_2) m →
      ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
        AnalyticOnNhd ℂ (fun u => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u r qt.1 qt.2) D_a := by
    intro m hm r qt hqt
    have hVjoint := hG2b.2.2.1 E_μ S_μ D_a V_2 V_B rZ rTheta B χ χInv lam J (fun _ => m)
      hS hDa hDaStar hV2 hVB hrZ hrTheta hBA hχA (fun i => (hχInvA i).mono (Set.prod_mono Set.Subset.rfl hV2B))
      hlamA hJA
      (fun μ' hμ' u hu q hq => ((hFlow μ' hμ').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu q hq).2.1)
      (fun μ' hμ' u hu q hq => ((hFlow μ' hμ').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu q hq).2.2.2)
      (fun μ' hμ' u hu q hq => ((hFlow μ' hμ').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu q hq).1)
      (fun μ' hμ' u hu q hq => ((hFlow μ' hμ').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu q hq).2.1)
      (fun k p hp => ((hm.2.2.2.1 k).1 p.2 hp.2).comp analyticAt_snd) r
    intro u hu
    have hJat := AnalyticAt.comp (g := fun aq : ℂ × G1Q => J μ aq.1 aq.2) (f := fun v : ℂ => (v, qt.1))
      (hJA_f (u, qt.1) ⟨hu, hV2B (hV12 hqt.1)⟩) (analyticAt_id.prod analyticAt_const)
    have hΨat : AnalyticAt ℂ (fun v : ℂ => ((μ, v), (χ μ v qt.1, lam μ v qt.1 * qt.2))) u := by
      refine (analyticAt_const.prod analyticAt_id).prod ((AnalyticAt.pi fun k => ?_).prod ?_)
      · exact AnalyticAt.comp (g := fun aq : ℂ × G1Q => χ μ aq.1 aq.2 k) (f := fun v : ℂ => (v, qt.1))
          (hχA_f k (u, qt.1) ⟨hu, hV2B (hV12 hqt.1)⟩) (analyticAt_id.prod analyticAt_const)
      · exact (AnalyticAt.comp (g := fun aq : ℂ × G1Q => lam μ aq.1 aq.2) (f := fun v : ℂ => (v, qt.1))
          (hlamA_f (u, qt.1) ⟨hu, hV2B (hV12 hqt.1)⟩) (analyticAt_id.prod analyticAt_const)).mul analyticAt_const
    have hΨmem : ((μ, u), (χ μ u qt.1, lam μ u qt.1 * qt.2)) ∈ (S_μ ×ˢ D_a) ×ˢ g1ConeDom V_2 :=
      ⟨⟨hμ, hu⟩, (hV1_map u hu qt.1 hqt.1).1, mul_ne_zero (hNonZero u hu qt.1 (hV2B (hV12 hqt.1))).1 hqt.2⟩
    exact hJat.mul (AnalyticAt.comp
      (g := fun x : (E_μ × ℂ) × G1ModPt => g2InteractionPrefix (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1) m r r x.1.2 x.2)
      (f := fun v : ℂ => ((μ, v), (χ μ v qt.1, lam μ v qt.1 * qt.2)))
      (hVjoint _ hΨmem) hΨat)
  have hB_ana_V1 : ∀ u ∈ D_a, f1ZIsAnalytic 1 (g1Tube V_1 rZ rTheta) (B μ u) :=
    fun u hu => sg2B_ana_mono hV1 (hV12.trans hV2B) (hB_skew μ hμ u hu).1
  have hG1_V1 := hG1.2.2.2.1 V_1 rZ rTheta hV1 hrZ hrTheta
  constructor
  · have hEq := hadd.2.2
      (fun u => g1ModAdd (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₁ u)
        (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₂ u))
      (fun r qt hqt u hu => (hSA_t m₁ hm₁ r qt hqt u hu).add (hSA_t m₂ hm₂ r qt hqt u hu))
      (fun u hu => hModAddA V_1 (h1.2.1 u hu).1 (h2.2.1 u hu).1)
      (fun r qt hqt => by unfold g1ModAdd; rw [h1.1 r qt hqt, h2.1 r qt hqt])
      (fun u hu r qt hqt => by
        unfold g1ModAdd
        rw [deriv_fun_add (hSA_t m₁ hm₁ r qt hqt u hu).differentiableAt (hSA_t m₂ hm₂ r qt hqt u hu).differentiableAt,
          (h1.2.1 u hu).2.2 r qt hqt, (h2.2.1 u hu).2.2 r qt hqt]
        exact (hG1_V1.2.2.2.2.2.1 1 d (B μ u) _ _ (hB_ana_V1 u hu) (h1.2.1 u hu).1 (h2.2.1 u hu).1 (r + 1) qt hqt).symm)
      a ha
    exact fun r qt hqt => (hEq r qt hqt).symm
  · have hEq := hsmul.2.2
      (fun u => g1ModSmul c (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₁ u))
      (fun r qt hqt u hu => analyticAt_const.mul (hSA_t m₁ hm₁ r qt hqt u hu))
      (fun u hu => hModSmulA V_1 (h1.2.1 u hu).1)
      (fun r qt hqt => by unfold g1ModSmul; rw [h1.1 r qt hqt])
      (fun u hu r qt hqt => by
        unfold g1ModSmul
        rw [deriv_const_mul c (hSA_t m₁ hm₁ r qt hqt u hu).differentiableAt, (h1.2.1 u hu).2.2 r qt hqt]
        exact (hG1_V1.2.2.2.2.2.2.1 1 d c (B μ u) _ (hB_ana_V1 u hu) (h1.2.1 u hu).1 (r + 1) qt hqt).symm)
      a ha
    exact fun r qt hqt => (hEq r qt hqt).symm

private lemma sg2Part3c
    (hG2b : T_g_2b_inter_engine_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hS : IsOpen S_μ) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B μ a))
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hFlow : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hlamA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B)) :
    ∀ (d : ℤ) (m : E_μ → G1ModForm),
      (∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_2) (m μ)) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2)) →
      (∀ (K_μ : Set E_μ) (K_W2 : Set G1ModPt),
        IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W2 → K_W2 ⊆ g1ConeDom V_2 →
        ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W2 m M A) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1ModPt =>
          g2TangentEvol (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) (m p.1.1) p.1.2 r p.2.1 p.2.2)
        ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1)) ∧
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W1 : Set G1ModPt),
        IsCompact K_μ → K_μ ⊆ S_μ →
        IsCompact K_a → K_a ⊆ D_a → (∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a) →
        IsCompact K_W1 → K_W1 ⊆ g1ConeDom V_1 →
        ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W1
          (fun p => g2TangentEvol (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) (m p.1) p.2) M' A') := by
  intro d m _hm_ana hmA hm_gev
  by_cases hSne : S_μ.Nonempty
  · obtain ⟨μ0, hμ0⟩ := hSne
    obtain ⟨hDa, _hDa0, hDaStar, _hV0, _hV1, hV2, hVB, _hV01, hV12, hV2B, _, _, _, _, _, _, _, _, _, _⟩ := hFlow μ0 hμ0
    have hχInv_mem : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_2, χInv μ a q ∈ V_B := fun μ hμ a ha q hq =>
      ((hFlow μ hμ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).2.1
    have hχ_inv : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_2, χ μ a (χInv μ a q) = q := fun μ hμ a ha q hq =>
      ((hFlow μ hμ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).2.2.2
    have hlam0 : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_B, lam μ a q ≠ 0 := fun μ hμ a ha q hq =>
      ((hFlow μ hμ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).1
    have hJ0 : ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ q ∈ V_B, J μ a q ≠ 0 := fun μ hμ a ha q hq =>
      ((hFlow μ hμ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha q hq).2.1
    have hχInvA_V2 : ∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_2) :=
      fun i => (hχInvA i).mono (Set.prod_mono Set.Subset.rfl hV2B)
    have hVA := hG2b.2.2.1 E_μ S_μ D_a V_2 V_B rZ rTheta B χ χInv lam J m
      hS hDa hDaStar hV2 hVB hrZ hrTheta hBA hχA hχInvA_V2 hlamA hJA
      hχInv_mem hχ_inv hlam0 hJ0 hmA
    have hΨ_ana : ∀ p ∈ (S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1,
        AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => (x.1, (χ x.1.1 x.1.2 x.2.1, lam x.1.1 x.1.2 x.2.1 * x.2.2))) p := by
      intro p hp
      have hpVB : (p.1, p.2.1) ∈ (S_μ ×ˢ D_a) ×ˢ V_B := ⟨hp.1, hV2B (hV12 hp.2.1)⟩
      refine analyticAt_fst.prod ((AnalyticAt.pi fun k => ?_).prod ?_)
      · exact AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => χ x.1.1 x.1.2 x.2 k)
          (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
          (hχA k _ hpVB) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
      · exact (AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => lam x.1.1 x.1.2 x.2)
          (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
          (hlamA _ hpVB) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).mul
          (analyticAt_snd.comp analyticAt_snd)
    have hΨ_mem : ∀ p ∈ (S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1,
        (χ p.1.1 p.1.2 p.2.1, lam p.1.1 p.1.2 p.2.1 * p.2.2) ∈ g1ConeDom V_2 := fun p hp =>
      ⟨((hFlow p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 hp.1.2 p.2.1 hp.2.1).1,
       mul_ne_zero (hlam0 p.1.1 hp.1.1 p.1.2 hp.1.2 p.2.1 (hV2B (hV12 hp.2.1))) hp.2.2⟩
    refine ⟨fun r p hp => ?_, fun K_μ K_a K_W1 hKμ hKμS hKa hKaD hKaStar hKW1 hKW1sub => ?_⟩
    · have hJat := AnalyticAt.comp (g := fun x : (E_μ × ℂ) × G1Q => J x.1.1 x.1.2 x.2)
        (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
        (hJA _ ⟨hp.1, hV2B (hV12 hp.2.1)⟩) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
      exact hJat.mul (AnalyticAt.comp
        (g := fun x : (E_μ × ℂ) × G1ModPt =>
          g2InteractionPrefix (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1) (m x.1.1) r r x.1.2 x.2)
        (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, (χ x.1.1 x.1.2 x.2.1, lam x.1.1 x.1.2 x.2.1 * x.2.2)))
        (hVA r _ ⟨hp.1, hΨ_mem p hp⟩) (hΨ_ana p hp))
    · let K_all : Set ((E_μ × ℂ) × G1ModPt) := (K_μ ×ˢ K_a) ×ˢ K_W1
      have hKall : IsCompact K_all := (hKμ.prod hKa).prod hKW1
      have hKall_sub : K_all ⊆ (S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1 := Set.prod_mono (Set.prod_mono hKμS hKaD) hKW1sub
      let Ψ2 : (E_μ × ℂ) × G1ModPt → G1ModPt := fun x => (χ x.1.1 x.1.2 x.2.1, lam x.1.1 x.1.2 x.2.1 * x.2.2)
      have hΨ2_cont : ContinuousOn Ψ2 K_all := fun x hx =>
        (analyticAt_snd.comp (hΨ_ana x (hKall_sub hx))).continuousAt.continuousWithinAt
      have hKW2 : IsCompact (Ψ2 '' K_all) := hKall.image_of_continuousOn hΨ2_cont
      have hKW2_sub : Ψ2 '' K_all ⊆ g1ConeDom V_2 := by
        rintro _ ⟨x, hx, rfl⟩; exact hΨ_mem x (hKall_sub hx)
      obtain ⟨M_V, A_V, hMV, hAV, hVbd⟩ := hG2b.2.2.2.2 E_μ S_μ D_a V_2 V_B rZ rTheta B χ χInv lam J m
        K_μ K_a (Ψ2 '' K_all) hS hDa hDaStar hV2 hVB hrZ hrTheta
        (fun μ hμ a ha => (hB_skew μ hμ a ha).1) hBA hB_gev hχA hχInvA_V2 hlamA hJA
        hχInv_mem hχ_inv hlam0 hJ0 hmA hm_gev hKμ hKμS hKa hKaD hKaStar hKW2 hKW2_sub
      by_cases hKne : K_all.Nonempty
      · have hJ_cont : ContinuousOn (fun x : (E_μ × ℂ) × G1ModPt => ‖J x.1.1 x.1.2 x.2.1‖) K_all :=
          fun x hx => (AnalyticAt.comp (g := fun y : (E_μ × ℂ) × G1Q => J y.1.1 y.1.2 y.2)
            (f := fun y : (E_μ × ℂ) × G1ModPt => (y.1, y.2.1))
            (hJA _ ⟨(hKall_sub hx).1, hV2B (hV12 (hKall_sub hx).2.1)⟩)
            (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))).continuousAt.norm.continuousWithinAt
        obtain ⟨xMax, _, hxMax⟩ := hKall.exists_isMaxOn hKne hJ_cont
        let M_J : ℝ := ‖J xMax.1.1 xMax.1.2 xMax.2.1‖
        refine ⟨M_J * M_V, A_V, by positivity, hAV, fun p hp => ⟨by positivity, hAV, fun r qt hqt => ?_⟩⟩
        change ‖J p.1 p.2 qt.1 * g2InteractionEvol (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) (m p.1) p.2 r
          (χ p.1 p.2 qt.1) (lam p.1 p.2 qt.1 * qt.2)‖ ≤ _
        rw [norm_mul]
        calc ‖J p.1 p.2 qt.1‖ * ‖g2InteractionEvol (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) (m p.1) p.2 r
              (χ p.1 p.2 qt.1) (lam p.1 p.2 qt.1 * qt.2)‖
            ≤ M_J * (M_V * A_V ^ r * (r.factorial : ℝ)) :=
              mul_le_mul (hxMax (show (p, qt) ∈ K_all from ⟨hp, hqt⟩))
                ((hVbd p hp).2.2 r (Ψ2 (p, qt)) ⟨(p, qt), ⟨hp, hqt⟩, rfl⟩)
                (norm_nonneg _) (norm_nonneg _)
          _ = M_J * M_V * A_V ^ r * (r.factorial : ℝ) := by ring
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨0, 1, le_rfl, zero_lt_one, fun p hp => ⟨le_rfl, zero_lt_one, fun _ qt hqt => ?_⟩⟩
        have hmem : (p, qt) ∈ K_all := ⟨hp, hqt⟩
        rw [hKne] at hmem; exact False.elim hmem
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    refine ⟨fun _ p hp => False.elim (by have h := hp.1.1; rw [hSne] at h; exact h),
      fun _ _ _ _ hKμS _ _ _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun p hp =>
        False.elim (by have h := hKμS hp.1; rw [hSne] at h; exact h)⟩⟩

/-! ### 5C. Part 3d: Two-Sided Analytic Reverse Inverse `S_a^{-1}` -/

private lemma sg2HigherDropOp_smul (c : ℂ) (B : F1ZSym) (Δ : ℕ) (g : G1ModPt → ℂ) (qt : G1ModPt) :
    g2HigherDropOp (f1ZSmul c B) Δ g qt = c * g2HigherDropOp B Δ g qt := by
  unfold g2HigherDropOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  dsimp only
  have htc : g1SymTaylorCoeff 1 (f1ZSmul c B) l h ![b0, Δ + 1 - l - h - b0] qt.1 =
      c * g1SymTaylorCoeff 1 B l h ![b0, Δ + 1 - l - h - b0] qt.1 := by
    unfold g1SymTaylorCoeff f1ZPiece f1ZSmul
    have hsm : ∀ (v : F1PhasePt) (k : ℕ) (f : F1PhasePt → ℂ),
        (sg2DirD v)^[k] (fun z => c * f z) = fun z => c * (sg2DirD v)^[k] f z := by
      intro v k
      induction k with
      | zero => intro f; rfl
      | succ k ih =>
        intro f
        funext x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih f]
        change fderiv ℂ (c • (sg2DirD v)^[k] f) x v = _
        by_cases hd : DifferentiableAt ℂ ((sg2DirD v)^[k] f) x
        · rw [fderiv_const_smul hd]; rfl
        · by_cases hc0 : c = 0
          · subst hc0; simp [sg2DirD]
          · have hnd : ¬ DifferentiableAt ℂ (c • (sg2DirD v)^[k] f) x := by
              intro h1
              have h2 := h1.const_smul c⁻¹
              have hfun : (c⁻¹ • (c • (sg2DirD v)^[k] f)) = (sg2DirD v)^[k] f := by
                funext z; simp only [Pi.smul_apply, smul_eq_mul]
                rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
              rw [hfun] at h2; exact hd h2
            rw [fderiv_zero_of_not_differentiableAt hnd]
            simp only [zero_apply, sg2DirD, fderiv_zero_of_not_differentiableAt hd, mul_zero]
    simp only [sg2DY_eq, sg2DP_eq]
    rw [hsm, hsm, hsm]; ring
  rw [htc, mul_assoc]

private lemma sg2RevInter_eq_pull
    (hG2b : T_g_2b_inter_engine_v1)
    {D_a : Set ℂ} {V_n V_2 V_B : Set G1Q}
    (_hDa : IsOpen D_a) (hDaConv : Convex ℝ D_a)
    (hVn : IsOpen V_n) (hV2 : IsOpen V_2) (hVB : IsOpen V_B)
    (hVn2 : V_n ⊆ V_2) (hV2B : V_2 ⊆ V_B)
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χ aq.1 aq.2 i) (D_a ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χInv aq.1 aq.2 i) (D_a ×ˢ V_B))
    (hV2_map : ∀ a ∈ D_a, ∀ q ∈ V_2, χ a q ∈ V_B ∧ χInv a q ∈ V_B ∧ χInv a (χ a q) = q ∧ χ a (χInv a q) = q)
    (hNonZero : ∀ a ∈ D_a, ∀ q ∈ V_B, lam a q ≠ 0 ∧ J a q ≠ 0)
    {a0 : ℂ} (ha0 : a0 ∈ D_a) (n : G1ModForm) :
    let V_n' : Set G1Q := {q' ∈ V_n | χ a0 q' ∈ V_2}
    let ntilde : G1ModForm := fun r q t => g2HalfFormPullInv (χInv a0) (lam a0) (J a0) (g1ModPiece n r) (q, t)
    ∀ (r : ℕ) (u : ℂ), a0 - u ∈ D_a → ∀ qt' ∈ g1ConeDom V_n',
      g2InteractionPrefix (g2RevOp B a0) (g2RevChi χ χInv a0) (g2RevChiInv χ χInv a0)
        (g2RevLam χ χInv lam a0) (g2RevJ χ χInv J a0) n r r u qt' =
      g2HalfFormPull (χ a0) (lam a0) (J a0)
        (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
          (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde r r u) qt' := by
  intro V_n' ntilde r
  have hχ_cont : ∀ v ∈ D_a, ContinuousOn (χ v) V_B := fun v hv =>
    continuousOn_pi.mpr fun k q hq =>
      ((hχA k (v, q) ⟨hv, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hχInv_cont : ContinuousOn (χInv a0) V_B :=
    continuousOn_pi.mpr fun k q hq =>
      ((hχInvA k (a0, q) ⟨ha0, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hVn'_open : IsOpen V_n' :=
    ((hχ_cont a0 ha0).mono (hVn2.trans hV2B)).isOpen_inter_preimage hVn hV2
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro u hu qt' hqt'
    have hq'_V2 : qt'.1 ∈ V_2 := hVn2 hqt'.1.1
    have hχq'_V2 : χ a0 qt'.1 ∈ V_2 := hqt'.1.2
    have hinvq' : χInv a0 (χ a0 qt'.1) = qt'.1 := (hV2_map a0 ha0 qt'.1 hq'_V2).2.2.1
    have hJa0_ne : J a0 qt'.1 ≠ 0 := (hNonZero a0 ha0 qt'.1 (hV2B hq'_V2)).2
    have hlama0_ne : lam a0 qt'.1 ≠ 0 := (hNonZero a0 ha0 qt'.1 (hV2B hq'_V2)).1
    cases r with
    | zero =>
      simp only [g2InteractionPrefix, ↓reduceIte, g2HalfFormPull, g2HalfFormPullInv, ntilde, g1ModPiece]
      rw [hinvq', ← mul_assoc, mul_inv_cancel₀ hJa0_ne, one_mul, ← mul_assoc, inv_mul_cancel₀ hlama0_ne, one_mul]
    | succ r =>
      unfold g2HalfFormPull
      rw [hG2b.1.2.1, hG2b.1.2.1]
      rw [mul_add, ← intervalIntegral.integral_const_mul]
      have hbase : n (r + 1) qt'.1 qt'.2 =
          J a0 qt'.1 * ntilde (r + 1) (χ a0 qt'.1) (lam a0 qt'.1 * qt'.2) := by
        unfold ntilde g2HalfFormPullInv g1ModPiece
        dsimp only
        rw [hinvq', ← mul_assoc, mul_inv_cancel₀ hJa0_ne, one_mul, ← mul_assoc, inv_mul_cancel₀ hlama0_ne, one_mul]
      rw [hbase]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hsu : a0 - (s : ℂ) * u ∈ D_a := by
        have hcomb : a0 - (s : ℂ) * u = (1 - s) • a0 + s • (a0 - u) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [hcomb]
        exact hDaConv ha0 hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hmul_comm : J a0 qt'.1 * (u * ∑ d ∈ Finset.range (r + 1),
          g2HalfFormPullInv (χInv (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
            (g2HigherDropOp (g2RevOp B a0 ((s : ℂ) * u)) (d + 1)
              (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
                (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
                  (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u))))
            (χ a0 qt'.1, lam a0 qt'.1 * qt'.2)) =
          u * ∑ d ∈ Finset.range (r + 1),
            J a0 qt'.1 * g2HalfFormPullInv (χInv (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
              (g2HigherDropOp (g2RevOp B a0 ((s : ℂ) * u)) (d + 1)
                (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
                  (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
                    (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u))))
              (χ a0 qt'.1, lam a0 qt'.1 * qt'.2) := by
        rw [← Finset.mul_sum]; ring
      rw [hmul_comm]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      let q1 : G1Q := χInv (a0 - (s : ℂ) * u) (χ a0 qt'.1)
      have hq1_VB : q1 ∈ V_B := (hV2_map _ hsu _ hχq'_V2).2.1
      have hχq1 : χ (a0 - (s : ℂ) * u) q1 = χ a0 qt'.1 := (hV2_map _ hsu _ hχq'_V2).2.2.2
      have hrev_q1 : χInv a0 (χ (a0 - (s : ℂ) * u) q1) = qt'.1 := by rw [hχq1, hinvq']
      have hlam_q1_ne : lam (a0 - (s : ℂ) * u) q1 ≠ 0 := (hNonZero _ hsu q1 hq1_VB).1
      have hJ_q1_ne : J (a0 - (s : ℂ) * u) q1 ≠ 0 := (hNonZero _ hsu q1 hq1_VB).2
      -- Open nbhd O_u of q1 in V_B where χ (a0 - su) w ∈ V_2 and χInv a0 (χ (a0 - su) w) ∈ V_n'!
      let O_u : Set G1Q := {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2 ∧ χInv a0 (χ (a0 - (s : ℂ) * u) w) ∈ V_n'}
      have hOu_open : IsOpen O_u := by
        have hO1 : IsOpen {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2} :=
          (hχ_cont _ hsu).isOpen_inter_preimage hVB hV2
        have hcomp_cont : ContinuousOn (fun w => χInv a0 (χ (a0 - (s : ℂ) * u) w))
            {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2} :=
          hχInv_cont.comp ((hχ_cont _ hsu).mono fun _ hw => hw.1) (fun _ hw => hV2B hw.2)
        have hO2 := hcomp_cont.isOpen_inter_preimage hO1 hVn'_open
        have heq : O_u = {w ∈ {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2} | χInv a0 (χ (a0 - (s : ℂ) * u) w) ∈ V_n'} := by
          ext w; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
        rw [heq]; exact hO2
      have hq1_Ou : q1 ∈ O_u := ⟨hq1_VB, by rw [hχq1]; exact hχq'_V2, by rw [hrev_q1]; exact hqt'.1⟩
      have hEq_O : Set.EqOn
          (g2HalfFormPull (g2RevChi χ χInv a0 ((s : ℂ) * u))
            (g2RevLam χ χInv lam a0 ((s : ℂ) * u)) (g2RevJ χ χInv J a0 ((s : ℂ) * u))
            (g2InteractionPrefix (g2RevOp B a0) (g2RevChi χ χInv a0) (g2RevChiInv χ χInv a0)
              (g2RevLam χ χInv lam a0) (g2RevJ χ χInv J a0) n (r - d) (r - d) ((s : ℂ) * u)))
          (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
            (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
              (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u)))
          (g1ConeDom O_u) := by
        intro w hw
        let q'' : G1Q := χInv a0 (χ (a0 - (s : ℂ) * u) w.1)
        have hq''_Vn' : q'' ∈ V_n' := hw.1.2.2
        have hq''_VB : q'' ∈ V_B := hV2B (hVn2 hq''_Vn'.1)
        have hχa0_q'' : χ a0 q'' = χ (a0 - (s : ℂ) * u) w.1 := (hV2_map a0 ha0 _ hw.1.2.1).2.2.2
        have hlam_q''_ne : lam a0 q'' ≠ 0 := (hNonZero a0 ha0 q'' hq''_VB).1
        have hJ_q''_ne : J a0 q'' ≠ 0 := (hNonZero a0 ha0 q'' hq''_VB).2
        have hlam_w_ne : lam (a0 - (s : ℂ) * u) w.1 ≠ 0 := (hNonZero _ hsu w.1 hw.1.1).1
        have ht''_ne : (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (inv_ne_zero hlam_q''_ne) hlam_w_ne) hw.2
        have hih := ih (r - d) (by omega) ((s : ℂ) * u) hsu (q'', (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2)
          ⟨hq''_Vn', ht''_ne⟩
        change (g2RevJ χ χInv J a0 ((s : ℂ) * u) w.1) *
            g2InteractionPrefix (g2RevOp B a0) (g2RevChi χ χInv a0) (g2RevChiInv χ χInv a0)
              (g2RevLam χ χInv lam a0) (g2RevJ χ χInv J a0) n (r - d) (r - d) ((s : ℂ) * u)
              (q'', (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2) = _
        rw [hih]
        unfold g2HalfFormPull g2RevJ
        dsimp only
        rw [hχa0_q'']
        have ht_eq : lam a0 q'' * ((lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2) =
            lam (a0 - (s : ℂ) * u) w.1 * w.2 := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hlam_q''_ne, one_mul]
        rw [ht_eq]
        have hJ_eq : (J a0 q'')⁻¹ * J (a0 - (s : ℂ) * u) w.1 * J a0 q'' = J (a0 - (s : ℂ) * u) w.1 := by
          rw [mul_comm ((J a0 q'')⁻¹), mul_assoc, inv_mul_cancel₀ hJ_q''_ne, mul_one]
        rw [← mul_assoc, hJ_eq]
      have ht1_eq : (g2RevLam χ χInv lam a0 ((s : ℂ) * u) q1)⁻¹ * qt'.2 =
          (lam (a0 - (s : ℂ) * u) q1)⁻¹ * (lam a0 qt'.1 * qt'.2) := by
        unfold g2RevLam; rw [hrev_q1, mul_inv, inv_inv]; ring
      have hJ1_eq : (g2RevJ χ χInv J a0 ((s : ℂ) * u) q1)⁻¹ = J a0 qt'.1 * (J (a0 - (s : ℂ) * u) q1)⁻¹ := by
        unfold g2RevJ; rw [hrev_q1, mul_inv, inv_inv, mul_comm]
      have ht1_ne : (lam (a0 - (s : ℂ) * u) q1)⁻¹ * (lam a0 qt'.1 * qt'.2) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hlam_q1_ne) (mul_ne_zero hlama0_ne hqt'.2)
      unfold g2HalfFormPullInv g2RevChiInv
      dsimp only
      change (g2RevJ χ χInv J a0 ((s : ℂ) * u) q1)⁻¹ * _ =
        J a0 qt'.1 * ((J (a0 - (s : ℂ) * u) q1)⁻¹ * _)
      rw [hJ1_eq, ht1_eq, mul_assoc]
      congr 2
      exact sg2HigherDropOp_congr (sg2ConeDom_isOpen hOu_open) _ (d + 1) hEq_O ⟨hq1_Ou, ht1_ne⟩

private lemma sg2Part3d
    (hG1 : T_g_1_local_model_v1) (hG2b : T_g_2b_inter_engine_v1) (hIntFDeriv : T_holo_interval_integral_fderiv)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hDaConv : Convex ℝ D_a) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B μ a))
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hFlow : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) :
    (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (n : G1ModForm),
      g1ModIsAnalytic d (g1ConeDom V_1) n →
      g1ModIsAnalytic d (g1ConeDom V_0) (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a n)) ∧
    (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (m : G1ModForm),
      g1ModIsAnalytic d (g1ConeDom V_2) m →
      g1ModIsAnalytic d (g1ConeDom V_1) (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a m) ∧
      g1ModEqOn (g1ConeDom V_0)
        (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a
          (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) m ∧
      g1ModEqOn (g1ConeDom V_0)
        (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ)
          (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a m) a) m) := by
  -- Helper: for any open V_n ⊆ V_2 and W_dom ⊆ {q ∈ V_2 | χInv μ a0 q ∈ V_n}, SInv = W̃_{a0}(U_{a0}^{-1} n) on W_dom!
  have hSInv_core : ∀ μ ∈ S_μ, ∀ a0 ∈ D_a, ∀ (V_n W_dom : Set G1Q) (d : ℤ) (n : G1ModForm),
      IsOpen V_n → V_n ⊆ V_2 → IsOpen W_dom → W_dom ⊆ V_2 →
      (∀ q ∈ W_dom, χInv μ a0 q ∈ V_n) →
      g1ModIsAnalytic d (g1ConeDom V_n) n →
      let ntilde : G1ModForm := fun r q t => g2HalfFormPullInv (χInv μ a0) (lam μ a0) (J μ a0) (g1ModPiece n r) (q, t)
      let Wtilde : ℂ → G1ModForm := g2InteractionEvol (g2RevOp (B μ) a0) (fun v => χ μ (a0 - v))
        (fun v => χInv μ (a0 - v)) (fun v => lam μ (a0 - v)) (fun v => J μ (a0 - v)) ntilde
      g1ModEqOn (g1ConeDom W_dom) (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a0 n) (Wtilde a0) ∧
      g1ModIsAnalytic d (g1ConeDom W_dom) (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a0 n) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => Wtilde p.1 r p.2.1 p.2.2)
        ({u : ℂ | a0 - u ∈ D_a} ×ˢ g1ConeDom W_dom)) := by
    intro μ hμ a0 ha0 V_n W_dom d n hVn hVn2 hWdom hW2 hWmap hn ntilde Wtilde
    obtain ⟨hDa, hDa0, _hDaStar, _hV0, _hV1, hV2, hVB, _hV01, _hV12, hV2B, hχA_f, hχInvA_f,
      hlamA_f, hJA_f, _hV0_map, _hV1_map, hV2_map, hNonZero, hInit0, _hODE_flow⟩ := hFlow μ hμ
    -- 1. Pointwise identity SInv a0 n = Wtilde a0 on g1ConeDom W_dom via sg2RevInter_eq_pull!
    have hEq_W : g1ModEqOn (g1ConeDom W_dom) (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a0 n) (Wtilde a0) := by
      intro r qt hqt
      have hqV2 : qt.1 ∈ V_2 := hW2 hqt.1
      have hqVB : qt.1 ∈ V_B := hV2B hqV2
      have hq'_Vn : χInv μ a0 qt.1 ∈ V_n := hWmap qt.1 hqt.1
      have hq'_V2 : χInv μ a0 qt.1 ∈ V_2 := hVn2 hq'_Vn
      have hq'_VB : χInv μ a0 qt.1 ∈ V_B := hV2B hq'_V2
      have hχq' : χ μ a0 (χInv μ a0 qt.1) = qt.1 := (hV2_map a0 ha0 qt.1 hqV2).2.2.2
      have hlam'_ne : lam μ a0 (χInv μ a0 qt.1) ≠ 0 := (hNonZero a0 ha0 _ hq'_VB).1
      have hJ'_ne : J μ a0 (χInv μ a0 qt.1) ≠ 0 := (hNonZero a0 ha0 _ hq'_VB).2.1
      obtain ⟨hχ0, hlam00, hJ00⟩ := hInit0 qt.1 hqVB
      have hpull := sg2RevInter_eq_pull hG2b hDa hDaConv hVn hV2 hVB hVn2 hV2B (B := B μ) hχA_f hχInvA_f hV2_map
        (fun u hu q hq => ⟨(hNonZero u hu q hq).1, (hNonZero u hu q hq).2.1⟩) ha0 n r a0
        (by simpa using hDa0) (χInv μ a0 qt.1, (lam μ a0 (χInv μ a0 qt.1))⁻¹ * qt.2)
        ⟨⟨hq'_Vn, by rw [hχq']; exact hqV2⟩, mul_ne_zero (inv_ne_zero hlam'_ne) hqt.2⟩
      have hRevChi_a0 : g2RevChi (χ μ) (χInv μ) a0 a0 qt.1 = χInv μ a0 qt.1 := by
        unfold g2RevChi; rw [sub_self, hχ0]
      have hRevLam_a0 : g2RevLam (χ μ) (χInv μ) (lam μ) a0 a0 qt.1 = (lam μ a0 (χInv μ a0 qt.1))⁻¹ := by
        unfold g2RevLam; rw [sub_self, hχ0, hlam00, mul_one]
      have hRevJ_a0 : g2RevJ (χ μ) (χInv μ) (J μ) a0 a0 qt.1 = (J μ a0 (χInv μ a0 qt.1))⁻¹ := by
        unfold g2RevJ; rw [sub_self, hχ0, hJ00, mul_one]
      unfold g2TangentEvolInv g2TangentEvol g2HalfFormPull g2InteractionEvol g1ModPiece
      dsimp only
      rw [hRevChi_a0, hRevLam_a0, hRevJ_a0, hpull]
      unfold g2HalfFormPull Wtilde g2InteractionEvol
      dsimp only
      rw [hχq', ← mul_assoc, inv_mul_cancel₀ hJ'_ne, one_mul, ← mul_assoc, mul_inv_cancel₀ hlam'_ne, one_mul]
    -- 2. Analyticity of Wtilde on D_rev × g1ConeDom W_dom via hG2b!
    let D_rev : Set ℂ := {u : ℂ | a0 - u ∈ D_a}
    have hDrev : IsOpen D_rev := hDa.preimage (continuous_const.sub continuous_id)
    have hDrev_a0 : a0 ∈ D_rev := by change a0 - a0 ∈ D_a; simpa using hDa0
    have hDrevStar : ∀ u ∈ D_rev, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * u ∈ D_rev := by
      intro u hu s hs
      change a0 - (s : ℂ) * u ∈ D_a
      have hcomb : a0 - (s : ℂ) * u = (1 - s) • a0 + s • (a0 - u) := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [hcomb]; exact hDaConv ha0 hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hntilde_ana : g1ModIsAnalytic d (g1ConeDom W_dom) ntilde :=
      sg2PullInv_modAnalytic hWdom
        (fun k q hq => (hχInvA_f k (a0, q) ⟨ha0, hV2B (hW2 hq)⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => (hlamA_f (a0, q) ⟨ha0, hq⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => (hJA_f (a0, q) ⟨ha0, hq⟩).comp (analyticAt_const.prod analyticAt_id))
        hWmap (fun q hq => hV2B (hVn2 (hWmap q hq)))
        (fun q hq => (hNonZero a0 ha0 q hq).1) (fun q hq => (hNonZero a0 ha0 q hq).2.1) hn
    have hBrev_A : ∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (ℂ × ℂ) × F1PhasePt => g2RevOp (B μ) a0 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        ((Set.univ ×ˢ D_rev) ×ˢ g1Tube V_B rZ rTheta) := by
      intro l p hp
      have h1 := AnalyticAt.comp
        (g := fun x : (E_μ × ℂ) × F1PhasePt => B x.1.1 x.1.2 (1 - (l : ℤ)) x.2.1 x.2.2)
        (f := fun x : (ℂ × ℂ) × F1PhasePt => ((μ, a0 - x.1.2), x.2))
        (hBA l ((μ, a0 - p.1.2), p.2) ⟨⟨hμ, hp.1.2⟩, hp.2⟩)
        ((analyticAt_const.prod (analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst))).prod analyticAt_snd)
      exact analyticAt_const.mul h1
    have hχrev_A : ∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (ℂ × ℂ) × G1Q => χ μ (a0 - p.1.2) p.2 i) ((Set.univ ×ˢ D_rev) ×ˢ V_B) := fun i p hp =>
      AnalyticAt.comp (g := fun aq : ℂ × G1Q => χ μ aq.1 aq.2 i)
        (f := fun x : (ℂ × ℂ) × G1Q => (a0 - x.1.2, x.2))
        (hχA_f i (a0 - p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
        ((analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd)
    have hχInvrev_A : ∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (ℂ × ℂ) × G1Q => χInv μ (a0 - p.1.2) p.2 i) ((Set.univ ×ˢ D_rev) ×ˢ W_dom) := fun i p hp =>
      AnalyticAt.comp (g := fun aq : ℂ × G1Q => χInv μ aq.1 aq.2 i)
        (f := fun x : (ℂ × ℂ) × G1Q => (a0 - x.1.2, x.2))
        (hχInvA_f i (a0 - p.1.2, p.2) ⟨hp.1.2, hV2B (hW2 hp.2)⟩)
        ((analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd)
    have hlamrev_A : AnalyticOnNhd ℂ
        (fun p : (ℂ × ℂ) × G1Q => lam μ (a0 - p.1.2) p.2) ((Set.univ ×ˢ D_rev) ×ˢ V_B) := fun p hp =>
      AnalyticAt.comp (g := fun aq : ℂ × G1Q => lam μ aq.1 aq.2)
        (f := fun x : (ℂ × ℂ) × G1Q => (a0 - x.1.2, x.2))
        (hlamA_f (a0 - p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
        ((analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd)
    have hJrev_A : AnalyticOnNhd ℂ
        (fun p : (ℂ × ℂ) × G1Q => J μ (a0 - p.1.2) p.2) ((Set.univ ×ˢ D_rev) ×ˢ V_B) := fun p hp =>
      AnalyticAt.comp (g := fun aq : ℂ × G1Q => J μ aq.1 aq.2)
        (f := fun x : (ℂ × ℂ) × G1Q => (a0 - x.1.2, x.2))
        (hJA_f (a0 - p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
        ((analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd)
    have hWA_joint := hG2b.2.2.1 ℂ Set.univ D_rev W_dom V_B rZ rTheta
      (fun _ => g2RevOp (B μ) a0) (fun _ v => χ μ (a0 - v)) (fun _ v => χInv μ (a0 - v))
      (fun _ v => lam μ (a0 - v)) (fun _ v => J μ (a0 - v)) (fun _ => ntilde)
      isOpen_univ hDrev hDrevStar hWdom hVB hrZ hrTheta hBrev_A hχrev_A hχInvrev_A hlamrev_A hJrev_A
      (fun _ _ u hu q hq => (hV2_map _ hu q (hW2 hq)).2.1)
      (fun _ _ u hu q hq => (hV2_map _ hu q (hW2 hq)).2.2.2)
      (fun _ _ u hu q hq => (hNonZero _ hu q hq).1)
      (fun _ _ u hu q hq => (hNonZero _ hu q hq).2.1)
      (fun r p hp => ((hntilde_ana.2.2.2.1 r).1 p.2 hp.2).comp analyticAt_snd)
    have hWA_t : ∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × G1ModPt => Wtilde p.1 r p.2.1 p.2.2) (D_rev ×ˢ g1ConeDom W_dom) := fun r p hp =>
      AnalyticAt.comp
        (g := fun x : (ℂ × ℂ) × G1ModPt => Wtilde x.1.2 r x.2.1 x.2.2)
        (f := fun x : ℂ × G1ModPt => (((0 : ℂ), x.1), x.2))
        (hWA_joint r ((0, p.1), p.2) ⟨⟨trivial, hp.1⟩, hp.2⟩)
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
    have hW_hom := hG2b.2.2.2.1 W_dom V_B D_rev (g2RevOp (B μ) a0)
      (fun v => χ μ (a0 - v)) (fun v => χInv μ (a0 - v)) (fun v => lam μ (a0 - v)) (fun v => J μ (a0 - v))
      d ntilde hWdom hVB hDrevStar
      (fun u hu => continuousOn_pi.mpr fun k q hq =>
        ((hχA_f k (a0 - u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
      (fun u hu q hq => (hV2_map _ hu q (hW2 hq)).2.1)
      (fun u hu q hq => (hV2_map _ hu q (hW2 hq)).2.2.2)
      (fun u hu q hq => (hNonZero _ hu q hq).1)
      (fun r => (hntilde_ana.2.2.2.1 r).2)
      (fun r u hu qt hqt => (hWA_t r (u, qt) ⟨hu, hqt⟩).comp (analyticAt_const.prod analyticAt_id))
      (fun u hu k q hq => (hχA_f k (a0 - u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
      (fun u hu q hq => (hlamA_f (a0 - u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
      (fun u hu q hq => (hJA_f (a0 - u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
    have hW_modA : g1ModIsAnalytic d (g1ConeDom W_dom) (Wtilde a0) := by
      refine ⟨sg2ConeDom_isOpen hWdom, fun _ h c hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
        fun r => ⟨fun qt hqt => (hWA_t r (a0, qt) ⟨hDrev_a0, hqt⟩).comp (analyticAt_const.prod analyticAt_id),
          hW_hom r a0 hDrev_a0⟩, fun K hK hKW => ?_⟩
      let K_a : Set ℂ := (fun s : ℝ => (s : ℂ) * a0) '' Set.Icc (0 : ℝ) 1
      have hKa : IsCompact K_a := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
      have hKaD : K_a ⊆ D_rev := by rintro _ ⟨s, hs, rfl⟩; exact hDrevStar a0 hDrev_a0 s hs
      have hKaStar : ∀ b ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * b ∈ K_a := by
        rintro _ ⟨t, ht, rfl⟩ s hs
        refine ⟨s * t, ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩, ?_⟩
        push_cast; ring
      have ha0Ka : a0 ∈ K_a := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      have hBrev_ana : ∀ μ' ∈ (Set.univ : Set ℂ), ∀ u ∈ D_rev, f1ZIsAnalytic 1 (g1Tube V_B rZ rTheta) (g2RevOp (B μ) a0 u) := by
        intro _ _ u hu
        have hb := (hB_skew μ hμ (a0 - u) hu).1
        refine ⟨fun deg hd q hq => by unfold g2RevOp f1ZSmul; rw [hb.1 deg hd q hq, mul_zero],
          hb.2.1, hb.2.2.1, fun l => ⟨fun q hq => analyticAt_const.mul ((hb.2.2.2.1 l).1 q hq),
            fun q hq c hc => by
              have hhom := (hb.2.2.2.1 l).2 q hq c hc
              change B μ (a0 - u) (1 - (l : ℤ)) q.1 (c • q.2) =
                c ^ (1 - (l : ℤ)) * B μ (a0 - u) (1 - (l : ℤ)) q.1 q.2 at hhom
              change (-1 : ℂ) * B μ (a0 - u) (1 - (l : ℤ)) q.1 (c • q.2) =
                c ^ (1 - (l : ℤ)) * ((-1 : ℂ) * B μ (a0 - u) (1 - (l : ℤ)) q.1 q.2)
              rw [hhom]; ring⟩,
          fun K' hK' hKU => by
            obtain ⟨M0, A0, hM0, hA0, h0⟩ := hb.2.2.2.2 K' hK' hKU
            exact ⟨M0, A0, hM0, hA0, fun l q hq => by
              change ‖(-1 : ℂ) * B μ (a0 - u) (1 - (l : ℤ)) q.1 q.2‖ ≤ _
              rw [norm_mul, norm_neg, norm_one, one_mul]; exact h0 l q hq⟩⟩
      have hBrev_gev : ∀ (K_μ' : Set ℂ) (K_a' : Set ℂ) (K_U : Set F1PhasePt),
          IsCompact K_μ' → K_μ' ⊆ Set.univ → IsCompact K_a' → K_a' ⊆ D_rev →
          IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
          ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ' ×ˢ K_a') K_U (fun p => f1ToDrop 1 (g2RevOp (B μ) a0 p.2)) M A := by
        intro K_μ' K_a' K_U _ _ hKa' hKa'D hKU hKUU
        let K_a'' : Set ℂ := (fun u => a0 - u) '' K_a'
        have hKa'' : IsCompact K_a'' := hKa'.image (continuous_const.sub continuous_id)
        have hKa''D : K_a'' ⊆ D_a := by rintro _ ⟨u, hu, rfl⟩; exact hKa'D hu
        obtain ⟨M0, A0, hM0, hA0, h0⟩ := hB_gev {μ} K_a'' K_U isCompact_singleton (Set.singleton_subset_iff.mpr hμ)
          hKa'' hKa''D hKU hKUU
        refine ⟨M0, A0, hM0, hA0, fun p hp => ⟨hM0, hA0, fun l q hq => ?_⟩⟩
        change ‖(-1 : ℂ) * B μ (a0 - p.2) (1 - (l : ℤ)) q.1 q.2‖ ≤ _
        rw [norm_mul, norm_neg, norm_one, one_mul]
        exact (h0 (μ, a0 - p.2) ⟨rfl, ⟨p.2, hp.2, rfl⟩⟩).2.2 l q hq
      obtain ⟨M', A', hM', hA', hbd⟩ := hG2b.2.2.2.2 ℂ Set.univ D_rev W_dom V_B rZ rTheta
        (fun _ => g2RevOp (B μ) a0) (fun _ v => χ μ (a0 - v)) (fun _ v => χInv μ (a0 - v))
        (fun _ v => lam μ (a0 - v)) (fun _ v => J μ (a0 - v)) (fun _ => ntilde)
        {0} K_a K isOpen_univ hDrev hDrevStar hWdom hVB hrZ hrTheta hBrev_ana hBrev_A hBrev_gev
        hχrev_A hχInvrev_A hlamrev_A hJrev_A
        (fun _ _ u hu q hq => (hV2_map _ hu q (hW2 hq)).2.1)
        (fun _ _ u hu q hq => (hV2_map _ hu q (hW2 hq)).2.2.2)
        (fun _ _ u hu q hq => (hNonZero _ hu q hq).1)
        (fun _ _ u hu q hq => (hNonZero _ hu q hq).2.1)
        (fun r p hp => ((hntilde_ana.2.2.2.1 r).1 p.2 hp.2).comp analyticAt_snd)
        (fun _ K_W' _ _ hKW' hKW'sub => by
          obtain ⟨M0, A0, hM0, hA0, h0⟩ := hntilde_ana.2.2.2.2 K_W' hKW' hKW'sub
          exact ⟨M0, A0, hM0, hA0, fun _ _ => ⟨hM0, hA0, h0⟩⟩)
        isCompact_singleton (Set.subset_univ _) hKa hKaD hKaStar hK hKW
      exact ⟨M', A', hM', hA', (hbd (0, a0) ⟨rfl, ha0Ka⟩).2.2⟩
    have hSInv_modA : g1ModIsAnalytic d (g1ConeDom W_dom) (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a0 n) := by
      refine ⟨hW_modA.1, hW_modA.2.1, hW_modA.2.2.1, fun r => ⟨fun qt hqt =>
        ((hW_modA.2.2.2.1 r).1 qt hqt).congr (Filter.eventuallyEq_of_mem (hW_modA.1.mem_nhds hqt) fun x hx => (hEq_W r x hx).symm),
        fun qt hqt c hc => by
          unfold g1ModPiece; dsimp only
          rw [hEq_W r (qt.1, c * qt.2) ⟨hqt.1, mul_ne_zero hc hqt.2⟩, hEq_W r qt hqt]
          have hhom := (hW_modA.2.2.2.1 r).2 qt hqt c hc
          unfold g1ModPiece at hhom; dsimp only at hhom
          exact hhom⟩,
        fun K hK hKW => by
          obtain ⟨M0, A0, hM0, hA0, h0⟩ := hW_modA.2.2.2.2 K hK hKW
          exact ⟨M0, A0, hM0, hA0, fun r qt hqt => by rw [hEq_W r qt (hKW hqt)]; exact h0 r qt hqt⟩⟩
    exact ⟨hEq_W, hSInv_modA, hWA_t⟩
  refine ⟨?_, ?_⟩
  · -- (3d.1) n analytic on V_1 ⇒ SInv a0 n analytic on V_0!
    intro μ hμ a0 ha0 d n hn
    obtain ⟨_, _, _, hV0, hV1, _, _, hV01, hV12, _, _, _, _, _, hV0_map, _, _, _, _, _⟩ := hFlow μ hμ
    exact (hSInv_core μ hμ a0 ha0 V_1 V_0 d n hV1 hV12 hV0 (hV01.trans hV12) (fun q hq => (hV0_map a0 ha0 q hq).2) hn).2.1
  · -- (3d.2) m analytic on V_2 ⇒ SInv a0 m analytic on V_1, SInv (S m) = m on V_0, S (SInv m) = m on V_0!
    intro μ hμ a0 ha0 d m hm
    obtain ⟨hDa, hDa0, hDaStar, hV0, hV1, hV2, hVB, hV01, hV12, hV2B, hχA_f, hχInvA_f,
      hlamA_f, hJA_f, hV0_map, hV1_map, hV2_map, hNonZero, hInit0, _hODE_flow⟩ := hFlow μ hμ
    have hSInv_V1 := hSInv_core μ hμ a0 ha0 V_2 V_1 d m hV2 Set.Subset.rfl hV1 hV12
      (fun q hq => (hV1_map a0 ha0 q hq).2) hm
    let D_rev : Set ℂ := {u : ℂ | a0 - u ∈ D_a}
    have hDrev : IsOpen D_rev := hDa.preimage (continuous_const.sub continuous_id)
    have hDrevConv : Convex ℝ D_rev := by
      intro x hx y hy s t hs ht hst
      change a0 - (s • x + t • y) ∈ D_a
      have hcomb : a0 - (s • x + t • y) = s • (a0 - x) + t • (a0 - y) := by
        simp only [Complex.real_smul]
        have h1 : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
        calc a0 - ((s : ℂ) * x + (t : ℂ) * y) = ((s : ℂ) + (t : ℂ)) * a0 - ((s : ℂ) * x + (t : ℂ) * y) := by rw [h1, one_mul]
          _ = (s : ℂ) * (a0 - x) + (t : ℂ) * (a0 - y) := by ring
      rw [hcomb]; exact hDaConv hx hy hs ht hst
    have hDrev0 : (0 : ℂ) ∈ D_rev := by change a0 - 0 ∈ D_a; simpa using ha0
    have hDrev_a0 : a0 ∈ D_rev := by change a0 - a0 ∈ D_a; simpa using hDa0
    have hDrevStar : ∀ u ∈ D_rev, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * u ∈ D_rev := fun u hu s hs => by
      have hcomb : (s : ℂ) * u = (1 - s) • (0 : ℂ) + s • u := by simp [Complex.real_smul]
      rw [hcomb]; exact hDrevConv hDrev0 hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hBA_μ : ∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => B μ p.1 (1 - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ g1Tube V_B rZ rTheta) :=
      fun l p hp => AnalyticAt.comp
        (g := fun x : (E_μ × ℂ) × F1PhasePt => B x.1.1 x.1.2 (1 - (l : ℤ)) x.2.1 x.2.2)
        (f := fun x : ℂ × F1PhasePt => ((μ, x.1), x.2))
        (hBA l ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩)
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
    have hBrev_μ : ∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => g2RevOp (B μ) a0 p.1 (1 - (l : ℤ)) p.2.1 p.2.2) (D_rev ×ˢ g1Tube V_B rZ rTheta) :=
      fun l p hp => analyticAt_const.mul (AnalyticAt.comp
        (g := fun x : ℂ × F1PhasePt => B μ x.1 (1 - (l : ℤ)) x.2.1 x.2.2)
        (f := fun x : ℂ × F1PhasePt => (a0 - x.1, x.2))
        (hBA_μ l (a0 - p.1, p.2) ⟨hp.1, hp.2⟩)
        ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
    -- (i) SInv a0 (S a0 m) = m on g1ConeDom V_0!
    have hLeftInv : g1ModEqOn (g1ConeDom V_0)
        (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a0
          (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a0)) m := by
      -- Compare W̃_u(V_{a0}(m)) with V_{a0 - u}(m) on g1ConeDom V_2!
      let Vm : ℂ → G1ModForm := g2InteractionEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m
      let Wfwd : ℂ → G1ModForm := g2InteractionEvol (g2RevOp (B μ) a0) (fun v => χ μ (a0 - v))
        (fun v => χInv μ (a0 - v)) (fun v => lam μ (a0 - v)) (fun v => J μ (a0 - v)) (Vm a0)
      have hVmA : ∀ r : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => Vm p.1 r p.2.1 p.2.2) (D_a ×ˢ g1ConeDom V_2) := by
        have h1 := hG2b.2.2.1 ℂ Set.univ D_a V_2 V_B rZ rTheta
          (fun _ => B μ) (fun _ => χ μ) (fun _ => χInv μ) (fun _ => lam μ) (fun _ => J μ) (fun _ => m)
          isOpen_univ hDa hDaStar hV2 hVB hrZ hrTheta
          (fun l p hp => AnalyticAt.comp (g := fun x : ℂ × F1PhasePt => B μ x.1 (1 - (l : ℤ)) x.2.1 x.2.2)
            (f := fun x : (ℂ × ℂ) × F1PhasePt => (x.1.2, x.2)) (hBA_μ l (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χ μ x.1 x.2 i)
            (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hχA_f i (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χInv μ x.1 x.2 i)
            (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hχInvA_f i (p.1.2, p.2) ⟨hp.1.2, hV2B hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => lam μ x.1 x.2)
            (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hlamA_f (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => J μ x.1 x.2)
            (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hJA_f (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun _ _ u hu q hq => (hV2_map u hu q hq).2.1) (fun _ _ u hu q hq => (hV2_map u hu q hq).2.2.2)
          (fun _ _ u hu q hq => (hNonZero u hu q hq).1) (fun _ _ u hu q hq => (hNonZero u hu q hq).2.1)
          (fun k p hp => ((hm.2.2.2.1 k).1 p.2 hp.2).comp analyticAt_snd)
        intro r p hp
        exact AnalyticAt.comp (g := fun x : (ℂ × ℂ) × G1ModPt => Vm x.1.2 r x.2.1 x.2.2)
          (f := fun x : ℂ × G1ModPt => (((0 : ℂ), x.1), x.2))
          (h1 r ((0, p.1), p.2) ⟨⟨trivial, hp.1⟩, hp.2⟩) ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
      have hWfwdA : ∀ r : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => Wfwd p.1 r p.2.1 p.2.2) (D_rev ×ˢ g1ConeDom V_2) := by
        have h1 := hG2b.2.2.1 ℂ Set.univ D_rev V_2 V_B rZ rTheta
          (fun _ => g2RevOp (B μ) a0) (fun _ v => χ μ (a0 - v)) (fun _ v => χInv μ (a0 - v))
          (fun _ v => lam μ (a0 - v)) (fun _ v => J μ (a0 - v)) (fun _ => Vm a0)
          isOpen_univ hDrev hDrevStar hV2 hVB hrZ hrTheta
          (fun l p hp => AnalyticAt.comp (g := fun x : ℂ × F1PhasePt => g2RevOp (B μ) a0 x.1 (1 - (l : ℤ)) x.2.1 x.2.2)
            (f := fun x : (ℂ × ℂ) × F1PhasePt => (x.1.2, x.2)) (hBrev_μ l (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χ μ x.1 x.2 i)
            (f := fun x : (ℂ × ℂ) × G1Q => (a0 - x.1.2, x.2)) (hχA_f i (a0 - p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))
          (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χInv μ x.1 x.2 i)
            (f := fun x : (ℂ × ℂ) × G1Q => (a0 - x.1.2, x.2)) (hχInvA_f i (a0 - p.1.2, p.2) ⟨hp.1.2, hV2B hp.2⟩) ((analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))
          (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => lam μ x.1 x.2)
            (f := fun x : (ℂ × ℂ) × G1Q => (a0 - x.1.2, x.2)) (hlamA_f (a0 - p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))
          (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => J μ x.1 x.2)
            (f := fun x : (ℂ × ℂ) × G1Q => (a0 - x.1.2, x.2)) (hJA_f (a0 - p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))
          (fun _ _ u hu q hq => (hV2_map _ hu q hq).2.1) (fun _ _ u hu q hq => (hV2_map _ hu q hq).2.2.2)
          (fun _ _ u hu q hq => (hNonZero _ hu q hq).1) (fun _ _ u hu q hq => (hNonZero _ hu q hq).2.1)
          (fun k p hp => AnalyticAt.comp (g := fun x : ℂ × G1ModPt => Vm x.1 k x.2.1 x.2.2)
            (f := fun x : ℂ × G1ModPt => (a0, x.2)) (hVmA k (a0, p.2) ⟨ha0, hp.2⟩) (analyticAt_const.prod analyticAt_snd))
        intro r p hp
        exact AnalyticAt.comp (g := fun x : (ℂ × ℂ) × G1ModPt => Wfwd x.1.2 r x.2.1 x.2.2)
          (f := fun x : ℂ × G1ModPt => (((0 : ℂ), x.1), x.2))
          (h1 r ((0, p.1), p.2) ⟨⟨trivial, hp.1⟩, hp.2⟩) ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
      have hW_eq_V : ∀ r : ℕ, ∀ u ∈ D_rev, ∀ qt ∈ g1ConeDom V_2, Wfwd u r qt.1 qt.2 = Vm (a0 - u) r qt.1 qt.2 := by
        intro r
        induction r using Nat.strong_induction_on with
        | h r ih =>
          intro u hu qt hqt
          have hdiff0 : Wfwd u r qt.1 qt.2 - Vm (a0 - u) r qt.1 qt.2 = 0 := by
            refine sg2Eq_zero_of_deriv_zero_convex hDrev hDrevConv hDrev0 (f := fun v => Wfwd v r qt.1 qt.2 - Vm (a0 - v) r qt.1 qt.2)
              (fun v hv =>
                (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Wfwd p.1 r p.2.1 p.2.2) (f := fun w : ℂ => (w, qt))
                  (hWfwdA r (v, qt) ⟨hv, hqt⟩) (analyticAt_id.prod analyticAt_const)).sub
                (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Vm p.1 r p.2.1 p.2.2) (f := fun w : ℂ => (a0 - w, qt))
                  (hVmA r (a0 - v, qt) ⟨hv, hqt⟩) ((analyticAt_const.sub analyticAt_id).prod analyticAt_const)))
              (by
                have h0 := hG2b.1.2.2 (g2RevOp (B μ) a0) (fun v => χ μ (a0 - v)) (fun v => χInv μ (a0 - v))
                  (fun v => lam μ (a0 - v)) (fun v => J μ (a0 - v)) (Vm a0) r qt
                change g2InteractionPrefix _ _ _ _ _ (Vm a0) r r 0 qt - Vm (a0 - 0) r qt.1 qt.2 = 0
                rw [h0, sub_zero, sub_self])
              (fun v hv => ?_) u hu
            have hd1 : DifferentiableAt ℂ (fun w => Wfwd w r qt.1 qt.2) v :=
              (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Wfwd p.1 r p.2.1 p.2.2) (f := fun w : ℂ => (w, qt))
                (hWfwdA r (v, qt) ⟨hv, hqt⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
            have hd2_base : DifferentiableAt ℂ (fun w => Vm w r qt.1 qt.2) (a0 - v) :=
              (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Vm p.1 r p.2.1 p.2.2) (f := fun w : ℂ => (w, qt))
                (hVmA r (a0 - v, qt) ⟨hv, hqt⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
            have hlin : HasDerivAt (fun w : ℂ => a0 - w) (-1 : ℂ) v := by
              have h := (hasDerivAt_const v a0).sub (hasDerivAt_id v)
              change HasDerivAt (fun w : ℂ => a0 - w) (0 - 1) v at h
              rwa [zero_sub] at h
            have hd2_has : HasDerivAt (fun w : ℂ => Vm (a0 - w) r qt.1 qt.2)
                (deriv (fun w => Vm w r qt.1 qt.2) (a0 - v) * (-1 : ℂ)) v :=
              hd2_base.hasDerivAt.comp v hlin
            rw [deriv_fun_sub hd1 hd2_has.differentiableAt, hd2_has.deriv]
            have hW_d := sg2Inter_deriv hG1 hG2b hIntFDeriv hDrev hDrevStar hV2 hVB hrZ hrTheta hBrev_μ
              (fun i p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => χ μ aq.1 aq.2 i) (f := fun x : ℂ × G1Q => (a0 - x.1, x.2))
                (hχA_f i (a0 - p.1, p.2) ⟨hp.1, hp.2⟩) ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
              (fun i p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => χInv μ aq.1 aq.2 i) (f := fun x : ℂ × G1Q => (a0 - x.1, x.2))
                (hχInvA_f i (a0 - p.1, p.2) ⟨hp.1, hV2B hp.2⟩) ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
              (fun p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => lam μ aq.1 aq.2) (f := fun x : ℂ × G1Q => (a0 - x.1, x.2))
                (hlamA_f (a0 - p.1, p.2) ⟨hp.1, hp.2⟩) ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
              (fun p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => J μ aq.1 aq.2) (f := fun x : ℂ × G1Q => (a0 - x.1, x.2))
                (hJA_f (a0 - p.1, p.2) ⟨hp.1, hp.2⟩) ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
              (fun w hw q hq => (hV2_map _ hw q hq).2.1) (fun w hw q hq => (hV2_map _ hw q hq).2.2.2)
              (fun w hw q hq => (hNonZero _ hw q hq).1) (fun w hw q hq => (hNonZero _ hw q hq).2.1)
              (fun k x hx => show AnalyticAt ℂ (g1ModPiece (Vm a0) k) x from AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Vm p.1 k p.2.1 p.2.2) (f := fun y : G1ModPt => (a0, y)) (hVmA k (a0, x) ⟨ha0, hx⟩) (analyticAt_const.prod analyticAt_id)) r hv hqt
            have hV_d := sg2Inter_deriv hG1 hG2b hIntFDeriv hDa hDaStar hV2 hVB hrZ hrTheta hBA_μ
              hχA_f (fun i => (hχInvA_f i).mono (Set.prod_mono Set.Subset.rfl hV2B)) hlamA_f hJA_f
              (fun w hw q hq => (hV2_map w hw q hq).2.1) (fun w hw q hq => (hV2_map w hw q hq).2.2.2)
              (fun w hw q hq => (hNonZero w hw q hq).1) (fun w hw q hq => (hNonZero w hw q hq).2.1)
              (fun k => (hm.2.2.2.1 k).1) r hv hqt
            change deriv (fun w => g2InteractionPrefix _ _ _ _ _ (Vm a0) r r w qt) v -
              deriv (fun w => g2InteractionPrefix _ _ _ _ _ m r r w qt) (a0 - v) * (-1) = 0
            rw [hW_d, hV_d, mul_neg_one, sub_neg_eq_add, ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun dIdx hdIdx => ?_
            have hlt : r - 1 - dIdx < r := by have := Finset.mem_range.mp hdIdx; omega
            have hq1_VB : χInv μ (a0 - v) qt.1 ∈ V_B := (hV2_map _ hv qt.1 hqt.1).2.1
            let O_v : Set G1Q := {w ∈ V_B | χ μ (a0 - v) w ∈ V_2}
            have hOv_open : IsOpen O_v :=
              (continuousOn_pi.mpr fun k q hq => ((hχA_f k (a0 - v, q) ⟨hv, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt).isOpen_inter_preimage hVB hV2
            have hq1_Ov : χInv μ (a0 - v) qt.1 ∈ O_v := ⟨hq1_VB, by rw [(hV2_map _ hv qt.1 hqt.1).2.2.2]; exact hqt.1⟩
            have ht1_ne : (lam μ (a0 - v) (χInv μ (a0 - v) qt.1))⁻¹ * qt.2 ≠ 0 :=
              mul_ne_zero (inv_ne_zero (hNonZero _ hv _ hq1_VB).1) hqt.2
            have hEq_O : Set.EqOn
                (g2HalfFormPull (χ μ (a0 - v)) (lam μ (a0 - v)) (J μ (a0 - v))
                  (g2InteractionPrefix (g2RevOp (B μ) a0) (fun x => χ μ (a0 - x)) (fun x => χInv μ (a0 - x))
                    (fun x => lam μ (a0 - x)) (fun x => J μ (a0 - x)) (Vm a0) (r - 1 - dIdx) (r - 1 - dIdx) v))
                (g2HalfFormPull (χ μ (a0 - v)) (lam μ (a0 - v)) (J μ (a0 - v))
                  (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m (r - 1 - dIdx) (r - 1 - dIdx) (a0 - v)))
                (g1ConeDom O_v) := fun w hw => by
              unfold g2HalfFormPull
              congr 1
              exact ih (r - 1 - dIdx) hlt v hv (χ μ (a0 - v) w.1, lam μ (a0 - v) w.1 * w.2)
                ⟨hw.1.2, mul_ne_zero (hNonZero _ hv w.1 hw.1.1).1 hw.2⟩
            have hcongr := sg2HigherDropOp_congr (sg2ConeDom_isOpen hOv_open) (B μ (a0 - v)) (dIdx + 1)
              hEq_O (show (χInv μ (a0 - v) qt.1, (lam μ (a0 - v) (χInv μ (a0 - v) qt.1))⁻¹ * qt.2) ∈ g1ConeDom O_v from ⟨hq1_Ov, ht1_ne⟩)
            unfold g2HalfFormPullInv
            change (J μ (a0 - v) (χInv μ (a0 - v) qt.1))⁻¹ *
                g2HigherDropOp (f1ZSmul (-1) (B μ (a0 - v))) (dIdx + 1)
                  (g2HalfFormPull (χ μ (a0 - v)) (lam μ (a0 - v)) (J μ (a0 - v))
                    (g2InteractionPrefix (g2RevOp (B μ) a0) (fun x => χ μ (a0 - x)) (fun x => χInv μ (a0 - x))
                      (fun x => lam μ (a0 - x)) (fun x => J μ (a0 - x)) (Vm a0) (r - 1 - dIdx) (r - 1 - dIdx) v))
                  (χInv μ (a0 - v) qt.1, (lam μ (a0 - v) (χInv μ (a0 - v) qt.1))⁻¹ * qt.2) +
                (J μ (a0 - v) (χInv μ (a0 - v) qt.1))⁻¹ *
                g2HigherDropOp (B μ (a0 - v)) (dIdx + 1)
                  (g2HalfFormPull (χ μ (a0 - v)) (lam μ (a0 - v)) (J μ (a0 - v))
                    (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m (r - 1 - dIdx) (r - 1 - dIdx) (a0 - v)))
                  (χInv μ (a0 - v) qt.1, (lam μ (a0 - v) (χInv μ (a0 - v) qt.1))⁻¹ * qt.2) = 0
            rw [sg2HigherDropOp_smul (-1), hcongr]; ring
          exact sub_eq_zero.mp hdiff0
      -- Now match U_{a0}^{-1} (S a0 m) with Vm a0 on g1ConeDom V_0!
      have hS_V1 : g1ModIsAnalytic d (g1ConeDom V_1) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a0) := by
        -- Pull back Vm a0 (analytic on V_2) to V_1!
        have hVm_modA : g1ModIsAnalytic d (g1ConeDom V_2) (Vm a0) := by
          have hVm_hom := hG2b.2.2.2.1 V_2 V_B D_a (B μ) (χ μ) (χInv μ) (lam μ) (J μ) d m hV2 hVB hDaStar
            (fun u hu => continuousOn_pi.mpr fun k q hq =>
              ((hχA_f k (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
            (fun u hu q hq => (hV2_map u hu q hq).2.1) (fun u hu q hq => (hV2_map u hu q hq).2.2.2)
            (fun u hu q hq => (hNonZero u hu q hq).1) (fun r => (hm.2.2.2.1 r).2)
            (fun r u hu qt hqt => (hVmA r (u, qt) ⟨hu, hqt⟩).comp (analyticAt_const.prod analyticAt_id))
            (fun u hu k q hq => (hχA_f k (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
            (fun u hu q hq => (hlamA_f (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
            (fun u hu q hq => (hJA_f (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id))
          refine ⟨sg2ConeDom_isOpen hV2, fun _ h c hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
            fun r => ⟨fun qt hqt => (hVmA r (a0, qt) ⟨ha0, hqt⟩).comp (analyticAt_const.prod analyticAt_id), hVm_hom r a0 ha0⟩,
            fun K hK hKW2 => ?_⟩
          let K_a : Set ℂ := (fun s : ℝ => (s : ℂ) * a0) '' Set.Icc (0 : ℝ) 1
          have hKa : IsCompact K_a := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
          have hKaD : K_a ⊆ D_a := by rintro _ ⟨s, hs, rfl⟩; exact hDaStar a0 ha0 s hs
          have hKaStar : ∀ b ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * b ∈ K_a := by
            rintro _ ⟨t, ht, rfl⟩ s hs
            refine ⟨s * t, ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩, ?_⟩; push_cast; ring
          obtain ⟨M', A', hM', hA', hbd⟩ := hG2b.2.2.2.2 ℂ Set.univ D_a V_2 V_B rZ rTheta
            (fun _ => B μ) (fun _ => χ μ) (fun _ => χInv μ) (fun _ => lam μ) (fun _ => J μ) (fun _ => m)
            {0} K_a K isOpen_univ hDa hDaStar hV2 hVB hrZ hrTheta
            (fun _ _ u hu => (hB_skew μ hμ u hu).1)
            (fun l p hp => AnalyticAt.comp (g := fun x : ℂ × F1PhasePt => B μ x.1 (1 - (l : ℤ)) x.2.1 x.2.2)
              (f := fun x : (ℂ × ℂ) × F1PhasePt => (x.1.2, x.2)) (hBA_μ l (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
            (fun _ K_a' K_U _ _ hKa' hKa'D hKU hKUU => by
              obtain ⟨M0, A0, hM0, hA0, h0⟩ := hB_gev {μ} K_a' K_U isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hKa' hKa'D hKU hKUU
              exact ⟨M0, A0, hM0, hA0, fun p hp => h0 (μ, p.2) ⟨rfl, hp.2⟩⟩)
            (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χ μ x.1 x.2 i)
              (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hχA_f i (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
            (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χInv μ x.1 x.2 i)
              (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hχInvA_f i (p.1.2, p.2) ⟨hp.1.2, hV2B hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
            (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => lam μ x.1 x.2)
              (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hlamA_f (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
            (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => J μ x.1 x.2)
              (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hJA_f (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
            (fun _ _ u hu q hq => (hV2_map u hu q hq).2.1) (fun _ _ u hu q hq => (hV2_map u hu q hq).2.2.2)
            (fun _ _ u hu q hq => (hNonZero u hu q hq).1) (fun _ _ u hu q hq => (hNonZero u hu q hq).2.1)
            (fun r p hp => ((hm.2.2.2.1 r).1 p.2 hp.2).comp analyticAt_snd)
            (fun _ K_W' _ _ hKW' hKW'sub => by
              obtain ⟨M0, A0, hM0, hA0, h0⟩ := hm.2.2.2.2 K_W' hKW' hKW'sub
              exact ⟨M0, A0, hM0, hA0, fun _ _ => ⟨hM0, hA0, h0⟩⟩)
            isCompact_singleton (Set.subset_univ _) hKa hKaD hKaStar hK hKW2
          exact ⟨M', A', hM', hA', (hbd (0, a0) ⟨rfl, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩).2.2⟩
        exact sg2Pull_modAnalytic hV1
          (fun k q hq => (hχA_f k (a0, q) ⟨ha0, hV2B (hV12 hq)⟩).comp (analyticAt_const.prod analyticAt_id))
          (fun q hq => (hlamA_f (a0, q) ⟨ha0, hV2B (hV12 hq)⟩).comp (analyticAt_const.prod analyticAt_id))
          (fun q hq => (hJA_f (a0, q) ⟨ha0, hV2B (hV12 hq)⟩).comp (analyticAt_const.prod analyticAt_id))
          (fun q hq => (hV1_map a0 ha0 q hq).1) (fun q hq => (hNonZero a0 ha0 q (hV2B (hV12 hq))).1) hVm_modA
      have hCore := hSInv_core μ hμ a0 ha0 V_1 V_0 d _ hV1 hV12 hV0 (hV01.trans hV12)
        (fun q hq => (hV0_map a0 ha0 q hq).2) hS_V1
      have hnt_eq : g1ModEqOn (g1ConeDom V_0)
          (fun r q t => g2HalfFormPullInv (χInv μ a0) (lam μ a0) (J μ a0)
            (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a0) r) (q, t)) (Vm a0) := by
        intro r qt hqt
        have hqV2 : qt.1 ∈ V_2 := hV12 (hV01 hqt.1)
        have hq'_VB : χInv μ a0 qt.1 ∈ V_B := (hV2_map a0 ha0 qt.1 hqV2).2.1
        have hχq' : χ μ a0 (χInv μ a0 qt.1) = qt.1 := (hV2_map a0 ha0 qt.1 hqV2).2.2.2
        have hJ'_ne : J μ a0 (χInv μ a0 qt.1) ≠ 0 := (hNonZero a0 ha0 _ hq'_VB).2.1
        have hlam'_ne : lam μ a0 (χInv μ a0 qt.1) ≠ 0 := (hNonZero a0 ha0 _ hq'_VB).1
        unfold g2HalfFormPullInv g2TangentEvol g2HalfFormPull Vm g1ModPiece
        dsimp only
        rw [hχq', ← mul_assoc, inv_mul_cancel₀ hJ'_ne, one_mul, ← mul_assoc, mul_inv_cancel₀ hlam'_ne, one_mul]
      have hloc := hG2b.2.1 D_rev V_0 V_B (g2RevOp (B μ) a0) (fun v => χ μ (a0 - v))
        (fun v => χInv μ (a0 - v)) (fun v => lam μ (a0 - v)) (fun v => J μ (a0 - v)) _ (Vm a0)
        hV0 hVB hDrevStar
        (fun u hu => continuousOn_pi.mpr fun k q hq =>
          ((hχA_f k (a0 - u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
        (fun u hu q hq => (hV2_map _ hu q (hV12 (hV01 hq))).2.1)
        (fun u hu q hq => (hV2_map _ hu q (hV12 (hV01 hq))).2.2.2)
        (fun u hu q hq => ((hlamA_f (a0 - u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
        (fun u hu q hq => (hNonZero _ hu q hq).1) hnt_eq
      intro r qt hqt
      rw [hCore.1 r qt hqt]
      change g2InteractionPrefix _ _ _ _ _ _ r r a0 qt = m r qt.1 qt.2
      rw [hloc r a0 hDrev_a0 qt hqt]
      change Wfwd a0 r qt.1 qt.2 = m r qt.1 qt.2
      rw [hW_eq_V r a0 hDrev_a0 qt ⟨hV12 (hV01 hqt.1), hqt.2⟩]
      rw [sub_self]
      exact hG2b.1.2.2 (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m r qt
    -- (ii) S a0 (SInv a0 m) = m on g1ConeDom V_0!
    have hRightInv : g1ModEqOn (g1ConeDom V_0)
        (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ)
          (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a0 m) a0) m := by
      let ntilde : G1ModForm := fun r q t => g2HalfFormPullInv (χInv μ a0) (lam μ a0) (J μ a0) (g1ModPiece m r) (q, t)
      let Wtilde : ℂ → G1ModForm := g2InteractionEvol (g2RevOp (B μ) a0) (fun v => χ μ (a0 - v))
        (fun v => χInv μ (a0 - v)) (fun v => lam μ (a0 - v)) (fun v => J μ (a0 - v)) ntilde
      let Vback : ℂ → G1ModForm := g2InteractionEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (Wtilde a0)
      have hW_A : ∀ r : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => Wtilde p.1 r p.2.1 p.2.2) (D_rev ×ˢ g1ConeDom V_1) :=
        hSInv_V1.2.2
      have hntilde_A : ∀ r : ℕ, AnalyticOnNhd ℂ (g1ModPiece ntilde r) (g1ConeDom V_1) := fun r =>
        ((sg2PullInv_modAnalytic hV1
          (fun k q hq => (hχInvA_f k (a0, q) ⟨ha0, hV2B (hV12 hq)⟩).comp (analyticAt_const.prod analyticAt_id))
          (fun q hq => (hlamA_f (a0, q) ⟨ha0, hq⟩).comp (analyticAt_const.prod analyticAt_id))
          (fun q hq => (hJA_f (a0, q) ⟨ha0, hq⟩).comp (analyticAt_const.prod analyticAt_id))
          (fun q hq => (hV1_map a0 ha0 q hq).2) (fun q hq => hV2B (hV1_map a0 ha0 q hq).2)
          (fun q hq => (hNonZero a0 ha0 q hq).1) (fun q hq => (hNonZero a0 ha0 q hq).2.1) hm).2.2.2.1 r).1
      have hVback_A : ∀ r : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => Vback p.1 r p.2.1 p.2.2) (D_a ×ˢ g1ConeDom V_1) := by
        have h1 := hG2b.2.2.1 ℂ Set.univ D_a V_1 V_B rZ rTheta
          (fun _ => B μ) (fun _ => χ μ) (fun _ => χInv μ) (fun _ => lam μ) (fun _ => J μ) (fun _ => Wtilde a0)
          isOpen_univ hDa hDaStar hV1 hVB hrZ hrTheta
          (fun l p hp => AnalyticAt.comp (g := fun x : ℂ × F1PhasePt => B μ x.1 (1 - (l : ℤ)) x.2.1 x.2.2)
            (f := fun x : (ℂ × ℂ) × F1PhasePt => (x.1.2, x.2)) (hBA_μ l (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χ μ x.1 x.2 i)
            (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hχA_f i (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun i p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => χInv μ x.1 x.2 i)
            (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hχInvA_f i (p.1.2, p.2) ⟨hp.1.2, hV2B (hV12 hp.2)⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => lam μ x.1 x.2)
            (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hlamA_f (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun p hp => AnalyticAt.comp (g := fun x : ℂ × G1Q => J μ x.1 x.2)
            (f := fun x : (ℂ × ℂ) × G1Q => (x.1.2, x.2)) (hJA_f (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (fun _ _ u hu q hq => (hV2_map u hu q (hV12 hq)).2.1) (fun _ _ u hu q hq => (hV2_map u hu q (hV12 hq)).2.2.2)
          (fun _ _ u hu q hq => (hNonZero u hu q hq).1) (fun _ _ u hu q hq => (hNonZero u hu q hq).2.1)
          (fun k p hp => AnalyticAt.comp (g := fun x : ℂ × G1ModPt => Wtilde x.1 k x.2.1 x.2.2)
            (f := fun x : ℂ × G1ModPt => (a0, x.2)) (hW_A k (a0, p.2) ⟨hDrev_a0, hp.2⟩) (analyticAt_const.prod analyticAt_snd))
        intro r p hp
        exact AnalyticAt.comp (g := fun x : (ℂ × ℂ) × G1ModPt => Vback x.1.2 r x.2.1 x.2.2)
          (f := fun x : ℂ × G1ModPt => (((0 : ℂ), x.1), x.2))
          (h1 r ((0, p.1), p.2) ⟨⟨trivial, hp.1⟩, hp.2⟩) ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
      -- Strong induction on r: Vback v = Wtilde (a0 - v) on g1ConeDom V_1!
      have hV_eq_W : ∀ r : ℕ, ∀ v ∈ D_a, ∀ qt ∈ g1ConeDom V_1, Vback v r qt.1 qt.2 = Wtilde (a0 - v) r qt.1 qt.2 := by
        intro r
        induction r using Nat.strong_induction_on with
        | h r ih =>
          intro v hv qt hqt
          have hdiff0 : Vback v r qt.1 qt.2 - Wtilde (a0 - v) r qt.1 qt.2 = 0 := by
            refine sg2Eq_zero_of_deriv_zero_convex hDa hDaConv hDa0 (f := fun u => Vback u r qt.1 qt.2 - Wtilde (a0 - u) r qt.1 qt.2)
              (fun u hu =>
                (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Vback p.1 r p.2.1 p.2.2) (f := fun w : ℂ => (w, qt))
                  (hVback_A r (u, qt) ⟨hu, hqt⟩) (analyticAt_id.prod analyticAt_const)).sub
                (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Wtilde p.1 r p.2.1 p.2.2) (f := fun w : ℂ => (a0 - w, qt))
                  (hW_A r (a0 - u, qt) ⟨by change a0 - (a0 - u) ∈ D_a; simpa using hu, hqt⟩)
                  ((analyticAt_const.sub analyticAt_id).prod analyticAt_const)))
              (by
                have h0 := hG2b.1.2.2 (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (Wtilde a0) r qt
                change g2InteractionPrefix _ _ _ _ _ (Wtilde a0) r r 0 qt - Wtilde (a0 - 0) r qt.1 qt.2 = 0
                rw [h0, sub_zero, sub_self])
              (fun u hu => ?_) v hv
            have ha0u : a0 - u ∈ D_rev := by change a0 - (a0 - u) ∈ D_a; simpa using hu
            have hd1 : DifferentiableAt ℂ (fun w => Vback w r qt.1 qt.2) u :=
              (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Vback p.1 r p.2.1 p.2.2) (f := fun w : ℂ => (w, qt))
                (hVback_A r (u, qt) ⟨hu, hqt⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
            have hd2_base : DifferentiableAt ℂ (fun w => Wtilde w r qt.1 qt.2) (a0 - u) :=
              (AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Wtilde p.1 r p.2.1 p.2.2) (f := fun w : ℂ => (w, qt))
                (hW_A r (a0 - u, qt) ⟨ha0u, hqt⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
            have hlin : HasDerivAt (fun w : ℂ => a0 - w) (-1 : ℂ) u := by
              have h := (hasDerivAt_const u a0).sub (hasDerivAt_id u)
              change HasDerivAt (fun w : ℂ => a0 - w) (0 - 1) u at h
              rwa [zero_sub] at h
            have hd2_has : HasDerivAt (fun w : ℂ => Wtilde (a0 - w) r qt.1 qt.2)
                (deriv (fun w => Wtilde w r qt.1 qt.2) (a0 - u) * (-1 : ℂ)) u :=
              hd2_base.hasDerivAt.comp u hlin
            rw [deriv_fun_sub hd1 hd2_has.differentiableAt, hd2_has.deriv]
            have hV_d := sg2Inter_deriv hG1 hG2b hIntFDeriv hDa hDaStar hV1 hVB hrZ hrTheta hBA_μ
              hχA_f (fun i => (hχInvA_f i).mono (Set.prod_mono Set.Subset.rfl (hV12.trans hV2B))) hlamA_f hJA_f
              (fun w hw q hq => (hV2_map w hw q (hV12 hq)).2.1) (fun w hw q hq => (hV2_map w hw q (hV12 hq)).2.2.2)
              (fun w hw q hq => (hNonZero w hw q hq).1) (fun w hw q hq => (hNonZero w hw q hq).2.1)
              (fun k x hx => show AnalyticAt ℂ (g1ModPiece (Wtilde a0) k) x from
                AnalyticAt.comp (g := fun p : ℂ × G1ModPt => Wtilde p.1 k p.2.1 p.2.2)
                  (f := fun y : G1ModPt => (a0, y)) (hW_A k (a0, x) ⟨hDrev_a0, hx⟩) (analyticAt_const.prod analyticAt_id)) r hu hqt
            have hW_d := sg2Inter_deriv hG1 hG2b hIntFDeriv hDrev hDrevStar hV1 hVB hrZ hrTheta hBrev_μ
              (fun i p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => χ μ aq.1 aq.2 i) (f := fun x : ℂ × G1Q => (a0 - x.1, x.2))
                (hχA_f i (a0 - p.1, p.2) ⟨hp.1, hp.2⟩) ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
              (fun i p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => χInv μ aq.1 aq.2 i) (f := fun x : ℂ × G1Q => (a0 - x.1, x.2))
                (hχInvA_f i (a0 - p.1, p.2) ⟨hp.1, hV2B (hV12 hp.2)⟩) ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
              (fun p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => lam μ aq.1 aq.2) (f := fun x : ℂ × G1Q => (a0 - x.1, x.2))
                (hlamA_f (a0 - p.1, p.2) ⟨hp.1, hp.2⟩) ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
              (fun p hp => AnalyticAt.comp (g := fun aq : ℂ × G1Q => J μ aq.1 aq.2) (f := fun x : ℂ × G1Q => (a0 - x.1, x.2))
                (hJA_f (a0 - p.1, p.2) ⟨hp.1, hp.2⟩) ((analyticAt_const.sub analyticAt_fst).prod analyticAt_snd))
              (fun w hw q hq => (hV2_map _ hw q (hV12 hq)).2.1) (fun w hw q hq => (hV2_map _ hw q (hV12 hq)).2.2.2)
              (fun w hw q hq => (hNonZero _ hw q hq).1) (fun w hw q hq => (hNonZero _ hw q hq).2.1)
              hntilde_A r ha0u hqt
            change deriv (fun w => g2InteractionPrefix _ _ _ _ _ (Wtilde a0) r r w qt) u -
              deriv (fun w => g2InteractionPrefix _ _ _ _ _ ntilde r r w qt) (a0 - u) * (-1) = 0
            rw [hV_d, hW_d, mul_neg_one, sub_neg_eq_add, ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun dIdx hdIdx => ?_
            have hlt : r - 1 - dIdx < r := by have := Finset.mem_range.mp hdIdx; omega
            have hsub_u : a0 - (a0 - u) = u := sub_sub_cancel a0 u
            have hq1_VB : χInv μ u qt.1 ∈ V_B := (hV2_map u hu qt.1 (hV12 hqt.1)).2.1
            let O_u : Set G1Q := {w ∈ V_B | χ μ u w ∈ V_1}
            have hOu_open : IsOpen O_u :=
              (continuousOn_pi.mpr fun k q hq => ((hχA_f k (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt).isOpen_inter_preimage hVB hV1
            have hq1_Ov : χInv μ u qt.1 ∈ O_u := ⟨hq1_VB, by rw [(hV2_map u hu qt.1 (hV12 hqt.1)).2.2.2]; exact hqt.1⟩
            have ht1_ne : (lam μ u (χInv μ u qt.1))⁻¹ * qt.2 ≠ 0 :=
              mul_ne_zero (inv_ne_zero (hNonZero u hu _ hq1_VB).1) hqt.2
            have hEq_O : Set.EqOn
                (g2HalfFormPull (χ μ u) (lam μ u) (J μ u)
                  (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (Wtilde a0) (r - 1 - dIdx) (r - 1 - dIdx) u))
                (g2HalfFormPull (χ μ u) (lam μ u) (J μ u)
                  (g2InteractionPrefix (g2RevOp (B μ) a0) (fun x => χ μ (a0 - x)) (fun x => χInv μ (a0 - x))
                    (fun x => lam μ (a0 - x)) (fun x => J μ (a0 - x)) ntilde (r - 1 - dIdx) (r - 1 - dIdx) (a0 - u)))
                (g1ConeDom O_u) := fun w hw => by
              unfold g2HalfFormPull
              congr 1
              exact ih (r - 1 - dIdx) hlt u hu (χ μ u w.1, lam μ u w.1 * w.2)
                ⟨hw.1.2, mul_ne_zero (hNonZero u hu w.1 hw.1.1).1 hw.2⟩
            have hcongr := sg2HigherDropOp_congr (sg2ConeDom_isOpen hOu_open) (B μ u) (dIdx + 1)
              hEq_O (show (χInv μ u qt.1, (lam μ u (χInv μ u qt.1))⁻¹ * qt.2) ∈ g1ConeDom O_u from ⟨hq1_Ov, ht1_ne⟩)
            unfold g2HalfFormPullInv
            change (J μ u (χInv μ u qt.1))⁻¹ *
                g2HigherDropOp (B μ u) (dIdx + 1)
                  (g2HalfFormPull (χ μ u) (lam μ u) (J μ u)
                    (g2InteractionPrefix (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (Wtilde a0) (r - 1 - dIdx) (r - 1 - dIdx) u))
                  (χInv μ u qt.1, (lam μ u (χInv μ u qt.1))⁻¹ * qt.2) +
                (J μ (a0 - (a0 - u)) (χInv μ (a0 - (a0 - u)) qt.1))⁻¹ *
                g2HigherDropOp (f1ZSmul (-1) (B μ (a0 - (a0 - u)))) (dIdx + 1)
                  (g2HalfFormPull (χ μ (a0 - (a0 - u))) (lam μ (a0 - (a0 - u))) (J μ (a0 - (a0 - u)))
                    (g2InteractionPrefix (g2RevOp (B μ) a0) (fun x => χ μ (a0 - x)) (fun x => χInv μ (a0 - x))
                      (fun x => lam μ (a0 - x)) (fun x => J μ (a0 - x)) ntilde (r - 1 - dIdx) (r - 1 - dIdx) (a0 - u)))
                  (χInv μ (a0 - (a0 - u)) qt.1, (lam μ (a0 - (a0 - u)) (χInv μ (a0 - (a0 - u)) qt.1))⁻¹ * qt.2) = 0
            rw [hsub_u, sg2HigherDropOp_smul (-1), hcongr]; ring
          exact sub_eq_zero.mp hdiff0
      have hloc := hG2b.2.1 D_a V_1 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)
        (g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a0 m) (Wtilde a0)
        hV1 hVB hDaStar
        (fun u hu => continuousOn_pi.mpr fun k q hq =>
          ((hχA_f k (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
        (fun u hu q hq => (hV2_map u hu q (hV12 hq)).2.1)
        (fun u hu q hq => (hV2_map u hu q (hV12 hq)).2.2.2)
        (fun u hu q hq => ((hlamA_f (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
        (fun u hu q hq => (hNonZero u hu q hq).1) hSInv_V1.1
      intro r qt hqt
      have hqV2 : qt.1 ∈ V_2 := hV12 (hV01 hqt.1)
      have hΨ_V1 : (χ μ a0 qt.1, lam μ a0 qt.1 * qt.2) ∈ g1ConeDom V_1 :=
        ⟨(hV0_map a0 ha0 qt.1 hqt.1).1, mul_ne_zero (hNonZero a0 ha0 qt.1 (hV2B hqV2)).1 hqt.2⟩
      unfold g2TangentEvol g2HalfFormPull g2InteractionEvol g1ModPiece
      dsimp only
      rw [hloc r a0 ha0 _ hΨ_V1]
      change J μ a0 qt.1 * Vback a0 r (χ μ a0 qt.1) (lam μ a0 qt.1 * qt.2) = m r qt.1 qt.2
      rw [hV_eq_W r a0 ha0 _ hΨ_V1, sub_self]
      have hW0 := hG2b.1.2.2 (g2RevOp (B μ) a0) (fun v => χ μ (a0 - v)) (fun v => χInv μ (a0 - v))
        (fun v => lam μ (a0 - v)) (fun v => J μ (a0 - v)) ntilde r (χ μ a0 qt.1, lam μ a0 qt.1 * qt.2)
      change J μ a0 qt.1 * g2InteractionPrefix _ _ _ _ _ ntilde r r 0 _ = m r qt.1 qt.2
      rw [hW0]
      unfold ntilde g2HalfFormPullInv g1ModPiece
      dsimp only
      have hinvq : χInv μ a0 (χ μ a0 qt.1) = qt.1 := (hV2_map a0 ha0 qt.1 hqV2).2.2.1
      have hJne : J μ a0 qt.1 ≠ 0 := (hNonZero a0 ha0 qt.1 (hV2B hqV2)).2.1
      have hlamne : lam μ a0 qt.1 ≠ 0 := (hNonZero a0 ha0 qt.1 (hV2B hqV2)).1
      rw [hinvq, ← mul_assoc, mul_inv_cancel₀ hJne, one_mul, ← mul_assoc, inv_mul_cancel₀ hlamne, one_mul]
    exact ⟨hSInv_V1.2.1, hLeftInv, hRightInv⟩

/-! ### 5D. Parts 3e & 3f: Exact Semilinearity and Locality -/

private lemma sg2DirD_param_iter_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {D : Set ℂ} {W : Set E} (hD : IsOpen D) (hW : IsOpen W)
    {F : ℂ → E → ℂ} (hFA : AnalyticOnNhd ℂ (fun p : ℂ × E => F p.1 p.2) (D ×ˢ W)) :
    ∀ a ∈ D, ∀ x ∈ W,
      deriv (fun u => (sg2DirD v)^[k] (F u) x) a =
        (sg2DirD v)^[k] (fun y => deriv (fun u => F u y) a) x :=
  fun _ ha _ hx => sg2DirD_param_deriv v hD hW hFA k ha hx

private lemma sg2Part3e
    (hF1 : T_f_1_local_model_v1) (hG1 : T_g_1_local_model_v1)
    (hG2a : T_g_2a_leading_and_conj_v1) (hG2b : T_g_2b_inter_engine_v1)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hS : IsOpen S_μ) (hDaConv : Convex ℝ D_a) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B μ a))
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hFlow : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hlamA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B)) :
    ∀ μ ∈ S_μ, ∀ (mOp d : ℤ) (P : F1ZSym) (φ : ℂ → F1ZSym → F1ZSym) (m : G1ModForm),
      f1ZIsAnalytic mOp (g1Tube V_2 rZ rTheta) P →
      g1ModIsAnalytic d (g1ConeDom V_2) m →
      (∀ a ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_1 rZ rTheta) (φ a P)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => φ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
        (D_a ×ˢ g1Tube V_1 rZ rTheta)) →
      f1ZEqOn (g1Tube V_1 rZ rTheta) (φ 0 P) P →
      (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_1 rZ rTheta,
        deriv (fun u => φ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
          f1ZComm 1 mOp (B μ a) (φ a P) (mOp - (l : ℤ)) pt.1 pt.2) →
      ∀ a ∈ D_a,
        g1ModEqOn (g1ConeDom V_1)
          (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1Act mOp P m) a)
          (g1Act mOp (φ a P) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) := by
  intro μ hμ mOp d P φ m hP hm hφA hφ_joint hφ0 hφODE
  obtain ⟨hDa, _hDa0, hDaStar, _hV0, hV1, hV2, hVB, _hV01, hV12, hV2B, hχA_f, hχInvA_f,
    hlamA_f, hJA_f, _hV0_map, hV1_map, hV2_map, hNonZero, _hInit0, _hODE_flow⟩ := hFlow μ hμ
  have hW1 : IsOpen (g1ConeDom V_1) := sg2ConeDom_isOpen hV1
  have hW10 : ∀ qt ∈ g1ConeDom V_1, qt.2 ≠ 0 := fun _ h => h.2
  have hU1 : IsOpen (g1Tube V_1 rZ rTheta) := sg2Tube_isOpen hV1
  have hG1_V1 := hG1.2.2.2.1 V_1 rZ rTheta hV1 hrZ hrTheta
  have hG1_V2 := hG1.2.2.2.1 V_2 rZ rTheta hV2 hrZ hrTheta
  have hPmA : g1ModIsAnalytic (mOp + d) (g1ConeDom V_2) (g1Act mOp P m) := hG1_V2.1 mOp d P m hP hm
  have h3a := sg2Part3a hG1 hG2a hG2b hIntFDeriv hS hDaConv hrZ hrTheta hB_skew hBA hB_gev hFlow hχA hχInvA hlamA hJA
  have hSm := h3a μ hμ d m hm
  have hSPm := h3a μ hμ (mOp + d) (g1Act mOp P m) hPmA
  have hS_joint : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × G1ModPt => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m p.1 r p.2.1 p.2.2)
      (D_a ×ˢ g1ConeDom V_1) := by
    have hc := (sg2Part3c hG2b hS hrZ hrTheta hB_skew hBA hB_gev hFlow hχA hχInvA hlamA hJA d (fun _ => m)
      (fun _ _ => hm) (fun r p hp => ((hm.2.2.2.1 r).1 p.2 hp.2).comp analyticAt_snd)
      (fun _ K_W2 _ _ hKW2 hKW2sub => by
        obtain ⟨M0, A0, hM0, hA0, h0⟩ := hm.2.2.2.2 K_W2 hKW2 hKW2sub
        exact ⟨M0, A0, hM0, hA0, fun _ _ => ⟨hM0, hA0, h0⟩⟩)).1
    intro r p hp
    exact AnalyticAt.comp
      (g := fun x : (E_μ × ℂ) × G1ModPt =>
        g2TangentEvol (B x.1.1) (χ x.1.1) (χInv x.1.1) (lam x.1.1) (J x.1.1) m x.1.2 r x.2.1 x.2.2)
      (f := fun x : ℂ × G1ModPt => ((μ, x.1), x.2))
      (hc r ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩) ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
  let F : ℂ → G1ModForm := fun u => g1Act mOp (φ u P) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u)
  have htc_ana_deriv : ∀ (l h : ℕ) (β : Fin 2 → ℕ) (q : G1Q), q ∈ V_1 →
      AnalyticOnNhd ℂ (fun u => g1SymTaylorCoeff mOp (φ u P) l h β q) D_a ∧
      ∀ a ∈ D_a, deriv (fun u => g1SymTaylorCoeff mOp (φ u P) l h β q) a =
        g1SymTaylorCoeff mOp (f1ZComm 1 mOp (B μ a) (φ a P)) l h β q := by
    intro l h β q hq
    let pt0 : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
    have hpt : pt0 ∈ g1Tube V_1 rZ rTheta := sg2Embed_mem_tube hrZ hrTheta hq
    have hD1 := sg2DirD_param_iter_analyticOnNhd (sg2DirP 2) (β 1) (hDa.prod hU1) (hφ_joint l)
    have hD2 := sg2DirD_param_iter_analyticOnNhd (sg2DirP 1) (β 0) (hDa.prod hU1) hD1
    have hD3 := sg2DirD_param_iter_analyticOnNhd (sg2DirY 0) h (hDa.prod hU1) hD2
    have hD3_u : ∀ u ∈ D_a, AnalyticAt ℂ (fun v : ℂ =>
        ((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[β 0]
          ((sg2DirD (sg2DirP 2))^[β 1] (fun x : F1PhasePt => φ v P (mOp - (l : ℤ)) x.1 x.2)))) pt0) u :=
      fun u hu => AnalyticAt.comp
        (g := fun p : ℂ × F1PhasePt =>
          ((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[β 0]
            ((sg2DirD (sg2DirP 2))^[β 1] (fun x : F1PhasePt => φ p.1 P (mOp - (l : ℤ)) x.1 x.2)))) p.2)
        (f := fun v : ℂ => (v, pt0)) (hD3 (u, pt0) ⟨hu, hpt⟩) (analyticAt_id.prod analyticAt_const)
    have hfun : (fun u => g1SymTaylorCoeff mOp (φ u P) l h β q) =
        fun u => ((h.factorial * (β 0).factorial * (β 1).factorial : ℂ))⁻¹ *
          ((sg2DirD (sg2DirY 0))^[h] ((sg2DirD (sg2DirP 1))^[β 0]
            ((sg2DirD (sg2DirP 2))^[β 1] (fun x : F1PhasePt => φ u P (mOp - (l : ℤ)) x.1 x.2)))) pt0 :=
      funext fun u => by unfold g1SymTaylorCoeff f1ZPiece; simp only [sg2DY_eq, sg2DP_eq, pt0]
    refine ⟨fun u hu => by
      rw [hfun]
      exact analyticAt_const.mul (hD3_u u hu),
      fun a ha => ?_⟩
    rw [hfun, deriv_const_mul _ (hD3_u a ha).differentiableAt]
    rw [sg2DirD_param_iter_deriv (sg2DirY 0) h hDa hU1
      (F := fun u y => (sg2DirD (sg2DirP 1))^[β 0] ((sg2DirD (sg2DirP 2))^[β 1]
        (fun x : F1PhasePt => φ u P (mOp - (l : ℤ)) x.1 x.2)) y) hD2 a ha pt0 hpt]
    have hstep1 : Set.EqOn (fun y => deriv (fun u => (sg2DirD (sg2DirP 1))^[β 0]
          ((sg2DirD (sg2DirP 2))^[β 1] (fun x : F1PhasePt => φ u P (mOp - (l : ℤ)) x.1 x.2)) y) a)
        ((sg2DirD (sg2DirP 1))^[β 0] ((sg2DirD (sg2DirP 2))^[β 1]
          (fun x : F1PhasePt => f1ZComm 1 mOp (B μ a) (φ a P) (mOp - (l : ℤ)) x.1 x.2)))
        (g1Tube V_1 rZ rTheta) := by
      intro y hy
      dsimp only
      rw [sg2DirD_param_iter_deriv (sg2DirP 1) (β 0) hDa hU1
        (F := fun u z => (sg2DirD (sg2DirP 2))^[β 1] (fun x : F1PhasePt => φ u P (mOp - (l : ℤ)) x.1 x.2) z)
        hD1 a ha y hy]
      refine sg2DirD_iter_congr (sg2DirP 1) (β 0) hU1 (fun z hz => ?_) hy
      rw [sg2DirD_param_iter_deriv (sg2DirP 2) (β 1) hDa hU1
        (F := fun u x => φ u P (mOp - (l : ℤ)) x.1 x.2) (hφ_joint l) a ha z hz]
      exact sg2DirD_iter_congr (sg2DirP 2) (β 1) hU1 (fun w hw => hφODE a ha l w hw) hz
    rw [sg2DirD_iter_congr (sg2DirY 0) h hU1 hstep1 hpt]
    unfold g1SymTaylorCoeff f1ZPiece; simp only [sg2DY_eq, sg2DP_eq, pt0]
  have hW_ana_deriv : ∀ (h : ℕ) (s : ℤ) (β : Fin 2 → ℕ) (r' : ℕ) (qt : G1ModPt), qt ∈ g1ConeDom V_1 →
      AnalyticOnNhd ℂ (fun u => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β
        (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r') x)) qt) D_a ∧
      ∀ a ∈ D_a, deriv (fun u => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β
          (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r') x)) qt) a =
        (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β
          (g1ModPiece (g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) r') x)) qt := by
    intro h s β r' qt hqt
    have hD1 := sg2DirD_param_iter_analyticOnNhd (sg2DirQ 0) (β 0) (hDa.prod hW1) (hS_joint r')
    have hD2 := sg2DirD_param_iter_analyticOnNhd (sg2DirQ 1) (β 1) (hDa.prod hW1) hD1
    have hExp : ∀ u ∈ D_a, (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β
        (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r') x)) qt =
        (-1 : ℂ) ^ h * ∑ k ∈ Finset.range (h + 1),
          (Nat.choose h k : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - k) *
            qt.2 ^ (s - (h : ℤ) + (k : ℤ)) *
            (sg2DirD sg2DirT)^[k] ((sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
              (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r'))) qt := by
      intro u hu
      have hQ_u : AnalyticOnNhd ℂ (g1ModIterQ β (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r')) (g1ConeDom V_1) :=
        fun x hx => by
          have h1 : AnalyticAt ℂ (fun y : G1ModPt => (sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
              (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r')) y) x :=
            AnalyticAt.comp
              (g := fun px : ℂ × G1ModPt => (sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
                (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m px.1) r')) px.2)
              (f := fun y : G1ModPt => (u, y)) (hD2 (u, x) ⟨hu, hx⟩) (analyticAt_const.prod analyticAt_id)
          simpa only [g1ModIterQ, sg2ModDq_eq] using h1
      rw [hG1.2.1.2.2.2.2 _ _ h s hW1 hW10 hQ_u qt hqt]
      simp only [g1ModIterT, g1ModIterQ, sg2ModDt_eq, sg2ModDq_eq]
    have hSumA : AnalyticOnNhd ℂ (fun u => (-1 : ℂ) ^ h * ∑ k ∈ Finset.range (h + 1),
        (Nat.choose h k : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - k) *
          qt.2 ^ (s - (h : ℤ) + (k : ℤ)) *
          (sg2DirD sg2DirT)^[k] ((sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
            (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r'))) qt) D_a := by
      intro u hu
      refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ?_)
      have hD3 := sg2DirD_param_iter_analyticOnNhd sg2DirT k (hDa.prod hW1) hD2
      exact AnalyticAt.comp
        (g := fun p : ℂ × G1ModPt => (sg2DirD sg2DirT)^[k] ((sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
          (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m p.1) r'))) p.2)
        (f := fun v : ℂ => (v, qt)) (hD3 (u, qt) ⟨hu, hqt⟩) (analyticAt_id.prod analyticAt_const)
    refine ⟨fun u hu => (hSumA u hu).congr (Filter.eventuallyEq_of_mem (hDa.mem_nhds hu) fun v hv => (hExp v hv).symm),
      fun a ha => ?_⟩
    have hD3_a : ∀ k : ℕ, AnalyticAt ℂ (fun v : ℂ =>
        (sg2DirD sg2DirT)^[k] ((sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
          (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m v) r'))) qt) a := fun k =>
      AnalyticAt.comp
        (g := fun p : ℂ × G1ModPt => (sg2DirD sg2DirT)^[k] ((sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
          (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m p.1) r'))) p.2)
        (f := fun v : ℂ => (v, qt))
        ((sg2DirD_param_iter_analyticOnNhd sg2DirT k (hDa.prod hW1) hD2) (a, qt) ⟨ha, hqt⟩)
        (analyticAt_id.prod analyticAt_const)
    have hev : (fun u => (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β
        (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r') x)) qt) =ᶠ[𝓝 a]
        (fun u => (-1 : ℂ) ^ h * ∑ k ∈ Finset.range (h + 1),
          (Nat.choose h k : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - k) *
            qt.2 ^ (s - (h : ℤ) + (k : ℤ)) *
            (sg2DirD sg2DirT)^[k] ((sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
              (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r'))) qt) :=
      Filter.eventuallyEq_of_mem (hDa.mem_nhds ha) fun u hu => hExp u hu
    have hTerm_diff : ∀ k ∈ Finset.range (h + 1), DifferentiableAt ℂ (fun u =>
        (Nat.choose h k : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - k) *
          qt.2 ^ (s - (h : ℤ) + (k : ℤ)) *
          (sg2DirD sg2DirT)^[k] ((sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
            (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r'))) qt) a :=
      fun k _ => (analyticAt_const.mul (hD3_a k)).differentiableAt
    rw [hev.deriv_eq, deriv_const_mul _ (DifferentiableAt.fun_sum hTerm_diff)]
    rw [deriv_fun_sum hTerm_diff]
    have hB_skew_V1 : g2IsTangentSkewOp (g1Tube V_1 rZ rTheta) (B μ a) :=
      sg2B_skew_mono hV1 (hV12.trans hV2B) (hB_skew μ hμ a ha)
    have hTactA : g1ModIsAnalytic d (g1ConeDom V_1)
        (g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) :=
      ((hG2a.1 V_1 rZ rTheta (B μ a) hV1 hrZ hrTheta hB_skew_V1).2.1 d _ (hSm.2.1 a ha).1).2.1
    have hQTactA : AnalyticOnNhd ℂ (g1ModIterQ β
        (g1ModPiece (g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) r')) (g1ConeDom V_1) := by
      have h1 := sg2DirD_iter_analyticOnNhd (sg2DirQ 0) (β 0) (hTactA.2.2.2.1 r').1
      have h2 := sg2DirD_iter_analyticOnNhd (sg2DirQ 1) (β 1) h1
      simpa only [g1ModIterQ, sg2ModDq_eq] using h2
    rw [hG1.2.1.2.2.2.2 _ _ h s hW1 hW10 hQTactA qt hqt]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv_const_mul _ (hD3_a k).differentiableAt]
    congr 1
    rw [sg2DirD_param_iter_deriv sg2DirT k hDa hW1
      (F := fun u y => (sg2DirD (sg2DirQ 1))^[β 1] ((sg2DirD (sg2DirQ 0))^[β 0]
        (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r')) y) hD2 a ha qt hqt]
    unfold g1ModIterT g1ModIterQ; simp only [sg2ModDt_eq, sg2ModDq_eq]
    refine sg2DirD_iter_congr sg2DirT k hW1 (fun y hy => ?_) hqt
    rw [sg2DirD_param_iter_deriv (sg2DirQ 1) (β 1) hDa hW1
      (F := fun u z => (sg2DirD (sg2DirQ 0))^[β 0]
        (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r') z) hD1 a ha y hy]
    refine sg2DirD_iter_congr (sg2DirQ 1) (β 1) hW1 (fun z hz => ?_) hy
    rw [sg2DirD_param_iter_deriv (sg2DirQ 0) (β 0) hDa hW1
      (F := fun u w => g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r' w) (hS_joint r') a ha z hz]
    exact sg2DirD_iter_congr (sg2DirQ 0) (β 0) hW1 (fun w hw => (hSm.2.1 a ha).2.2 r' w hw) hz
  -- Now verify the 4 hypotheses of sg2Part3a uniqueness for F!
  have hUniq := hSPm.2.2 F
    (fun r qt hqt u hu => by
      unfold F g1Act
      refine Finset.analyticAt_fun_sum _ fun r0 _ => Finset.analyticAt_fun_sum _ fun l _ =>
        Finset.analyticAt_fun_sum _ fun h _ => Finset.analyticAt_fun_sum _ fun b0 _ => ?_
      dsimp only
      exact ((htc_ana_deriv l h ![b0, r - r0 - l - h - b0] qt.1 hqt.1).1 u hu).mul
        ((hW_ana_deriv h (mOp - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ))
          ![b0, r - r0 - l - h - b0] r0 qt hqt).1 u hu))
    (fun a ha => hG1_V1.1 mOp d (φ a P) _ (hφA a ha) (hSm.2.1 a ha).1)
    (fun r qt hqt => hG1_V1.2.1 mOp (φ 0 P) P _ m hφ0 hSm.1 r qt hqt)
    (fun a ha r qt hqt => by
      -- Differentiate g1Act term by term
      have hderiv_F : deriv (fun u => F u r qt.1 qt.2) a =
          g1Act mOp (f1ZComm 1 mOp (B μ a) (φ a P)) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) r qt.1 qt.2 +
          g1Act mOp (φ a P) (g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) r qt.1 qt.2 := by
        unfold F g1Act
        have hd_term : ∀ r0 l h b0 : ℕ,
            DifferentiableAt ℂ (fun u =>
              g1SymTaylorCoeff mOp (φ u P) l h ![b0, r - r0 - l - h - b0] qt.1 *
                (g1WeylZ^[h] (fun x => x.2 ^ (mOp - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r - r0 - l - h - b0]
                    (g1ModPiece (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m u) r0) x)) qt) a :=
          fun r0 l h b0 => ((htc_ana_deriv l h ![b0, r - r0 - l - h - b0] qt.1 hqt.1).1 a ha).differentiableAt.mul
            ((hW_ana_deriv h _ ![b0, r - r0 - l - h - b0] r0 qt hqt).1 a ha).differentiableAt
        rw [deriv_fun_sum fun r0 _ => DifferentiableAt.fun_sum fun l _ =>
              DifferentiableAt.fun_sum fun h _ => DifferentiableAt.fun_sum fun b0 _ => hd_term r0 l h b0,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        rw [deriv_fun_sum fun l _ => DifferentiableAt.fun_sum fun h _ =>
              DifferentiableAt.fun_sum fun b0 _ => hd_term r0 l h b0,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [deriv_fun_sum fun h _ => DifferentiableAt.fun_sum fun b0 _ => hd_term r0 l h b0,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [deriv_fun_sum fun b0 _ => hd_term r0 l h b0, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b0 _ => ?_
        dsimp only
        rw [deriv_fun_mul ((htc_ana_deriv l h ![b0, r - r0 - l - h - b0] qt.1 hqt.1).1 a ha).differentiableAt
              ((hW_ana_deriv h _ ![b0, r - r0 - l - h - b0] r0 qt hqt).1 a ha).differentiableAt,
            (htc_ana_deriv l h ![b0, r - r0 - l - h - b0] qt.1 hqt.1).2 a ha,
            (hW_ana_deriv h _ ![b0, r - r0 - l - h - b0] r0 qt hqt).2 a ha]
      rw [hderiv_F]
      -- Now apply commutator identity + associativity + order-shift!
      have hB_skew_V1 : g2IsTangentSkewOp (g1Tube V_1 rZ rTheta) (B μ a) :=
        sg2B_skew_mono hV1 (hV12.trans hV2B) (hB_skew μ hμ a ha)
      have hB_ana_V1 : f1ZIsAnalytic 1 (g1Tube V_1 rZ rTheta) (B μ a) := hB_skew_V1.1
      have hComm_ana : f1ZIsAnalytic mOp (g1Tube V_1 rZ rTheta) (f1ZComm 1 mOp (B μ a) (φ a P)) := by
        have h1 := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 (g1Tube V_1 rZ rTheta) 1 mOp (B μ a) (φ a P) hB_ana_V1 (hφA a ha)
        have hm_eq : (1 : ℤ) + mOp - 1 = mOp := by omega
        rwa [hm_eq] at h1
      have hShift := (hG1_V1.2.2.2.2.2.2.2.2 mOp (1 + mOp) d (f1ZComm 1 mOp (B μ a) (φ a P)) _
        (by omega) hComm_ana (hSm.2.1 a ha).1).2 r qt hqt
      have htoNat : (1 + mOp - mOp).toNat = 1 := by
        have : (1 + mOp - mOp : ℤ) = 1 := by omega
        rw [this]; rfl
      rw [htoNat] at hShift
      rw [← hShift]
      have hP1A := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (g1Tube V_1 rZ rTheta) 1 mOp (B μ a) (φ a P) hB_ana_V1 (hφA a ha)
      have hP2A' := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (g1Tube V_1 rZ rTheta) mOp 1 (φ a P) (B μ a) (hφA a ha) hB_ana_V1
      have hP2A : f1ZIsAnalytic (1 + mOp) (g1Tube V_1 rZ rTheta) (f1ZProd mOp 1 (φ a P) (B μ a)) := by
        rwa [add_comm] at hP2A'
      have hNegP2A := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 (g1Tube V_1 rZ rTheta) (1 + mOp) (-1) _ hP2A
      have hComm_eq : f1ZEqOn (g1Tube V_1 rZ rTheta) (f1ZComm 1 mOp (B μ a) (φ a P))
          (f1ZAdd (f1ZProd 1 mOp (B μ a) (φ a P)) (f1ZSmul (-1) (f1ZProd mOp 1 (φ a P) (B μ a)))) :=
        fun deg x _ => by unfold f1ZComm f1ZSub f1ZAdd f1ZSmul; ring
      rw [hG1_V1.2.1 (1 + mOp) _ _ _ _ hComm_eq (fun _ _ _ => rfl) (r + 1) qt hqt,
          hG1_V1.2.2.2.1 (1 + mOp) d _ _ _ hP1A hNegP2A (hSm.2.1 a ha).1 (r + 1) qt hqt]
      unfold g1ModAdd
      rw [hG1_V1.2.2.2.2.1 (1 + mOp) d (-1) _ _ hP2A (hSm.2.1 a ha).1 (r + 1) qt hqt]
      unfold g1ModSmul
      rw [hG1_V1.2.2.2.2.2.2.2.1 1 mOp d (B μ a) (φ a P) _ hB_ana_V1 (hφA a ha) (hSm.2.1 a ha).1 (r + 1) qt hqt]
      have hAssoc2 : g1Act (1 + mOp) (f1ZProd mOp 1 (φ a P) (B μ a))
          (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) (r + 1) qt.1 qt.2 =
          g1Act mOp (φ a P) (g1Act 1 (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) (r + 1) qt.1 qt.2 := by
        have h1 := hG1_V1.2.2.2.2.2.2.2.1 mOp 1 d (φ a P) (B μ a) _ (hφA a ha) hB_ana_V1 (hSm.2.1 a ha).1 (r + 1) qt hqt
        simpa [add_comm] using h1
      rw [hAssoc2]
      -- Show g1Act mOp (φ a P) (g1Act 1 (B μ a) S_a(m)) (r + 1) = g1Act mOp (φ a P) (g1TangentAct (B μ a) S_a(m)) r!
      have hShiftS : g1Act mOp (φ a P) (g1Act 1 (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) (r + 1) qt.1 qt.2 =
          g1Act mOp (φ a P) (g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) r qt.1 qt.2 := by
        have hZero0 : ∀ x ∈ g1ConeDom V_1, g1Act 1 (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a) 0 x.1 x.2 = 0 :=
          ((hG2a.1 V_1 rZ rTheta (B μ a) hV1 hrZ hrTheta hB_skew_V1).2.1 d _ (hSm.2.1 a ha).1).1
        have hWeyl0 : ∀ (h : ℕ) (s : ℤ) (β : Fin 2 → ℕ),
            (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β
              (g1ModPiece (g1Act 1 (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) 0) x)) qt = 0 := by
          intro h s β
          have hW0 : ∀ k : ℕ, ∀ {u : G1ModPt → ℂ}, (∀ x ∈ g1ConeDom V_1, u x = 0) →
              ∀ x ∈ g1ConeDom V_1, g1WeylZ^[k] u x = 0 := by
            intro k; induction k with
            | zero => intro u hu x hx; exact hu x hx
            | succ k ihk =>
              intro u hu x hx
              rw [Function.iterate_succ_apply']
              have hd0 : g1ModDt (g1WeylZ^[k] u) x = 0 := by
                rw [sg2ModDt_eq, sg2DirD_congr sg2DirT hW1 (fun y hy => ihk hu y hy) hx]
                exact sg2DirD_const sg2DirT 0 x
              change -g1ModDt (g1WeylZ^[k] u) x + 1 / (2 * x.2) * (g1WeylZ^[k] u x) = 0
              rw [hd0, ihk hu x hx]; ring
          refine hW0 h (fun x hx => ?_) qt hqt
          have hQ0 : g1ModIterQ β (g1ModPiece (g1Act 1 (B μ a)
              (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) 0) x = 0 := by
            have hEq0 : Set.EqOn (g1ModPiece (g1Act 1 (B μ a)
                (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) 0)
                (fun _ => 0) (g1ConeDom V_1) := fun y hy => hZero0 y hy
            rw [sg2ModIterQ_congr hW1 β hEq0 hx]
            unfold g1ModIterQ; simp only [sg2ModDq_eq]
            have h0fn : (sg2DirD (sg2DirQ 0))^[β 0] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 :=
              funext fun y => sg2DirD_iter_const (sg2DirQ 0) (β 0) y
            rw [h0fn, sg2DirD_iter_const]
          rw [hQ0, mul_zero]
        -- Peel off the r0 = 0 term in the outermost sum of g1Act via sum_range_succ'!
        let innerAct : G1ModForm := g1Act 1 (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)
        change g1Act mOp (φ a P) innerAct (r + 1) qt.1 qt.2 =
          g1Act mOp (φ a P) (g1TangentAct (B μ a) (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a)) r qt.1 qt.2
        unfold g1Act
        rw [Finset.sum_range_succ']
        have hZeroTerm : ∑ l ∈ Finset.range (r + 1 + 1 - 0),
            ∑ h ∈ Finset.range (r + 1 + 1 - 0 - l),
              ∑ b0 ∈ Finset.range (r + 1 + 1 - 0 - l - h),
                (let b1 := r + 1 - 0 - l - h - b0
                 let β : Fin 2 → ℕ := ![b0, b1]
                 let s : ℤ := mOp - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
                 g1SymTaylorCoeff mOp (φ a P) l h β qt.1 *
                   (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β (g1ModPiece innerAct 0) x)) qt) = 0 := by
          refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
          dsimp only; rw [hWeyl0, mul_zero]
        rw [hZeroTerm, add_zero]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        have hsub1 : r + 1 + 1 - (r0 + 1) = r + 1 - r0 := by omega
        have hsub2 : r + 1 - (r0 + 1) = r - r0 := by omega
        simp only [hsub1, hsub2]
        rfl
      rw [hShiftS]; change _ = g1Act 1 (B μ a) (F a) (r + 1) qt.1 qt.2; ring)
  intro a ha r qt hqt
  exact (hUniq a ha r qt hqt).symm

private lemma sg2Part3f
    (hG2b : T_g_2b_inter_engine_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hFlow : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) :
    ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (V_loc : Set G1Q) (m₁ m₂ : G1ModForm),
      IsOpen V_loc → V_loc ⊆ V_2 →
      g1ModEqOn (g1ConeDom V_loc) m₁ m₂ →
      ∀ qt ∈ g1ConeDom V_1, χ μ a qt.1 ∈ V_loc →
        ∀ r : ℕ, g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₁ a r qt.1 qt.2 =
          g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₂ a r qt.1 qt.2 := by
  intro μ hμ a ha V_loc m₁ m₂ hVloc hVloc2 hm qt hqt hχloc r
  obtain ⟨_, _, hDaStar, _, _, _, hVB, _, hV12, hV2B, hχA_f, _, hlamA_f, _, _, _, hV2_map, hNonZero, _, _⟩ := hFlow μ hμ
  have hloc := hG2b.2.1 D_a V_loc V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m₁ m₂ hVloc hVB hDaStar
    (fun u hu => continuousOn_pi.mpr fun k q hq =>
      ((hχA_f k (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
    (fun u hu q hq => (hV2_map u hu q (hVloc2 hq)).2.1)
    (fun u hu q hq => (hV2_map u hu q (hVloc2 hq)).2.2.2)
    (fun u hu q hq => ((hlamA_f (u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
    (fun u hu q hq => (hNonZero u hu q hq).1) hm
  unfold g2TangentEvol g2HalfFormPull g2InteractionEvol g1ModPiece
  dsimp only
  congr 1
  exact hloc r a ha (χ μ a qt.1, lam μ a qt.1 * qt.2)
    ⟨hχloc, mul_ne_zero (hNonZero a ha qt.1 (hV2B (hV12 hqt.1))).1 hqt.2⟩

/-- Constructive Stage-2c proof of `T_g_2c_evol_properties_v1` (Part 3a–3f of Lemma G.2). -/
theorem S_g_2c_evol_properties_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hG1 : T_g_1_local_model_v1)
    (hG2a : T_g_2a_leading_and_conj_v1)
    (hG2b : T_g_2b_inter_engine_v1) :
    T_g_2c_evol_properties_v1 := by
  intro E_μ _ _ _ S_μ D_a V_0 V_1 V_2 V_B rZ rTheta B χ χInv lam J
    hS hDaConv hrZ hrTheta _ hB_skew hBA hB_gev hFlow hχA hχInvA hlamA hJA
  exact ⟨sg2Part3a hG1 hG2a hG2b hIntFDeriv hS hDaConv hrZ hrTheta hB_skew hBA hB_gev hFlow hχA hχInvA hlamA hJA,
    sg2Part3b hG1 hG2a hG2b hIntFDeriv hS hDaConv hrZ hrTheta hB_skew hBA hB_gev hFlow hχA hχInvA hlamA hJA,
    sg2Part3c hG2b hS hrZ hrTheta hB_skew hBA hB_gev hFlow hχA hχInvA hlamA hJA,
    (sg2Part3d hG1 hG2b hIntFDeriv hDaConv hrZ hrTheta hB_skew hBA hB_gev hFlow).1,
    (sg2Part3d hG1 hG2b hIntFDeriv hDaConv hrZ hrTheta hB_skew hBA hB_gev hFlow).2,
    sg2Part3e hF1 hG1 hG2a hG2b hIntFDeriv hS hDaConv hrZ hrTheta hB_skew hBA hB_gev hFlow hχA hχInvA hlamA hJA,
    sg2Part3f hG2b hFlow⟩

end ProjectiveTwistorEinsteinGerms.Cards
