module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_operator_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology Classical

private theorem h5PhaseToContact_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a
  fin_cases a <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h5PhaseToContact_contactToPhase (x : P9Pt) (t : ℂ) (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext a
  fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem h5PhaseToContact_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro a
  fin_cases a
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem h5PhaseOver_open {V : Set P9Pt} (hV : IsOpen V) : IsOpen (h5PhaseOver V) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hp0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous.continuousAt
  exact (hp0.eventually_ne hq.1).and
    ((h5PhaseToContact_analytic q hq.1).continuousAt.eventually (hV.mem_nhds hq.2))

private theorem h5PhaseOver_conic (V : Set P9Pt) : f1IsConic (h5PhaseOver V) := by
  intro q hq c hc
  exact ⟨mul_ne_zero hc hq.1, (h5PhaseToContact_scale q c hc).symm ▸ hq.2⟩

private theorem h5HomLift_analytic {V : Set P9Pt} {h : P9Pt → ℂ} (hh : AnalyticOnNhd ℂ h V) :
    AnalyticOnNhd ℂ (f1HomLift h) (h5PhaseOver V) := by
  intro q hq
  have hp0 : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact hp0.mul (AnalyticAt.comp (g := h) (f := f1PhaseToContact)
    (hh (f1PhaseToContact q) hq.2) (h5PhaseToContact_analytic q hq.1))

private theorem h5HomLift_homog (V : Set P9Pt) (h : P9Pt → ℂ) :
    f1IsHomog 1 (h5PhaseOver V) (f1HomLift h) := by
  intro q _ c hc
  unfold f1HomLift
  rw [h5PhaseToContact_scale q c hc]
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem h5JetCoeff_sum {ι : Type} (M : ℕ) (s : Finset ι) (f : ι → JetAlgebra M)
    (r : ℕ) : jetCoeff M (∑ a ∈ s, f a) r = ∑ a ∈ s, jetCoeff M (f a) r := by
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial M)
  exact map_sum c f s

private theorem h5JetCoeff_smul_pow (hBasic : T_5_jet_coeff_basic) (M n r : ℕ) (c : ℂ)
    (hr : r ≤ M) :
    jetCoeff M (c • parameter M ^ n) r = if r = n then c else 0 := by
  rw [(hBasic M).2.1]
  by_cases hn : n ≤ M
  · rw [(hBasic M).2.2.2.2.1 n r hn]
    split_ifs <;> simp
  · have he : M + 1 ≤ n := by omega
    have hm : (M + 1) + (n - (M + 1)) = n := by omega
    have hpow : parameter M ^ n = 0 := by
      rw [← hm, pow_add, parameter_pow_succ, zero_mul]
    rw [hpow]
    have hz := (hBasic M).2.2.2.1 0 r
    rw [map_zero] at hz
    have hrn : r ≠ n := by omega
    simp [hz, hrn]

private theorem h5JetCoeff_poly (hBasic : T_5_jet_coeff_basic) (M r : ℕ) (hr : r ≤ M)
    (c : ℕ → ℂ) :
    jetCoeff M (∑ n ∈ Finset.range (M + 1), c n • parameter M ^ n) r = c r := by
  rw [h5JetCoeff_sum, Finset.sum_eq_single r]
  · simp only [h5JetCoeff_smul_pow hBasic M r r (c r) hr, ite_true]
  · intro b _ hb
    simp [h5JetCoeff_smul_pow hBasic M b r (c b) hr, Ne.symm hb]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).elim

private theorem h5JetCoeff_ofCoeffs (hBasic : T_5_jet_coeff_basic) (M r : ℕ) (hr : r ≤ M)
    (c : ℕ → F1ZSym) : f1JetCoeff M r (f1JetOfCoeffs M c) = c r := by
  funext d y p
  exact h5JetCoeff_poly hBasic M r hr (fun n => c n d y p)

private theorem h5TrialLog_analytic (hIdeal : T_5_ideal_calculus)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p) (i j : K5Chart) :
    IsOpen ((E.trial N p).overlap j i) ∧
    ∀ r, AnalyticOnNhd ℂ ((E.trial N p).logCoeff i j r) ((E.trial N p).overlap j i) := by
  obtain ⟨_, _, _, _, _, h55, _, _, _⟩ := h
  have ho := (h55.2.1.1.2.1 j i).1
  obtain ⟨h0, hdown, _⟩ := hIdeal 5 k5NormalIdx ((E.trial N p).overlap j i) ho
  refine ⟨ho, fun r => (h0 _).mp ?_⟩
  exact hdown 0 _ (hdown 1 _ (hdown 2 _ (h55.2.2.1 i j r)))

private theorem h5SkewOfDrop_analytic {m : ℤ} {U : Set F1PhasePt} {A : F1DropSym}
    (h : f1DropIsAnalytic m U A) : f1ZIsAnalytic m U (f1OfDrop m A) := by
  have heq : f1ToDrop m (f1OfDrop m A) = A := by
    funext r y p
    unfold f1ToDrop f1OfDrop
    have hle : m - (r : ℤ) ≤ m := by omega
    have hr : (m - (m - (r : ℤ))).toNat = r := by omega
    rw [ite_eq_left hle, hr]
  refine ⟨fun d hd q _ => ?_, ?_⟩
  · simp [f1OfDrop, not_le.mpr hd]
  · rw [heq]; exact h

private theorem h5TrialSkew_valid (hBasic : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hF1 : T_f_1_local_model_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p) (i j : K5Chart) :
    let U := h5PhaseOver ((E.trial N p).overlap j i)
    (∀ r ≤ N + 1, f1ZIsAnalytic 1 U (f1JetCoeff (N + 1) r (h5TrialSkew E N p i j))) ∧
    f1JetInIdeal (N + 1) U (h5TrialSkew E N p i j) ∧
    (∀ r ≤ N + 1, ∀ q ∈ U,
      f1Principal 1 (f1JetCoeff (N + 1) r (h5TrialSkew E N p i j)) q =
        if r = 0 then 0 else q.2 0 * (E.trial N p).logCoeff i j r (f1PhaseToContact q)) := by
  let V := (E.trial N p).overlap j i
  let U := h5PhaseOver V
  let log := (E.trial N p).logCoeff i j
  obtain ⟨hV, hlog⟩ := h5TrialLog_analytic hIdeal h i j
  have hU := h5PhaseOver_open hV
  have hc := h5PhaseOver_conic V
  have hcoeff (r : ℕ) (hr : r ≤ N + 1) :
      f1JetCoeff (N + 1) r (h5TrialSkew E N p i j) =
        if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (f1HomLift (log r))) :=
    h5JetCoeff_ofCoeffs hBasic (N + 1) r hr _
  have hsk (r : ℕ) :=
    hF1.2.2.2.1 U (f1HomLift (log r)) hU hc (h5HomLift_analytic (hlog r))
      (h5HomLift_homog V (log r))
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [hcoeff r hr]
    split_ifs
    · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 U hU hc 1
    · exact h5SkewOfDrop_analytic (hsk r).1
  · intro d q _
    rw [hcoeff 0 (Nat.zero_le _)]
    rfl
  · intro r hr q hq
    rw [hcoeff r hr]
    by_cases h0 : r = 0
    · simp [h0, f1Principal, f1ZZero]
    · simp only [ite_eq_right h0, f1Principal, f1OfDrop, le_refl, ite_true, sub_self, Int.toNat_zero]
      exact (hsk r).2.1 q hq

private theorem h5TrialSkew_recoversLog (hBasic : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hF1 : T_f_1_local_model_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p) (i j : K5Chart)
    (r : ℕ) (hlo : 0 < r) (hhi : r ≤ N + 1)
    (z : P9Pt) (hz : z ∈ (E.trial N p).overlap j i) :
    f1Principal 1 (f1JetCoeff (N + 1) r (h5TrialSkew E N p i j)) (f1ContactToPhase z 1) =
      (E.trial N p).logCoeff i j r z := by
  have he := h5PhaseToContact_contactToPhase z 1 one_ne_zero
  apply ((h5TrialSkew_valid hBasic hIdeal hF1 h i j).2.2 r hhi (f1ContactToPhase z 1) ?_).trans
  · rw [ite_eq_right (Nat.ne_of_gt hlo), he]
    simp [f1ContactToPhase]
  · exact ⟨one_ne_zero, he.symm ▸ hz⟩

private theorem h5PhaseDeriv {q : F1PhasePt} (hq0 : q.2 0 ≠ 0) : ∀ (v : F1PhasePt),
    HasFDerivAt f1PhaseToContact (fderiv ℂ f1PhaseToContact q) q →
    fderiv ℂ f1PhaseToContact q v =
      ![v.1 0, v.1 1, (v.2 1 * q.2 0 - q.2 1 * v.2 0) / q.2 0 ^ 2,
        (v.2 2 * q.2 0 - q.2 2 * v.2 0) / q.2 0 ^ 2, v.1 2] := by
  intro v hφ
  have hcoord : ∀ j : Fin 5, fderiv ℂ f1PhaseToContact q v j =
      fderiv ℂ (fun z => f1PhaseToContact z j) q v := by
    intro j
    have hproj := (ContinuousLinearMap.proj (R := ℂ) j).hasFDerivAt.comp q hφ
    exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hproj.fderiv.symm
  ext j
  rw [hcoord j]
  have hy : ∀ i : Fin 3, HasFDerivAt (fun z : F1PhasePt => z.1 i)
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
    fun i => ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : F1PhasePt => z.2 i)
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
    fun i => ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
  fin_cases j
  · change fderiv ℂ (fun z : F1PhasePt => z.1 0) q v = v.1 0
    rw [(hy 0).fderiv]; rfl
  · change fderiv ℂ (fun z : F1PhasePt => z.1 1) q v = v.1 1
    rw [(hy 1).fderiv]; rfl
  · change fderiv ℂ (fun z : F1PhasePt => z.2 1 / z.2 0) q v =
        (v.2 1 * q.2 0 - q.2 1 * v.2 0) / q.2 0 ^ 2
    have hdiv : (fun z : F1PhasePt => z.2 1 / z.2 0) = fun z => z.2 1 * (z.2 0)⁻¹ :=
      funext fun z => div_eq_mul_inv _ _
    rw [hdiv]
    have hinv : HasFDerivAt (fun z : F1PhasePt => (z.2 0)⁻¹) _ q :=
      (hasDerivAt_inv hq0).hasFDerivAt.comp q (hp 0)
    have hd := (hp 1).fun_mul hinv
    rw [hd.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp; ring
  · change fderiv ℂ (fun z : F1PhasePt => z.2 2 / z.2 0) q v =
        (v.2 2 * q.2 0 - q.2 2 * v.2 0) / q.2 0 ^ 2
    have hdiv : (fun z : F1PhasePt => z.2 2 / z.2 0) = fun z => z.2 2 * (z.2 0)⁻¹ :=
      funext fun z => div_eq_mul_inv _ _
    rw [hdiv]
    have hinv : HasFDerivAt (fun z : F1PhasePt => (z.2 0)⁻¹) _ q :=
      (hasDerivAt_inv hq0).hasFDerivAt.comp q (hp 0)
    have hd := (hp 2).fun_mul hinv
    rw [hd.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp; ring
  · change fderiv ℂ (fun z : F1PhasePt => z.1 2) q v = v.1 2
    rw [(hy 2).fderiv]; rfl

private theorem h5HomDeriv {q : F1PhasePt} (hq0 : q.2 0 ≠ 0)
    {f : P9Pt → ℂ} (hf : AnalyticAt ℂ f (f1PhaseToContact q)) : ∀ v : F1PhasePt, fderiv ℂ (f1HomLift f) q v =
    v.2 0 * f (f1PhaseToContact q) +
    q.2 0 * fderiv ℂ f (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) := by
  intro v
  have hφ := (h5PhaseToContact_analytic q hq0).differentiableAt
  have hp0 : HasFDerivAt (fun z : F1PhasePt => z.2 0)
      ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
  have hfc : HasFDerivAt (fun z : F1PhasePt => f (f1PhaseToContact z))
      ((fderiv ℂ f (f1PhaseToContact q)).comp (fderiv ℂ f1PhaseToContact q)) q :=
    hf.differentiableAt.hasFDerivAt.comp q hφ.hasFDerivAt
  have hmul := hp0.fun_mul hfc
  rw [show f1HomLift f = fun z => z.2 0 * f (f1PhaseToContact z) from rfl, hmul.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private theorem h5ContactDerivEval (f : P9Pt → ℂ) (x w : P9Pt) :
    fderiv ℂ f x w =
    w 0 * p9D 0 f x + w 1 * p9D 1 f x +
    w 2 * p9D 2 f x + w 3 * p9D 3 f x +
    w 4 * p9D 4 f x := by
  have hw : w = ∑ j : Fin 5, w j • Pi.single j (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum, Fin.sum_univ_five]
  simp only [map_smul, smul_eq_mul, p9D]

private theorem h5PhaseDeriv_eval {q : F1PhasePt} (hq : q.2 0 ≠ 0)
    (h : P9Pt → ℂ) (v : F1PhasePt) :
    fderiv ℂ h (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) =
      v.1 0 * p9D 0 h (f1PhaseToContact q) + v.1 1 * p9D 1 h (f1PhaseToContact q) +
      ((v.2 1 * q.2 0 - q.2 1 * v.2 0) / q.2 0 ^ 2) * p9D 2 h (f1PhaseToContact q) +
      ((v.2 2 * q.2 0 - q.2 2 * v.2 0) / q.2 0 ^ 2) * p9D 3 h (f1PhaseToContact q) +
      v.1 2 * p9D 4 h (f1PhaseToContact q) := by
  rw [h5PhaseDeriv hq _ (h5PhaseToContact_analytic q hq).differentiableAt.hasFDerivAt,
    h5ContactDerivEval]
  rfl

/-- The Hamiltonian field of `t h` acts on degree-zero observations by the contact
vector field of `h`. In this formula `f` is a function, not a contact Hamiltonian. -/
private theorem h5Poisson_degreeZero {q : F1PhasePt} (hq : q.2 0 ≠ 0)
    {h f : P9Pt → ℂ}
    (hh : AnalyticAt ℂ h (f1PhaseToContact q)) (hf : AnalyticAt ℂ f (f1PhaseToContact q)) :
    f1Poisson (f1HomLift h) (fun w => f (f1PhaseToContact w)) q =
      p9ContactField h f (f1PhaseToContact q) := by
  have hcomp (v : F1PhasePt) : fderiv ℂ (fun w => f (f1PhaseToContact w)) q v =
      fderiv ℂ f (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) := by
    have hd := (hf.differentiableAt.hasFDerivAt.comp q
      (h5PhaseToContact_analytic q hq).differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun (A : F1PhasePt →L[ℂ] ℂ) => A v) hd
  unfold f1Poisson f1DP f1DY
  rw [Fin.sum_univ_three]
  simp only [h5HomDeriv hq hh, hcomp, h5PhaseDeriv_eval hq,
    Pi.single_eq_same,
    Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide),
    Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero, one_mul, mul_one]
  unfold p9ContactField
  simp only [f1PhaseToContact, Matrix.cons_val]
  field_simp [hq]
  ring

private theorem h5Poisson_congr {U : Set F1PhasePt} (ho : IsOpen U) {q : F1PhasePt} (hq : q ∈ U)
    {H H' f f' : F1PhasePt → ℂ} (hH : EqOn H H' U) (hf : EqOn f f' U) :
    f1Poisson H f q = f1Poisson H' f' q := by
  have hqev : ∀ᶠ x in 𝓝 q, x ∈ U := ho.mem_nhds hq
  have hhe : H =ᶠ[𝓝 q] H' := hqev.mono fun _ hw => hH hw
  have hfe : f =ᶠ[𝓝 q] f' := hqev.mono fun _ hw => hf hw
  simp only [f1Poisson, f1DY, f1DP, hhe.fderiv_eq, hfe.fderiv_eq]

private theorem h5JetPoisson_congr {U : Set F1PhasePt} (ho : IsOpen U) (M : ℕ)
    (H : F1PhasePt → JetAlgebra M) {f f' : F1PhasePt → JetAlgebra M} (hf : EqOn f f' U) :
    EqOn (f1JetPoissonStep M H f) (f1JetPoissonStep M H f') U := by
  intro q hq
  unfold f1JetPoissonStep
  refine Finset.sum_congr rfl fun r _ => congrArg (fun C : ℂ => C • parameter M ^ r) ?_
  refine Finset.sum_congr rfl fun b _ => h5Poisson_congr ho hq (fun _ _ => rfl) ?_
  exact fun x hx => congrArg (fun w => jetCoeff M w (r - b)) (hf hx)

private theorem h5JetCoeff_logAction (hB : T_5_jet_coeff_basic) (M : ℕ) (h : ℕ → P9Pt → ℂ)
    (f : P9Pt → JetAlgebra M) (z : P9Pt) (r : ℕ) (hr : r ≤ M) :
    jetCoeff M (generationLogAction M h f z) r =
      ∑ k ∈ Finset.range r,
        p9ContactField (h (k + 1)) (fun w => jetCoeff M (f w) (r - (k + 1))) z := by
  unfold generationLogAction
  rw [h5JetCoeff_sum]
  have hinner : ∀ k ∈ Finset.range M,
      jetCoeff M (∑ m ∈ Finset.range (M + 1),
        algebraMap ℂ (JetAlgebra M) (p9ContactField (h (k + 1)) (fun w => jetCoeff M (f w) m) z) *
          parameter M ^ (k + 1 + m)) r =
      if k < r then p9ContactField (h (k + 1)) (fun w => jetCoeff M (f w) (r - (k + 1))) z else 0 := by
    intro k _
    rw [h5JetCoeff_sum]
    have hterm : ∀ m ∈ Finset.range (M + 1),
        jetCoeff M (algebraMap ℂ (JetAlgebra M) (p9ContactField (h (k + 1)) (fun w => jetCoeff M (f w) m) z) *
          parameter M ^ (k + 1 + m)) r =
        if r = k + 1 + m then p9ContactField (h (k + 1)) (fun w => jetCoeff M (f w) m) z else 0 := by
      intro m _
      rw [← Algebra.smul_def, h5JetCoeff_smul_pow hB M _ r _ hr]
    rw [Finset.sum_congr rfl hterm]
    by_cases hkr : k < r
    · rw [ite_eq_left hkr, Finset.sum_eq_single (r - (k + 1))]
      · have heq : r = k + 1 + (r - (k + 1)) := by omega
        rw [ite_eq_left heq]
      · intro m _ hm
        rw [ite_eq_right (show r ≠ k + 1 + m by omega)]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hkr]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [ite_eq_right (show r ≠ k + 1 + m by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.range M).filter (fun k => k < r) = Finset.range r := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

private theorem h5ContactField_analytic (hIdeal : T_5_ideal_calculus)
    {V : Set P9Pt} (hV : IsOpen V) {h f : P9Pt → ℂ}
    (hh : AnalyticOnNhd ℂ h V) (hf : AnalyticOnNhd ℂ f V) :
    AnalyticOnNhd ℂ (p9ContactField h f) V := by
  have pd := (hIdeal 5 k5NormalIdx V hV).2.2.2.2.2.2.1
  intro z hz
  have ha (r : Fin 5) := pd h r hh z hz
  have hb (r : Fin 5) := pd f r hf z hz
  have hp (r : Fin 5) : AnalyticAt ℂ (fun w : P9Pt => w r) z :=
    (ContinuousLinearMap.proj (R := ℂ) r).analyticAt z
  exact ((((hh z hz).sub ((hp 2).mul (ha 2)) |>.sub ((hp 3).mul (ha 3))).mul (hb 0)).add
      ((ha 2).mul (hb 1))).add ((ha 3).mul (hb 4))
      |>.add ((((hp 2).mul (ha 0)).sub (ha 1)).mul (hb 2))
      |>.add ((((hp 3).mul (ha 0)).sub (ha 4)).mul (hb 3))

private theorem h5LogAction_analytic (hB : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    {V : Set P9Pt} (hV : IsOpen V) (M : ℕ) {h : ℕ → P9Pt → ℂ} {f : P9Pt → JetAlgebra M}
    (hh : ∀ r ≤ M, AnalyticOnNhd ℂ (h r) V)
    (hf : ∀ r ≤ M, AnalyticOnNhd ℂ (fun w => jetCoeff M (f w) r) V) :
    ∀ r ≤ M, AnalyticOnNhd ℂ (fun w => jetCoeff M (generationLogAction M h f w) r) V := by
  intro r hr
  have hEq := funext (fun z => h5JetCoeff_logAction hB M h f z r hr)
  rw [hEq]
  exact Finset.analyticOnNhd_fun_sum _ fun k hk =>
    h5ContactField_analytic hIdeal hV (hh (k + 1) (by have := Finset.mem_range.mp hk; omega))
      (hf (r - (k + 1)) (by omega))

/-- Exact intertwining of the amplitude-truncated Poisson and contact derivations on
degree-zero observables. All coefficient identities in the hypothesis are local to the
open cone, so first derivatives in the Poisson bracket are compared by germ equality. -/
private theorem h5JetPoisson_degreeZero (hB : T_5_jet_coeff_basic) {V : Set P9Pt} (hV : IsOpen V)
    (M : ℕ) {H : F1PhasePt → JetAlgebra M} {h : ℕ → P9Pt → ℂ} {f : P9Pt → JetAlgebra M}
    (hh : ∀ r ≤ M, AnalyticOnNhd ℂ (h r) V)
    (hf : ∀ r ≤ M, AnalyticOnNhd ℂ (fun w => jetCoeff M (f w) r) V)
    (hH : ∀ r ≤ M, ∀ q ∈ h5PhaseOver V,
      jetCoeff M (H q) r = if r = 0 then 0 else f1HomLift (h r) q) :
    EqOn (f1JetPoissonStep M H (fun q => f (f1PhaseToContact q)))
      (fun q => generationLogAction M h f (f1PhaseToContact q)) (h5PhaseOver V) := by
  intro q hq
  apply (hB M).2.2.2.2.2
  intro r hr
  change jetCoeff M (f1JetPoissonStep M H (fun q => f (f1PhaseToContact q)) q) r =
    jetCoeff M (generationLogAction M h f (f1PhaseToContact q)) r
  unfold f1JetPoissonStep
  rw [h5JetCoeff_poly hB M r hr, h5JetCoeff_logAction hB M h f _ r hr,
    Finset.sum_range_succ']
  change (∑ k ∈ Finset.range r,
      f1Poisson (fun w => jetCoeff M (H w) (k + 1))
        (fun w => jetCoeff M (f (f1PhaseToContact w)) (r - (k + 1))) q) +
    f1Poisson (fun w => jetCoeff M (H w) 0)
      (fun w => jetCoeff M (f (f1PhaseToContact w)) (r - 0)) q = _
  have hz : f1Poisson (fun w => jetCoeff M (H w) 0)
      (fun w => jetCoeff M (f (f1PhaseToContact w)) (r - 0)) q = 0 := by
    have he := h5Poisson_congr (h5PhaseOver_open hV) hq
      (H := fun w => jetCoeff M (H w) 0) (H' := fun _ => 0)
      (f := fun w => jetCoeff M (f (f1PhaseToContact w)) (r - 0))
      (f' := fun w => jetCoeff M (f (f1PhaseToContact w)) (r - 0))
      (fun w hw => by simpa using hH 0 (Nat.zero_le M) w hw) (fun _ _ => rfl)
    rw [he]
    simp [f1Poisson, f1DP, f1DY]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k + 1 ≤ M := by have := Finset.mem_range.mp hk; omega
  have he := h5Poisson_congr (h5PhaseOver_open hV) hq
    (H := fun w => jetCoeff M (H w) (k + 1)) (H' := f1HomLift (h (k + 1)))
    (f := fun w => jetCoeff M (f (f1PhaseToContact w)) (r - (k + 1)))
    (f' := fun w => jetCoeff M (f (f1PhaseToContact w)) (r - (k + 1)))
    (fun w hw => by simpa using hH (k + 1) hkM w hw) (fun _ _ => rfl)
  rw [he]
  exact h5Poisson_degreeZero hq.1 (hh _ hkM _ hq.2) (hf _ (by omega) _ hq.2)

/-- The coefficient comparison persists through the full truncated exponential. -/
private theorem h5JetPoisson_iterate (hB : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    {V : Set P9Pt} (hV : IsOpen V)
    (M : ℕ) {H : F1PhasePt → JetAlgebra M} {h : ℕ → P9Pt → ℂ} {f : P9Pt → JetAlgebra M}
    (hh : ∀ r ≤ M, AnalyticOnNhd ℂ (h r) V)
    (hf : ∀ r ≤ M, AnalyticOnNhd ℂ (fun w => jetCoeff M (f w) r) V)
    (hH : ∀ r ≤ M, ∀ q ∈ h5PhaseOver V,
      jetCoeff M (H q) r = if r = 0 then 0 else f1HomLift (h r) q) :
    ∀ n,
      EqOn ((f1JetPoissonStep M H)^[n] (fun q => f (f1PhaseToContact q)))
        (fun q => ((generationLogAction M h)^[n] f) (f1PhaseToContact q)) (h5PhaseOver V) := by
  have han : ∀ n r, r ≤ M →
      AnalyticOnNhd ℂ (fun w => jetCoeff M (((generationLogAction M h)^[n] f) w) r) V := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h5LogAction_analytic hB hIdeal hV M hh ih
  intro n
  induction n with
  | zero => intros q _; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h5JetPoisson_congr (h5PhaseOver_open hV) M H ih).trans
      (h5JetPoisson_degreeZero hB hV M hh (han n) hH)

private theorem h5ContactField_smul_right (c : ℂ) (h f : P9Pt → ℂ) :
    p9ContactField h (c • f) = c • p9ContactField h f := by
  funext x
  simp only [p9ContactField, p9D, fderiv_const_smul_field, _root_.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem h5ContactField_smul_left (c : ℂ) (h f : P9Pt → ℂ) :
    p9ContactField (c • h) f = c • p9ContactField h f := by
  funext x
  simp only [p9ContactField, p9D, fderiv_const_smul_field, _root_.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem h5LogAction_smul_right (hB : T_5_jet_coeff_basic)
    (M : ℕ) (h : ℕ → P9Pt → ℂ) (c : ℂ) (f : P9Pt → JetAlgebra M) :
    generationLogAction M h (c • f) = c • generationLogAction M h f := by
  have hc (r : ℕ) :
      (fun w => jetCoeff M ((c • f) w) r) = c • (fun w => jetCoeff M (f w) r) := by
    funext w
    exact (hB M).2.1 _ _ _
  funext x
  rw [Pi.smul_apply]
  unfold generationLogAction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hc r, h5ContactField_smul_right]
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc]

private theorem h5LogAction_smul_left (M : ℕ) (h : ℕ → P9Pt → ℂ) (c : ℂ)
    (f : P9Pt → JetAlgebra M) :
    generationLogAction M (fun r => c • h r) f = c • generationLogAction M h f := by
  funext x
  rw [Pi.smul_apply]
  unfold generationLogAction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h5ContactField_smul_left]
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc]

private theorem h5LogAction_neg_iterate (hB : T_5_jet_coeff_basic)
    (M : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra M) :
    ∀ n, (generationLogAction M (fun r => (-1 : ℂ) • h r))^[n] f =
      ((-1 : ℂ) ^ n) • (generationLogAction M h)^[n] f := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h5LogAction_smul_left, h5LogAction_smul_right hB,
      ← mul_smul, Function.iterate_succ_apply', pow_succ, mul_comm (-1 : ℂ)]

private theorem h5CoordinateObservable_principal (M : ℕ) (d : Fin 5) :
    f1JetPrincipal M 0 (h5CoordinateObservable M d) =
      fun q => algebraMap ℂ (JetAlgebra M) (f1PhaseToContact q d) := by
  funext q
  unfold f1JetPrincipal h5CoordinateObservable f1JetOfCoeffs
  rw [Finset.sum_eq_single 0]
  · simp [f1OfDrop, f1DropQ0, Algebra.smul_def]
  · intro r _ hne
    simp [hne, f1ZZero]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ M))).elim

private theorem h5CoordinateObservable_analytic (hB : T_5_jet_coeff_basic)
    (hF1 : T_f_1_local_model_v1) {V : Set P9Pt} (hV : IsOpen V)
    (M : ℕ) (d : Fin 5) :
    ∀ r ≤ M, f1ZIsAnalytic 0 (h5PhaseOver V)
      (f1JetCoeff M r (h5CoordinateObservable M d)) := by
  let U := h5PhaseOver V
  let F : F1PhasePt → ℂ := fun q => f1PhaseToContact q d
  have hU := h5PhaseOver_open hV
  have hc := h5PhaseOver_conic V
  have hF : AnalyticOnNhd ℂ F U := fun q hq =>
    analyticAt_pi_iff.mp (h5PhaseToContact_analytic q hq.1) d
  have hFh : f1IsHomog 0 U F := by
    intro q _ c hcn
    simp [F, h5PhaseToContact_scale q c hcn]
  have hQ : f1DropIsAnalytic 0 U (f1DropQ0 F) := by
    refine ⟨hU, hc, fun r => ?_, fun K hK hKU => ?_⟩
    · cases r with
      | zero => simpa [f1Piece, f1DropQ0] using ⟨hF, hFh⟩
      | succ r =>
        refine ⟨analyticOnNhd_const, fun q _ c _ => ?_⟩
        simp [f1Piece, f1DropQ0]
    · have hcont : ContinuousOn (fun z => ‖F z‖) K :=
        (hF.continuousOn.mono hKU).norm
      by_cases hn : K.Nonempty
      · obtain ⟨q₀, _, hmax⟩ := hK.exists_isMaxOn hn hcont
        refine ⟨‖F q₀‖, 1, norm_nonneg _, one_pos, fun r q hq => ?_⟩
        cases r with
        | zero => simpa [f1DropQ0] using hmax hq
        | succ r => simp only [f1DropQ0, Nat.succ_ne_zero, ite_false, norm_zero]; positivity
      · rw [Set.not_nonempty_iff_eq_empty] at hn
        exact ⟨0, 1, le_refl _, one_pos, fun r q hq => by simp [hn] at hq⟩
  intro r hr
  rw [h5CoordinateObservable, h5JetCoeff_ofCoeffs hB M r hr]
  split_ifs
  · exact h5SkewOfDrop_analytic hQ
  · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 U hU hc 0

private theorem h5JetCoeff_neg (M r : ℕ) (B : F1JetSym M) :
    f1JetCoeff M r (f1JetNeg M B) = f1ZSmul (-1) (f1JetCoeff M r B) := by
  funext d y p
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial M)
  change c (-(B d y p)) = (-1 : ℂ) * c (B d y p)
  simp

/-- The two exponentials used below are inverse elements on the actual target cone. -/
private theorem h5TrialExponentials_inverse (hB : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p) (i j : K5Chart) :
    let M := N + 1
    let U := h5PhaseOver ((E.trial N p).overlap j i)
    let B := h5TrialSkew E N p i j
    let Uplus := f1JetExp M B
    let Uminus := f1JetExp M (f1JetNeg M B)
    f1JetEqOn M U (f1JetProd M M M Uplus Uminus) (f1JetOne M) ∧
    f1JetEqOn M U (f1JetProd M M M Uminus Uplus) (f1JetOne M) := by
  let M := N + 1
  let V := (E.trial N p).overlap j i
  let U := h5PhaseOver V
  let B := h5TrialSkew E N p i j
  have hV := (h5TrialLog_analytic hIdeal h i j).1
  have ho := h5PhaseOver_open hV
  have hc := h5PhaseOver_conic V
  obtain ⟨hba, hb0, _⟩ := h5TrialSkew_valid hB hIdeal hF1 h i j
  exact ⟨hBCH.2.1.2.2.2.1 M U ho hc B hba hb0,
    hBCH.2.1.2.2.2.2.1 M U ho hc B hba hb0⟩

private theorem h5TrialOperatorPoint_eq_log (hB : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p) (i j : K5Chart)
    (z : P9Pt) (hz : k5Transition i j z ∈ (E.trial N p).overlap j i) (d : Fin 5) :
    h5TrialOperatorPoint E N p i j z d =
      generationPointFromLog (N + 1) ((E.trial N p).logCoeff i j) i j z d := by
  let M := N + 1
  let V := (E.trial N p).overlap j i
  let U := h5PhaseOver V
  let log := (E.trial N p).logCoeff i j
  let B := h5TrialSkew E N p i j
  let Bminus := f1JetNeg M B
  let O := h5CoordinateObservable M d
  let q := f1ContactToPhase (k5Transition i j z) 1
  let f : P9Pt → JetAlgebra M := fun w => algebraMap ℂ _ (w d)
  have hproj : f1PhaseToContact q = k5Transition i j z :=
    h5PhaseToContact_contactToPhase _ _ one_ne_zero
  have hq : q ∈ U := ⟨one_ne_zero, hproj.symm ▸ hz⟩
  obtain ⟨hV, hlog⟩ := h5TrialLog_analytic hIdeal h i j
  have hU := h5PhaseOver_open hV
  have hc := h5PhaseOver_conic V
  obtain ⟨hba, hb0, hbcoef⟩ := h5TrialSkew_valid hB hIdeal hF1 h i j
  have hma (r : ℕ) (hr : r ≤ M) : f1ZIsAnalytic 1 U (f1JetCoeff M r Bminus) := by
    rw [show Bminus = f1JetNeg M B from rfl, h5JetCoeff_neg]
    exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 U 1 (-1) _ (hba r hr)
  have hm0 : f1JetInIdeal M U Bminus := by
    intro s u hu
    rw [show Bminus = f1JetNeg M B from rfl, h5JetCoeff_neg]
    change (-1 : ℂ) * f1JetCoeff M 0 B s u.1 u.2 = 0
    rw [show f1JetCoeff M 0 B s u.1 u.2 = 0 from hb0 s u hu, mul_zero]
  have hNa (r : ℕ) (_hr : r ≤ M) : AnalyticOnNhd ℂ ((-1 : ℂ) • log r) V :=
    analyticOnNhd_const.mul (hlog r)
  have hf (r : ℕ) (_hr : r ≤ M) : AnalyticOnNhd ℂ (fun w => jetCoeff M (f w) r) V := by
    have heq : (fun w => jetCoeff M (f w) r) = fun w => if r = 0 then w d else 0 :=
      funext fun w => (hB M).2.2.2.1 _ r
    rw [heq]
    split_ifs
    · exact fun w _ => (ContinuousLinearMap.proj (R := ℂ) d).analyticAt w
    · exact analyticOnNhd_const
  have hH (r : ℕ) (hr : r ≤ M) (u : F1PhasePt) (hu : u ∈ U) :
      jetCoeff M (f1JetPrincipal M 1 Bminus u) r =
        if r = 0 then 0 else f1HomLift ((-1 : ℂ) • log r) u := by
    change f1Principal 1 (f1JetCoeff M r Bminus) u = _
    rw [show Bminus = f1JetNeg M B from rfl, h5JetCoeff_neg]
    change (-1 : ℂ) * f1Principal 1 (f1JetCoeff M r B) u = _
    rw [hbcoef r hr u hu]
    by_cases hzero : r = 0
    · simp [hzero]
    · rw [ite_eq_right hzero, ite_eq_right hzero]
      change (-1 : ℂ) * (u.2 0 * log r (f1PhaseToContact u)) =
        u.2 0 * ((-1 : ℂ) * log r (f1PhaseToContact u))
      ring
  have hiter := h5JetPoisson_iterate hB hIdeal hV M hNa hf hH
  have hAct := hBCH.2.2.1.1 M 0 U hU hc Bminus O hma hm0
    (h5CoordinateObservable_analytic hB hF1 hV M d)
  have hnegneg : f1JetNeg M Bminus = B := by
    funext s y v
    exact neg_neg _
  change f1JetPrincipal M 0 (f1JetAd M M 0 (f1JetExp M Bminus) (f1JetExp M B) O) q = _
  have hInv := congrArg (f1JetExp M) hnegneg.symm
  rw [hInv]
  conv_lhs => rw [show f1JetPrincipal M 0
      (f1JetAd M M 0 (f1JetExp M Bminus) (f1JetExp M (f1JetNeg M Bminus)) O) q =
      ∑ n ∈ Finset.range (M + 1),
        ((n.factorial : ℂ))⁻¹ •
          f1JetPrincipal M 0
            ((fun X => f1JetSub M (f1JetProd M 1 0 Bminus X) (f1JetProd M 0 1 X Bminus))^[n] O) q
        from hAct.2 0 q hq]
  unfold generationPointFromLog
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(hAct.1 n).2.2 q hq, h5CoordinateObservable_principal, hiter n hq,
    h5LogAction_neg_iterate hB]
  change ((n.factorial : ℂ))⁻¹ • (((-1 : ℂ) ^ n) •
    ((generationLogAction M log)^[n] f) (f1PhaseToContact q)) =
    algebraMap ℂ (JetAlgebra M) (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
      ((generationLogAction M log)^[n] f) (k5Transition i j z)
  rw [hproj, ← mul_smul, Algebra.smul_def, div_eq_mul_inv, mul_comm (((n.factorial : ℂ))⁻¹)]

/-- The point globally defined by the local operator formula agrees with the stored
finite point on every retained independent overlap. -/
private theorem h5TrialOperatorPoint_eq (hB : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hJC : T_5_ft14_step_jet_calculus_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p) (i j : K5Chart)
    (hij : P.independent i j) (z : P9Pt) (hz : z ∈ (E.trial N p).overlap i j) :
    h5TrialOperatorPoint E N p i j z = (E.trial N p).point i j z := by
  have htrial := h
  obtain ⟨_, _, _, _, _, h55, _, _, _⟩ := htrial
  let T := E.trial N p
  have hh := h55.2.1
  have hflat := (hJC.2.2.2.1 T h55.1 hh.1 hh.2.1 hh.2.2.2.1 hh.2.2.2.2.2.1).2 i j z hz
  have hcoeff : (fun u => residue (N + 1) (T.point i j z u)) = k5Transition i j z := by
    rw [← hflat]
    funext u
    exact (hJC.1.1 (N + 1) _).symm
  have ht : k5Transition i j z ∈ T.overlap j i := by
    rw [← hcoeff]
    exact (hh.1.2.2.2.2.2.1 i j z hz).1
  funext d
  exact (h5TrialOperatorPoint_eq_log hB hIdeal hF1 hBCH h i j z ht d).trans
    (hh.2.1 i j hij z hz d).symm

private theorem h5TrialOperatorTransition_eq (hB : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hJC : T_5_ft14_step_jet_calculus_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p) (ε : ℂ) (i j : K5Chart)
    (hij : P.independent i j) :
    EqOn (h5TrialOperatorTransition E N p ε i j)
      (ft4PolyTransition (E.trial N p).point ε i j) ((E.trial N p).overlap i j) := by
  intro z hz
  funext d
  change jetLift (N + 1) (h5TrialOperatorPoint E N p i j z d) ε = _
  rw [h5TrialOperatorPoint_eq hB hIdeal hF1 hBCH hJC h i j hij z hz]
  rfl

private theorem h5TrialOperatorMultiplier_eq (hB : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hJC : T_5_ft14_step_jet_calculus_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p) (ε : ℂ) (i j : K5Chart)
    (hij : P.independent i j) :
    EqOn (h5TrialOperatorMultiplier E N p ε i j)
      (strictContactMultiplier (E.trial N p) ε i j) ((E.trial N p).overlap i j) := by
  intro z hz
  have htrial := h
  obtain ⟨_, _, _, _, _, happ, _, _, _⟩ := htrial
  have ho := (happ.2.1.1.2.1 i j).1
  have hφ := h5TrialOperatorTransition_eq hB hIdeal hF1 hBCH hJC h ε i j hij
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ (E.trial N p).overlap i j := ho.mem_nhds hz
  have hev : h5TrialOperatorTransition E N p ε i j =ᶠ[𝓝 z]
      ft4PolyTransition (E.trial N p).point ε i j :=
    hnear.mono fun _ hw => hφ hw
  unfold h5TrialOperatorMultiplier strictContactMultiplier
  dsimp only
  rw [hφ hz, hev.fderiv_eq]

/-- Recover the contact transition of the actual trial from the local skew-lift action. -/
theorem S_h_5_trial_operator_contact_v1_v1 (hF1 : T_f_1_local_model_v1)
    (hBCH : T_f_1_jet_bch_v1) (hB : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hJC : T_5_ft14_step_jet_calculus_v1) : T_h_5_trial_operator_contact_v1 := by
  intro k P a E N p h
  refine ⟨?_, ?_⟩
  · intro i j
    refine ⟨h5TrialSkew_valid hB hIdeal hF1 h i j, ?_,
      h5TrialExponentials_inverse hB hIdeal hF1 hBCH h i j⟩
    intro r hlo hhi z hz
    exact h5TrialSkew_recoversLog hB hIdeal hF1 h i j r hlo hhi z hz
  · intro i j hij
    refine ⟨h5TrialOperatorPoint_eq hB hIdeal hF1 hBCH hJC h i j hij, ?_⟩
    intro ε
    exact ⟨h5TrialOperatorTransition_eq hB hIdeal hF1 hBCH hJC h ε i j hij,
      h5TrialOperatorMultiplier_eq hB hIdeal hF1 hBCH hJC h ε i j hij⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
