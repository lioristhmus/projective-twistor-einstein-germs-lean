module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_source_moving_observation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_source_log_phase_tests_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_directional_germ_substitution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_directional_exp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_lift_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_contact_log_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology Classical BigOperators

private theorem h5PhaseToContact_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a
  fin_cases a <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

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

private theorem h5JetCoeff_neg (M r : ℕ) (B : F1JetSym M) :
    f1JetCoeff M r (f1JetNeg M B) = f1ZSmul (-1) (f1JetCoeff M r B) := by
  funext d y p
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial M)
  change c (-(B d y p)) = (-1 : ℂ) * c (B d y p)
  simp

private theorem h5ScalarAd_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem correctedContactVector_analytic {h : P9Pt → ℂ} {y : P9Pt}
    (hh : AnalyticAt ℂ h y) : AnalyticAt ℂ (p81ContactVector h) y := by
  have hc (m : Fin 5) : AnalyticAt ℂ (fun w : P9Pt => w m) y :=
    (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt y
  have hd (m : Fin 5) : AnalyticAt ℂ (p9D m h) y :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ) : P9Pt)).analyticAt
      (fderiv ℂ h y)).comp (f := fderiv ℂ h) hh.fderiv
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact (hh.sub ((hc 2).mul (hd 2))).sub ((hc 3).mul (hd 3))
  · exact hd 2
  · exact ((hc 2).mul (hd 0)).sub (hd 1)
  · exact ((hc 3).mul (hd 0)).sub (hd 4)
  · exact hd 3

private theorem correctedLog_directional (dir : T_5_moser_directional_exp_v1) (M : ℕ)
    (h : ℕ → P9Pt → ℂ) :
    finiteDirectionalLog M (fun r => p81ContactVector (h (r + 1))) = generationLogAction M h := by
  funext f x
  rw [dir.2.2.2.1, generationLogAction]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  apply congrArg (fun c : ℂ => algebraMap ℂ (JetAlgebra M) c * parameter M ^ (j + 1 + l))
  rw [h5ContactDerivEval]
  simp only [p81ContactVector, p9ContactField, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private def correctedSection (z : P9Pt) : F1PhasePt := f1ContactToPhase z 1

private def correctedScale (b : ℂ) (q : F1PhasePt) : F1PhasePt := (q.1,b • q.2)

private theorem correctedSectionProjected (z : P9Pt) : f1PhaseToContact (correctedSection z) = z := by
  funext i
  fin_cases i <;> simp [correctedSection, f1PhaseToContact, f1ContactToPhase]

private theorem correctedSectionAnalytic (z : P9Pt) : AnalyticAt ℂ correctedSection z := by
  let pr (j : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj j
  change AnalyticAt ℂ (fun w : P9Pt =>
    ((![w 0, w 1, w 4] : F1Coord), (![1, 1 * w 2, 1 * w 3] : F1Coord))) z
  refine AnalyticAt.prod ?_ ?_
  · refine AnalyticAt.pi (f := fun j (w : P9Pt) => (![w 0, w 1, w 4] : F1Coord) j) fun j => ?_
    fin_cases j
    · exact (pr 0).analyticAt z
    · exact (pr 1).analyticAt z
    · exact (pr 4).analyticAt z
  · refine AnalyticAt.pi (f := fun j (w : P9Pt) => (![1, 1 * w 2, 1 * w 3] : F1Coord) j) fun j => ?_
    fin_cases j
    · exact analyticAt_const
    · exact analyticAt_const.fun_mul ((pr 2).analyticAt z)
    · exact analyticAt_const.fun_mul ((pr 3).analyticAt z)

private theorem correctedScaleFromSection (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    correctedScale (q.2 0) (correctedSection (f1PhaseToContact q)) = q := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [correctedScale, correctedSection, f1ContactToPhase, f1PhaseToContact]
  · funext i
    fin_cases i <;> simp [correctedScale, correctedSection, f1ContactToPhase, f1PhaseToContact,
      smul_eq_mul, mul_div_cancel₀ _ hq]

private theorem correctedSectionGood (z : P9Pt) : correctedSection z ∈ f1ConicSector := by
  change (1 : ℂ) ≠ 0
  exact one_ne_zero

private theorem correctedScaleSectionChart {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    correctedScale (q.2 0)⁻¹ q = correctedSection (f1PhaseToContact q) := by
  have he := congrArg (correctedScale (q.2 0)⁻¹) (correctedScaleFromSection q hq)
  simpa [correctedScale, smul_smul, inv_mul_cancel₀ hq] using he.symm

private theorem correctedOfCoeffs (N : ℕ) (P : F1JetSym N) :
    f1JetOfCoeffs N (fun k => f1JetCoeff N k P) = P := by
  ext d y p
  unfold f1JetOfCoeffs f1JetCoeff
  have hdeg : (coefficientPolynomial N (P d y p)).natDegree < N + 1 := by
    by_cases hz : coefficientPolynomial N (P d y p) = 0
    · simp [hz]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (coefficientPolynomial_degree_lt N _)
  have hsum : coefficientPolynomial N (P d y p) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((coefficientPolynomial N (P d y p)).coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' (coefficientPolynomial N (P d y p)) (N + 1) hdeg]
    refine Finset.sum_congr rfl fun k _ => by rw [← Polynomial.C_mul_X_pow_eq_monomial]
  conv_rhs => rw [← coefficientPolynomial_represents N (P d y p), hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Algebra.smul_def]
  rfl

private theorem correctedAdReadsScalar
    (hBasic : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus) (hF1 : T_f_1_local_model_v1)
    (hBCH : T_f_1_jet_bch_v1) (M : ℕ) {V U₀ : Set P9Pt} (hV : IsOpen V)
    (hsub : V ⊆ U₀) (log : ℕ → P9Pt → ℂ) (B : F1JetSym M)
    (hlog : ∀ r, AnalyticOnNhd ℂ (log r) V)
    (hba : ∀ r ≤ M, f1ZIsAnalytic 1 (h5PhaseOver U₀) (f1JetCoeff M r B))
    (hb0 : f1JetInIdeal M (h5PhaseOver U₀) B)
    (hbcoef : ∀ r ≤ M, ∀ q ∈ h5PhaseOver U₀,
      f1Principal 1 (f1JetCoeff M r B) q = if r = 0 then 0 else f1HomLift (log r) q)
    (f : P9Pt → JetAlgebra M) (hf : ∀ r ≤ M, AnalyticOnNhd ℂ (fun w => jetCoeff M (f w) r) V)
    (Q : F1JetSym M) (hObs : ∀ r ≤ M, f1ZIsAnalytic 0 (h5PhaseOver V) (f1JetCoeff M r Q))
    (hQ : EqOn (f1JetPrincipal M 0 Q) (fun u => f (f1PhaseToContact u)) (h5PhaseOver V))
    (q : F1PhasePt) (hq : q ∈ h5PhaseOver V) :
    f1JetPrincipal M 0 (f1JetAd M M 0 (f1JetExp M (f1JetNeg M B)) (f1JetExp M B)
      Q) q = h5ScalarLogExp M log f (f1PhaseToContact q) := by
  let U := h5PhaseOver V
  let Bminus := f1JetNeg M B
  let hB := hBasic
  have hphaseSub : U ⊆ h5PhaseOver U₀ := fun _ h => ⟨h.1,hsub h.2⟩
  have hU := h5PhaseOver_open hV
  have hc := h5PhaseOver_conic V
  have hma (r : ℕ) (hr : r ≤ M) : f1ZIsAnalytic 1 U (f1JetCoeff M r Bminus) := by
    rw [show Bminus = f1JetNeg M B from rfl, h5JetCoeff_neg]
    exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 U 1 (-1) _ (h5ScalarAd_analytic_mono hU hc hphaseSub (hba r hr))
  have hm0 : f1JetInIdeal M U Bminus := by
    intro s u hu
    rw [show Bminus = f1JetNeg M B from rfl, h5JetCoeff_neg]
    change (-1 : ℂ) * f1JetCoeff M 0 B s u.1 u.2 = 0
    rw [show f1JetCoeff M 0 B s u.1 u.2 = 0 from hb0 s u (hphaseSub hu), mul_zero]
  have hNa (r : ℕ) (_hr : r ≤ M) : AnalyticOnNhd ℂ ((-1 : ℂ) • log r) V :=
    analyticOnNhd_const.mul (hlog r)
  have hH (r : ℕ) (hr : r ≤ M) (u : F1PhasePt) (hu : u ∈ U) :
      jetCoeff M (f1JetPrincipal M 1 Bminus u) r =
        if r = 0 then 0 else f1HomLift ((-1 : ℂ) • log r) u := by
    change f1Principal 1 (f1JetCoeff M r Bminus) u = _
    rw [show Bminus = f1JetNeg M B from rfl, h5JetCoeff_neg]
    change (-1 : ℂ) * f1Principal 1 (f1JetCoeff M r B) u = _
    rw [hbcoef r hr u (hphaseSub hu)]
    by_cases hzero : r = 0
    · simp [hzero]
    · rw [ite_eq_right hzero, ite_eq_right hzero]
      change (-1 : ℂ) * (u.2 0 * log r (f1PhaseToContact u)) =
        u.2 0 * ((-1 : ℂ) * log r (f1PhaseToContact u))
      ring
  have hiter := h5JetPoisson_iterate hB hIdeal hV M hNa hf hH
  have hAct := hBCH.2.2.1.1 M 0 U hU hc Bminus Q hma hm0 hObs
  have hNegNeg : f1JetNeg M Bminus = B := by
    funext s y v
    exact neg_neg _
  have hRead := hAct.2 0 q hq
  rw [hNegNeg] at hRead
  refine hRead.trans ?_
  unfold h5ScalarLogExp
  have hPrincipalIter (n : ℕ) :
      EqOn ((f1JetPoissonStep M (f1JetPrincipal M 1 Bminus))^[n] (f1JetPrincipal M 0 Q))
        ((f1JetPoissonStep M (f1JetPrincipal M 1 Bminus))^[n] (fun u => f (f1PhaseToContact u))) U := by
    induction n with
    | zero => exact hQ
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact h5JetPoisson_congr hU M _ ih
  refine Finset.sum_congr rfl fun n _ => ?_
  change ((n.factorial : ℂ))⁻¹ •
    f1JetPrincipal M 0 ((fun X => f1JetSub M (f1JetProd M 1 0 Bminus X)
      (f1JetProd M 0 1 X Bminus))^[n] Q) q = _
  rw [(hAct.1 n).2.2 q hq, hPrincipalIter n hq, hiter n hq, h5LogAction_neg_iterate hB]
  change ((n.factorial : ℂ))⁻¹ • (((-1 : ℂ) ^ n) •
    ((generationLogAction M log)^[n] f) (f1PhaseToContact q)) =
      (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) •
        ((generationLogAction M log)^[n] f) (f1PhaseToContact q)
  rw [← mul_smul, div_eq_mul_inv, mul_comm (((n.factorial : ℂ))⁻¹)]

private theorem correctedExp_const (hDir : T_5_moser_directional_exp_v1) (N : ℕ)
    (X : ℕ → P9Pt → P9Pt) (c : JetAlgebra N) (y : P9Pt) :
    finiteDirectionalExp N X (fun _ => c) y = c := by
  have hD (u : JetAlgebra N) : finiteDirectionalLog N X (fun _ => u) = 0 := by
    funext x
    rw [hDir.2.2.2.1]
    simp
  have hIter (k : ℕ) : ((finiteDirectionalLog N X)^[k+1]) (fun _ => c) = 0 := by
    induction k with
    | zero => simpa using hD c
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact hD 0
  unfold finiteDirectionalExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hIter]
    simp
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim

set_option maxHeartbeats 1200000 in
theorem S_9_7_corrected_source_moving_observation_v1_v1
    (hTests : T_9_7_corrected_source_log_phase_tests_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) (hIdeal : T_5_ideal_calculus)
    (hResidue : T_5_moser_adjacent_point_restriction_v1)
    (hDir : T_5_moser_directional_exp_v1) (hSub : T_h_5_directional_germ_substitution_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hPow : T_5_ft13_defect_and_constant_v1)
    (hLift : T_6_jet_lift_analytic) : T_9_7_corrected_source_moving_observation_v1 := by
  intro k P a E N p i j z q C B y pw hFR hp hij hz hq hqz V hV hVU hy Q hQ f
  let log := C.logCoeff i j
  let X := fun r => p81ContactVector (log (r+1))
  let U := C.overlap j i
  have hExec := hFR.1.1.1.2.2.2 p hp
  have hU : IsOpen U := ((hExec.1 N).2.1 j i).1
  have hPoint := hExec.2.2.2.2.2.1 N i j hij z hz
  have hLog (r : ℕ) : AnalyticOnNhd ℂ (log r) V := by
    obtain ⟨hHol,hDown,_⟩ := hIdeal 5 k5NormalIdx U hU
    have h3 : log r ∈ k5LocIdeal k5NormalIdx U 3 := hExec.2.2.2.2.2.2.1 N i j r
    exact ((hHol _).mp (hDown 0 _ (hDown 1 _ (hDown 2 _ h3)))).mono hVU
  have hBody (d : Fin 5) : residue N (C.point i j z d) = y d := by
    rw [hPoint]
    exact hResidue.2.2.1 N log i j z d
  have hVfield (r : ℕ) (_ : r < N) : AnalyticAt ℂ (X r) y :=
    correctedContactVector_analytic (hLog (r+1) y hy)
  have hCoords (d : Fin 5) :
      finiteDirectionalExp N X (fun w => algebraMap ℂ (JetAlgebra N) (w d)) y =
        C.point i j z d := by
    rw [hPoint d]
    unfold finiteDirectionalExp generationPointFromLog X
    rw [correctedLog_directional hDir N log]
    exact Finset.sum_congr rfl fun n _ => Algebra.smul_def _ _
  have hPrincipal (r : ℕ) :
      f1Piece (f1ToDrop 0 (f1JetCoeff N r Q)) 0 = f1Principal 0 (f1JetCoeff N r Q) := by
    funext u
    change f1JetCoeff N r Q (0 - ((0 : ℕ) : ℤ)) u.1 u.2 = f1JetCoeff N r Q 0 u.1 u.2
    rw [Nat.cast_zero,sub_zero]
  have hSectionV (w : P9Pt) (hw : w ∈ V) : correctedSection w ∈ h5PhaseOver V := by
    exact ⟨correctedSectionGood w, (correctedSectionProjected w).symm ▸ hw⟩
  have hf (r : ℕ) (hr : r ≤ N) : AnalyticOnNhd ℂ (f r) V := by
    intro w hw
    have h := (hQ r hr).2.2.2.1 0
    have han : AnalyticAt ℂ (f1Principal 0 (f1JetCoeff N r Q)) (correctedSection w) :=
      (hPrincipal r) ▸ (h.1 _ (hSectionV w hw))
    exact han.comp (correctedSectionAnalytic w)
  let F := fun w : P9Pt => ∑ r ∈ Finset.range (N+1),
    algebraMap ℂ (JetAlgebra N) (f r w) * parameter N ^ r
  let term := fun (r : ℕ) (w : P9Pt) => algebraMap ℂ (JetAlgebra N) (f r w) * parameter N ^ r
  have hTermCoeff (r n : ℕ) (hn : n ≤ N) :
      (fun w => jetCoeff N (term r w) n) = fun w => if n = r then f r w else 0 := by
    funext w
    simpa only [term,Algebra.smul_def] using h5JetCoeff_smul_pow hBasic N r n (f r w) hn
  have hTermAna (r n : ℕ) (hr : r ≤ N) (hn : n ≤ N) :
      AnalyticOnNhd ℂ (fun w => jetCoeff N (term r w) n) V := by
    rw [hTermCoeff r n hn]
    split_ifs
    · exact hf r hr
    · exact analyticOnNhd_const
  have hPart (s : Finset ℕ) (hs : s ⊆ Finset.range (N+1)) (n : ℕ) (hn : n ≤ N) :
      AnalyticOnNhd ℂ (fun w => jetCoeff N (∑ r ∈ s, term r w) n) V := by
    simp only [h5JetCoeff_sum]
    exact Finset.analyticOnNhd_fun_sum s fun r hr => hTermAna r n (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs hr))) hn
  have hFa (n : ℕ) (hn : n ≤ N) : AnalyticOnNhd ℂ (fun w => jetCoeff N (F w) n) V :=
    hPart (Finset.range (N+1)) Subset.rfl n hn
  have hQLift : EqOn (f1JetPrincipal N 0 Q) (fun u => F (f1PhaseToContact u)) (h5PhaseOver V) := by
    intro u hu
    unfold f1JetPrincipal
    rw [← correctedOfCoeffs N Q]
    unfold f1JetOfCoeffs F
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hh := (hQ r hrN).2.2.2.1 0
    have hinv : (u.2 0)⁻¹ ≠ 0 := inv_ne_zero hu.1
    have hHom := hh.2 u hu _ hinv
    change f1Piece (f1ToDrop 0 (f1JetCoeff N r Q)) 0 (u.1, (u.2 0)⁻¹ • u.2) =
      (u.2 0)⁻¹ ^ ((0 : ℤ) - ((0 : ℕ) : ℤ)) *
        f1Piece (f1ToDrop 0 (f1JetCoeff N r Q)) 0 u at hHom
    rw [hPrincipal r,Nat.cast_zero,sub_zero,zpow_zero,one_mul] at hHom
    change f1Principal 0 (f1JetCoeff N r Q) u • parameter N ^ r = _
    rw [← hHom,show (u.1, (u.2 0)⁻¹ • u.2) = correctedSection (f1PhaseToContact u) from
      correctedScaleSectionChart hu.1]
    exact Algebra.smul_def _ _
  have hAd := hTests P a E N p i j z q hFR hp hij hz hq hqz
  have hRead := correctedAdReadsScalar hBasic hIdeal hF1 hBCH N hV hVU log B hLog
    hAd.1 hAd.2.1 hAd.2.2.1 F hFa Q hQ hQLift q ⟨hq,hqz.symm ▸ hy⟩
  rw [hRead,hqz]
  have hAsDir : h5ScalarLogExp N log F y = finiteDirectionalExp N X F y := by
    unfold h5ScalarLogExp finiteDirectionalExp X
    rw [correctedLog_directional hDir N log]
  rw [hAsDir]
  have hExpSum (s : Finset ℕ) (hs : s ⊆ Finset.range (N+1)) :
      finiteDirectionalExp N X (fun w => ∑ r ∈ s, term r w) y =
        ∑ r ∈ s, finiteDirectionalExp N X (term r) y := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact correctedExp_const hDir N X 0 y
    | insert r s hrs ih =>
      have hr : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs (Finset.mem_insert_self _ _)))
      have hs' : s ⊆ Finset.range (N+1) := fun n hn => hs (Finset.mem_insert_of_mem hn)
      simp only [Finset.sum_insert hrs]
      change finiteDirectionalExp N X (term r + (fun w => ∑ l ∈ s, term l w)) y = _
      rw [hDir.2.2.2.2.1 N X y hVfield _ _
        (fun n hn => hTermAna r n hr hn y hy) (fun n hn => hPart s hs' n hn y hy),ih hs']
  have hExpR (r : ℕ) (hr : r ≤ N) :
      finiteDirectionalExp N X (term r) y = parameter N ^ r * jetTrunc N (fun ε => f r (pw ε)) := by
    let g := fun w : P9Pt => algebraMap ℂ (JetAlgebra N) (f r w)
    let u := fun _ : P9Pt => parameter N ^ r
    have hg (n : ℕ) (_ : n ≤ N) : AnalyticAt ℂ (fun w => jetCoeff N (g w) n) y := by
      have he : (fun w => jetCoeff N (g w) n) = fun w => if n = 0 then f r w else 0 :=
        funext fun w => (hBasic N).2.2.2.1 _ n
      rw [he]
      split_ifs
      · exact hf r hr y hy
      · exact analyticAt_const
    have hu (n : ℕ) (_ : n ≤ N) : AnalyticAt ℂ (fun w => jetCoeff N (u w) n) y := by
      change AnalyticAt ℂ (fun _ : P9Pt => jetCoeff N (parameter N ^ r) n) y
      exact analyticAt_const
    change finiteDirectionalExp N X (g * u) y = _
    rw [hDir.2.2.2.2.2 N X y hVfield g u hg hu]
    rw [hSub N X y (C.point i j z) hVfield hBody hCoords (f r) (hf r hr y hy)]
    rw [show finiteDirectionalExp N X u y = parameter N ^ r from correctedExp_const hDir N X _ y, mul_comm]
  have hpw : AnalyticAt ℂ pw 0 := AnalyticAt.pi fun d => hLift N (C.point i j z d) 0
  have hpw₀ : pw 0 = y := funext fun d => (hCal.1.1 N _).trans (hBody d)
  have hFa' (r : ℕ) (hr : r ≤ N) : AnalyticAt ℂ (fun ε => f r (pw ε)) 0 :=
    (hf r hr y hy).comp_of_eq hpw hpw₀
  obtain ⟨_,_,_,_,_,_,hMul,_,_,hSum,_⟩ := hCal.1
  refine (hExpSum (Finset.range (N+1)) Subset.rfl).trans ?_
  rw [hSum N (Finset.range (N+1)) (fun r ε => ε^r * f r (pw ε))
    (fun r hr => (analyticAt_id.pow r).fun_mul (hFa' r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))))]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hPower : AnalyticAt ℂ (fun ε : ℂ => ε ^ r) 0 := analyticAt_id.pow r
  rw [hExpR r hle, hMul N hPower (hFa' r hle), hPow.2.2.2.2.2.1]

end ProjectiveTwistorEinsteinGerms.Cards

end

