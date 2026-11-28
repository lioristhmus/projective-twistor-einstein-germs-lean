module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_real
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_iterate_bounds
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `g` is real at the real points of `D_ρ`. -/
def S_c_1_potential_real_v1.RealOn (ρ : ℝ) (g : C1Pt → ℂ) : Prop :=
  ∀ y : Fin 4 → ℝ, c1RealPt y ∈ c1Polydisc ρ → (g (c1RealPt y)).im = 0

theorem S_c_1_potential_real_v1.im_mul (a b : ℂ) (ha : a.im = 0) (hb : b.im = 0) :
    (a * b).im = 0 := by
  simp [Complex.mul_im, ha, hb]

theorem S_c_1_potential_real_v1.im_pow (a : ℂ) (ha : a.im = 0) (n : ℕ) : (a ^ n).im = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact S_c_1_potential_real_v1.im_mul _ _ ih ha

theorem S_c_1_potential_real_v1.im_tsum {ι : Type} (F : ι → ℂ) (h : ∀ i, (F i).im = 0) :
    (∑' i, F i).im = 0 := by
  have hF : ∑' i, F i = ∑' i, ((F i).re : ℂ) :=
    tsum_congr fun i => Complex.ext (by simp) (by simp [h i])
  rw [hF, ← Complex.ofReal_tsum, Complex.ofReal_im]

theorem S_c_1_potential_real_v1.RealOn.mono {ρ ρ' : ℝ} {g : C1Pt → ℂ}
    (h : S_c_1_potential_real_v1.RealOn ρ g) (hle : ρ' ≤ ρ) :
    S_c_1_potential_real_v1.RealOn ρ' g := fun y hy =>
  h y (Metric.ball_subset_ball hle hy)

theorem S_c_1_potential_real_v1.RealOn.zero (ρ : ℝ) :
    S_c_1_potential_real_v1.RealOn ρ (fun _ => 0) := fun _ _ => by simp

theorem S_c_1_potential_real_v1.RealOn.sub {ρ : ℝ} {g g' : C1Pt → ℂ}
    (h : S_c_1_potential_real_v1.RealOn ρ g) (h' : S_c_1_potential_real_v1.RealOn ρ g') :
    S_c_1_potential_real_v1.RealOn ρ (fun x => g x - g' x) := fun y hy => by
  show (g (c1RealPt y) - g' (c1RealPt y)).im = 0
  rw [Complex.sub_im, h y hy, h' y hy, sub_zero]

theorem S_c_1_potential_real_v1.RealOn.const_mul {ρ : ℝ} {g : C1Pt → ℂ}
    (h : S_c_1_potential_real_v1.RealOn ρ g) (c : ℂ) (hc : c.im = 0) :
    S_c_1_potential_real_v1.RealOn ρ (fun x => c * g x) := fun y hy =>
  S_c_1_potential_real_v1.im_mul _ _ hc (h y hy)

theorem S_c_1_potential_real_v1.line (G : C1Pt → ℂ) (P : C1Pt) (a : Fin 4) (c : ℂ)
    (hG : DifferentiableAt ℂ G P) :
    HasDerivAt (fun z : ℂ => G (P + (c * z) • (Pi.single a 1 : C1Pt))) (c * c1D a G P) 0 := by
  have hg : HasDerivAt (fun z : ℂ => P + (c * z) • (Pi.single a 1 : C1Pt))
      ((c * 1) • (Pi.single a 1 : C1Pt)) 0 :=
    (((hasDerivAt_id' (x := (0 : ℂ))).const_mul c).smul_const _).const_add P
  have h := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [mul_one, map_smul, smul_eq_mul] at h
  exact h

theorem S_c_1_potential_real_v1.real_line (y : Fin 4 → ℝ) (a : Fin 4) (t : ℝ) :
    c1RealPt y + (1 * (t : ℂ)) • (Pi.single a 1 : C1Pt) =
      c1RealPt (y + t • (Pi.single a 1 : Fin 4 → ℝ)) := by
  funext i
  by_cases hi : i = a
  · subst hi
    simp [c1RealPt]
  · simp [c1RealPt, hi]

theorem S_c_1_potential_real_v1.RealOn.D {ρ : ℝ} {g : C1Pt → ℂ}
    (h : S_c_1_potential_real_v1.RealOn ρ g) (hg : DifferentiableOn ℂ g (c1Polydisc ρ))
    (a : Fin 4) : S_c_1_potential_real_v1.RealOn ρ (c1D a g) := by
  intro y hy
  have hU : IsOpen (c1Polydisc ρ) := Metric.isOpen_ball
  have hdiff : DifferentiableAt ℂ g (c1RealPt y) := hg.differentiableAt (hU.mem_nhds hy)
  have hl := S_c_1_potential_real_v1.line g (c1RealPt y) a 1 hdiff
  have hl' : HasDerivAt (fun z : ℂ => g (c1RealPt y + (1 * z) • (Pi.single a 1 : C1Pt)))
      (1 * c1D a g (c1RealPt y)) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact hl
  have hr := hl'.comp_ofReal
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr
  have hcont : Continuous (fun t : ℝ => c1RealPt (y + t • (Pi.single a 1 : Fin 4 → ℝ))) := by
    have hR : Continuous c1RealPt :=
      continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
    exact hR.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hmem : ∀ᶠ t in nhds (0 : ℝ),
      c1RealPt (y + t • (Pi.single a 1 : Fin 4 → ℝ)) ∈ c1Polydisc ρ := by
    apply hcont.continuousAt.eventually_mem
    show c1Polydisc ρ ∈ nhds (c1RealPt (y + (0 : ℝ) • (Pi.single a 1 : Fin 4 → ℝ)))
    rw [zero_smul, add_zero]
    exact hU.mem_nhds hy
  have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds (0 : ℝ)]
      (Complex.imCLM ∘ fun t : ℝ => g (c1RealPt y + (1 * (t : ℂ)) • (Pi.single a 1 : C1Pt))) := by
    filter_upwards [hmem] with t ht
    rw [Function.comp_apply, Complex.imCLM_apply, S_c_1_potential_real_v1.real_line]
    exact (h _ ht).symm
  have h0 := (him.congr_of_eventuallyEq hev).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa [Complex.imCLM_apply] using h0

theorem S_c_1_potential_real_v1.memi (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) (i : Fin 4)
    (w : ℂ) (hw : ‖w‖ ≤ ‖x i‖) : Function.update x i w ∈ c1Polydisc ρ := by
  have hx' : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hx'
  show Function.update x i w ∈ Metric.ball 0 ρ
  rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hw.trans_lt ((norm_le_pi_norm x j).trans_lt hx')
  · rw [Function.update_of_ne hj]
    exact (norm_le_pi_norm x j).trans_lt hx'

theorem S_c_1_potential_real_v1.at_mem (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) :
    c1AtTime 0 x ∈ c1Polydisc ρ :=
  S_c_1_potential_real_v1.memi ρ x hx 0 0 (by simp)

theorem S_c_1_potential_real_v1.at_real (y : Fin 4 → ℝ) :
    c1AtTime 0 (c1RealPt y) = c1RealPt (Function.update y 0 0) := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp [c1AtTime, c1RealPt]
  · simp [c1AtTime, c1RealPt, hi]

theorem S_c_1_potential_real_v1.RealOn.slice {ρ : ℝ} {g : C1Pt → ℂ}
    (h : S_c_1_potential_real_v1.RealOn ρ g) :
    S_c_1_potential_real_v1.RealOn ρ (c1Slice g) := by
  intro y hy
  show (g (c1AtTime 0 (c1RealPt y))).im = 0
  have hm := S_c_1_potential_real_v1.at_mem ρ _ hy
  rw [S_c_1_potential_real_v1.at_real] at hm ⊢
  exact h _ hm

theorem S_c_1_potential_real_v1.slice_diff {ρ : ℝ} {g : C1Pt → ℂ}
    (hg : DifferentiableOn ℂ g (c1Polydisc ρ)) : DifferentiableOn ℂ (c1Slice g) (c1Polydisc ρ) := by
  have hrep : c1AtTime 0 = fun x : C1Pt => x + (0 - x 0) • (Pi.single 0 1 : C1Pt) := by
    funext x i
    by_cases hi : i = 0
    · subst hi
      simp [c1AtTime]
    · simp [c1AtTime, hi]
  have hat : Differentiable ℂ (c1AtTime 0) := by
    rw [hrep]
    exact differentiable_id.add
      (((differentiable_const _).sub (differentiable_apply 0)).smul_const _)
  exact hg.comp hat.differentiableOn fun x hx => S_c_1_potential_real_v1.at_mem ρ x hx

theorem S_c_1_potential_real_v1.norm_le (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (w : ℂ) :
    ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg w) hs.2

theorem S_c_1_potential_real_v1.RealOn.I1 {ρ : ℝ} {g : C1Pt → ℂ}
    (h : S_c_1_potential_real_v1.RealOn ρ g) : S_c_1_potential_real_v1.RealOn ρ (c1I1 g) := by
  intro y hy
  have hpt : ∀ s : ℝ, Function.update (c1RealPt y) 1 ((s : ℂ) * c1RealPt y 1) =
      c1RealPt (Function.update y 1 (s * y 1)) := by
    intro s
    funext i
    by_cases hi : i = 1
    · subst hi
      simp [c1RealPt]
    · simp [c1RealPt, hi]
  have hcongr : Set.EqOn
      (fun s : ℝ => c1RealPt y 1 * g (Function.update (c1RealPt y) 1 ((s : ℂ) * c1RealPt y 1)))
      (fun s : ℝ => ((y 1 * (g (c1RealPt (Function.update y 1 (s * y 1)))).re : ℝ) : ℂ))
      (Set.uIcc 0 1) := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
    have hm : c1RealPt (Function.update y 1 (s * y 1)) ∈ c1Polydisc ρ := by
      rw [← hpt]
      exact S_c_1_potential_real_v1.memi ρ _ hy 1 _
        (S_c_1_potential_real_v1.norm_le s hs' _)
    have him := h _ hm
    have hy1 : c1RealPt y 1 = ((y 1 : ℝ) : ℂ) := rfl
    show c1RealPt y 1 * g (Function.update (c1RealPt y) 1 ((s : ℂ) * c1RealPt y 1)) =
      ((y 1 * (g (c1RealPt (Function.update y 1 (s * y 1)))).re : ℝ) : ℂ)
    rw [hpt, hy1]
    apply Complex.ext
    · simp
    · simp [him]
  show (∫ s in (0 : ℝ)..1, c1RealPt y 1 *
      g (Function.update (c1RealPt y) 1 ((s : ℂ) * c1RealPt y 1))).im = 0
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
    Complex.ofReal_im]

theorem S_c_1_potential_real_v1.iterI1 {ρ : ℝ} {g : C1Pt → ℂ}
    (h : S_c_1_potential_real_v1.RealOn ρ g) :
    ∀ n : ℕ, S_c_1_potential_real_v1.RealOn ρ (c1I1^[n] g) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.I1

theorem S_c_1_potential_real_v1.iter {ρ : ℝ} (L : (C1Pt → ℂ) → C1Pt → ℂ)
    (step : ∀ f : C1Pt → ℂ, DifferentiableOn ℂ f (c1Polydisc ρ) →
      S_c_1_potential_real_v1.RealOn ρ f → S_c_1_potential_real_v1.RealOn ρ (L f))
    (g : C1Pt → ℂ) (hd : ∀ n, DifferentiableOn ℂ (L^[n] g) (c1Polydisc ρ))
    (h : S_c_1_potential_real_v1.RealOn ρ g) :
    ∀ j : ℕ, S_c_1_potential_real_v1.RealOn ρ (L^[j] g) := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact step _ (hd j) ih

theorem S_c_1_potential_real_v1.term_real (G : C1Pt → ℂ) (k : ℕ) (y : Fin 4 → ℝ)
    (hG : (G (c1AtTime 0 (c1RealPt y))).im = 0) :
    ((c1RealPt y) 0 ^ k / (k.factorial : ℂ) * G (c1AtTime 0 (c1RealPt y))).im = 0 := by
  have h1 : (c1RealPt y) 0 ^ k / (k.factorial : ℂ) = ((y 0 ^ k / k.factorial : ℝ) : ℂ) := by
    simp [c1RealPt]
  rw [h1, Complex.im_ofReal_mul, hG, mul_zero]

theorem S_c_1_potential_real_v1.A_cases (ε : ℂ) (T : C1Field) (a b : Fin 4) :
    c1Comp (c1DataA ε T) a b =
      if a = b ∧ a ≠ 0 then c1PoissonF ε T else fun _ => 0 := by
  funext x
  simp only [c1Comp, c1DataA]
  split_ifs <;> rfl

theorem S_c_1_potential_real_v1.B_cases (ε : ℂ) (T : C1Field) (a b : Fin 4) :
    c1Comp (c1DataB ε T) a b =
      if a = 0 ∧ b = 0 then (fun _ => 0)
      else if a = 0 then (fun x => -ε * c1D b (c1PoissonF ε T) x)
      else if b = 0 then (fun x => -ε * c1D a (c1PoissonF ε T) x)
      else if a = 1 ∧ b = 1 then c1DataB11 T
      else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then c1DataB12 T
      else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then c1DataB13 T
      else (fun _ => 0) := by
  funext x
  simp only [c1Comp, c1DataB]
  split_ifs <;> rfl

theorem S_c_1_potential_real_v1.hbar_real (T : C1Field) (ρ : ℝ) (y : Fin 4 → ℝ)
    (hy : c1RealPt y ∈ c1Polydisc ρ)
    (hA : ∀ a b j, S_c_1_potential_real_v1.RealOn ρ
      ((c1WaveStep (-1))^[j] (c1Comp (c1DataA (-1) T) a b)))
    (hB : ∀ a b j, S_c_1_potential_real_v1.RealOn ρ
      ((c1WaveStep (-1))^[j] (c1Comp (c1DataB (-1) T) a b)))
    (hS : ∀ a b l j, S_c_1_potential_real_v1.RealOn ρ
      ((c1WaveStep (-1))^[j] (c1Slice ((c1D 0)^[l] (c1Comp T a b)))))
    (a b : Fin 4) : (c1HBar (-1) T (c1RealPt y) a b).im = 0 := by
  show ((∑' j : ℕ,
      ((c1RealPt y 0) ^ (2 * j) / ((2 * j).factorial : ℂ) *
          ((c1WaveStep (-1))^[j] (c1Comp (c1DataA (-1) T) a b)) (c1AtTime 0 (c1RealPt y))
        + (c1RealPt y 0) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) *
          ((c1WaveStep (-1))^[j] (c1Comp (c1DataB (-1) T) a b)) (c1AtTime 0 (c1RealPt y))))
    + -2 * (-1) * ∑' p : ℕ × ℕ,
      (c1RealPt y 0) ^ (p.1 + 2 * p.2 + 2) / ((p.1 + 2 * p.2 + 2).factorial : ℂ) *
        ((c1WaveStep (-1))^[p.2] (c1Slice ((c1D 0)^[p.1] (c1Comp T a b))))
          (c1AtTime 0 (c1RealPt y))).im = 0
  rw [Complex.add_im, S_c_1_potential_real_v1.im_tsum _ fun j => ?_,
    S_c_1_potential_real_v1.im_mul _ _ (by norm_num)
      (S_c_1_potential_real_v1.im_tsum _ fun p => ?_), add_zero]
  · exact S_c_1_potential_real_v1.term_real _ _ _ ((hS a b p.1 p.2).slice y hy)
  · rw [Complex.add_im, S_c_1_potential_real_v1.term_real _ _ _ ((hA a b j).slice y hy),
      S_c_1_potential_real_v1.term_real _ _ _ ((hB a b j).slice y hy), add_zero]

theorem S_c_1_potential_real_v1.tr_real (h : C1Field) (P : C1Pt)
    (hh : ∀ a b, (h P a b).im = 0) (a b : Fin 4) :
    (c1TraceReverse (-1) h P a b).im = 0 := by
  have hinv : ∀ i, (c1EtaInv (-1) i).im = 0 := by
    intro i
    fin_cases i <;> simp [c1EtaInv]
  have htr : (c1Trace (-1) (h P)).im = 0 := by
    unfold c1Trace
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => S_c_1_potential_real_v1.im_mul _ _ (hinv i) (hh i i)
  have heta : (c1EtaTensor (-1) a b).im = 0 := by
    fin_cases a <;> fin_cases b <;> simp [c1EtaTensor, c1Eta]
  show (h P a b - 1 / 2 * c1Trace (-1) (h P) * c1EtaTensor (-1) a b).im = 0
  rw [Complex.sub_im, S_c_1_potential_real_v1.im_mul _ _
    (S_c_1_potential_real_v1.im_mul _ _ (by simp) htr) heta, hh a b, sub_zero]

theorem S_c_1_potential_real_v1.tr_diff (ε : ℂ) (h : C1Field) (U : Set C1Pt)
    (hd : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (c1TraceReverse ε h) U := by
  have heq : c1TraceReverse ε h =
      fun x => h x - (1 / 2 * c1Trace ε (h x)) • c1EtaTensor ε := by
    funext x a b
    simp only [c1TraceReverse, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have htr : DifferentiableOn ℂ (fun y => c1Trace ε (h y)) U := by
    show DifferentiableOn ℂ (fun y => ∑ a, c1EtaInv ε a * h y a a) U
    exact DifferentiableOn.fun_sum fun a _ =>
      (differentiableOn_pi.1 (differentiableOn_pi.1 hd a) a).const_mul _
  rw [heq]
  exact hd.fun_sub ((htr.const_mul (1 / 2)).smul_const _)

/-- Reality of all the series data, for a source `T` holomorphic and real on `D_R`. -/
theorem S_c_1_potential_real_v1.data_real (hI : T_c_1_I1_calculus) (hib : T_c_1_iterate_bounds)
    (R ρ : ℝ) (hρR : ρ ≤ R) (T : C1Field) (hTd : DifferentiableOn ℂ T (c1Polydisc R))
    (hTr : ∀ a b, S_c_1_potential_real_v1.RealOn R (c1Comp T a b))
    (hfd : DifferentiableOn ℂ (c1PoissonF (-1) T) (c1Polydisc ρ)) (y : Fin 4 → ℝ)
    (hy : c1RealPt y ∈ c1Polydisc ρ) (a b : Fin 4) :
    (c1HBar (-1) T (c1RealPt y) a b).im = 0 := by
  have hI' := hI
  unfold T_c_1_I1_calculus at hI'
  have hib' := hib
  unfold T_c_1_iterate_bounds at hib'
  have hO : ∀ r : ℝ, IsOpen (c1Polydisc r) := fun r => Metric.isOpen_ball
  have itB := fun (r : ℝ) (g : C1Pt → ℂ) (hg : DifferentiableOn ℂ g (c1Polydisc r)) =>
    hib'.1 (c1Polydisc r) g (hO r) hg
  have dD : ∀ (r : ℝ) (a : Fin 4) (g : C1Pt → ℂ), DifferentiableOn ℂ g (c1Polydisc r) →
      DifferentiableOn ℂ (c1D a g) (c1Polydisc r) := fun r a g hg => (itB r g hg 1).1 a
  have hsub : c1Polydisc ρ ⊆ c1Polydisc R := Metric.ball_subset_ball hρR
  have hTc : ∀ a b, DifferentiableOn ℂ (c1Comp T a b) (c1Polydisc R) := fun a b =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hTd a) b
  have stepW : ∀ (r : ℝ) (f : C1Pt → ℂ), DifferentiableOn ℂ f (c1Polydisc r) →
      S_c_1_potential_real_v1.RealOn r f → S_c_1_potential_real_v1.RealOn r (c1WaveStep (-1) f) := by
    intro r f hf h y hy
    have h1 := ((h.D hf 1).D (dD r 1 f hf) 1) y hy
    have h2 := ((h.D hf 2).D (dD r 2 f hf) 2) y hy
    have h3 := ((h.D hf 3).D (dD r 3 f hf) 3) y hy
    show (-(-1) * (c1D 1 (c1D 1 f) (c1RealPt y) +
      (c1D 2 (c1D 2 f) (c1RealPt y) + c1D 3 (c1D 3 f) (c1RealPt y)))).im = 0
    simp [h1, h2, h3]
  have stepL : ∀ f : C1Pt → ℂ, DifferentiableOn ℂ f (c1Polydisc R) →
      S_c_1_potential_real_v1.RealOn R f → S_c_1_potential_real_v1.RealOn R (c1LapTan f) := by
    intro f hf h y hy
    have h2 := ((h.D hf 2).D (dD R 2 f hf) 2) y hy
    have h3 := ((h.D hf 3).D (dD R 3 f hf) 3) y hy
    show (c1D 2 (c1D 2 f) (c1RealPt y) + c1D 3 (c1D 3 f) (c1RealPt y)).im = 0
    rw [Complex.add_im, h2, h3, add_zero]
  -- the Poisson series is real on `D_R`
  have hfr : S_c_1_potential_real_v1.RealOn R (c1PoissonF (-1) T) := by
    intro y hy
    have hg0 := S_c_1_potential_real_v1.slice_diff (hTc 0 0)
    have hj : ∀ j : ℕ, ((-1 : ℂ) ^ j *
        (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) (c1RealPt y)).im = 0 := by
      intro j
      refine S_c_1_potential_real_v1.im_mul _ _
        (S_c_1_potential_real_v1.im_pow _ (by simp) j) ?_
      refine S_c_1_potential_real_v1.iterI1 ?_ _ y hy
      exact S_c_1_potential_real_v1.iter c1LapTan stepL _ (fun n => (itB R _ hg0 n).2.2)
        (hTr 0 0).slice j
    show (-2 * (-1) * ∑' j : ℕ, (-1 : ℂ) ^ j *
        (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) (c1RealPt y)).im = 0
    exact S_c_1_potential_real_v1.im_mul _ _ (by norm_num)
      (S_c_1_potential_real_v1.im_tsum _ hj)
  -- the data `B_12`, `B_13`, `B_11`
  have hB12 : DifferentiableOn ℂ (c1DataB12 T) (c1Polydisc R) ∧
      S_c_1_potential_real_v1.RealOn R (c1DataB12 T) :=
    ⟨(hI' R _ (S_c_1_potential_real_v1.slice_diff (hTc 0 2))).1.const_mul 2,
      ((hTr 0 2).slice.I1).const_mul 2 (by simp)⟩
  have hB13 : DifferentiableOn ℂ (c1DataB13 T) (c1Polydisc R) ∧
      S_c_1_potential_real_v1.RealOn R (c1DataB13 T) :=
    ⟨(hI' R _ (S_c_1_potential_real_v1.slice_diff (hTc 0 3))).1.const_mul 2,
      ((hTr 0 3).slice.I1).const_mul 2 (by simp)⟩
  have hB11 : DifferentiableOn ℂ (c1DataB11 T) (c1Polydisc R) ∧
      S_c_1_potential_real_v1.RealOn R (c1DataB11 T) := by
    refine ⟨(hI' R _ ((((S_c_1_potential_real_v1.slice_diff (hTc 0 1)).const_mul 2).fun_sub
      (dD R 2 _ hB12.1)).fun_sub (dD R 3 _ hB13.1))).1, ?_⟩
    exact ((((hTr 0 1).slice.const_mul 2 (by simp)).sub (hB12.2.D hB12.1 2)).sub
      (hB13.2.D hB13.1 3)).I1
  have hfr' : S_c_1_potential_real_v1.RealOn ρ (c1PoissonF (-1) T) := hfr.mono hρR
  have hPA : ∀ a b, DifferentiableOn ℂ (c1Comp (c1DataA (-1) T) a b) (c1Polydisc ρ) ∧
      S_c_1_potential_real_v1.RealOn ρ (c1Comp (c1DataA (-1) T) a b) := by
    intro a b
    rw [S_c_1_potential_real_v1.A_cases]
    split_ifs
    · exact ⟨hfd, hfr'⟩
    · exact ⟨differentiableOn_const 0, S_c_1_potential_real_v1.RealOn.zero ρ⟩
  have hPB : ∀ a b, DifferentiableOn ℂ (c1Comp (c1DataB (-1) T) a b) (c1Polydisc ρ) ∧
      S_c_1_potential_real_v1.RealOn ρ (c1Comp (c1DataB (-1) T) a b) := by
    intro a b
    rw [S_c_1_potential_real_v1.B_cases]
    split_ifs
    · exact ⟨differentiableOn_const 0, S_c_1_potential_real_v1.RealOn.zero ρ⟩
    · exact ⟨(dD ρ b _ hfd).const_mul _, (hfr'.D hfd b).const_mul _ (by simp)⟩
    · exact ⟨(dD ρ a _ hfd).const_mul _, (hfr'.D hfd a).const_mul _ (by simp)⟩
    · exact ⟨hB11.1.mono hsub, hB11.2.mono hρR⟩
    · exact ⟨hB12.1.mono hsub, hB12.2.mono hρR⟩
    · exact ⟨hB13.1.mono hsub, hB13.2.mono hρR⟩
    · exact ⟨differentiableOn_const 0, S_c_1_potential_real_v1.RealOn.zero ρ⟩
  refine S_c_1_potential_real_v1.hbar_real T ρ y hy (fun a b j => ?_) (fun a b j => ?_)
    (fun a b l j => ?_) a b
  · exact S_c_1_potential_real_v1.iter (c1WaveStep (-1)) (stepW ρ) _
      (fun n => (itB ρ _ (hPA a b).1 n).2.1 (-1)) (hPA a b).2 j
  · exact S_c_1_potential_real_v1.iter (c1WaveStep (-1)) (stepW ρ) _
      (fun n => (itB ρ _ (hPB a b).1 n).2.1 (-1)) (hPB a b).2 j
  · have hl := S_c_1_potential_real_v1.iter (c1D 0) (fun f hf h => h.D hf 0) _
      (fun n => (itB R _ (hTc a b) n).1 0) (hTr a b) l
    have hsd := S_c_1_potential_real_v1.slice_diff ((itB R _ (hTc a b) l).1 0)
    exact (S_c_1_potential_real_v1.iter (c1WaveStep (-1)) (stepW R) _
      (fun n => (itB R _ hsd n).2.1 (-1)) hl.slice j).mono hρR

theorem S_c_1_potential_real_v1 (h₁ : T_c_1_poisson_series) (h₂ : T_c_1_I1_calculus)
    (h₃ : T_c_1_iterate_bounds) : T_c_1_potential_real := by
  have hpois := h₁
  unfold T_c_1_poisson_series at hpois
  unfold T_c_1_potential_real
  obtain ⟨cp, _Cp, hcp, hcp1, _hCp, hP⟩ := hpois (-1) (Or.inr rfl)
  refine ⟨cp / 2, by positivity, ?_⟩
  intro R S hR hS hreal y hy a b
  obtain ⟨hSd, -, -⟩ := hS
  have hTd := S_c_1_potential_real_v1.tr_diff (-1) S _ hSd
  have hTr : ∀ a b, S_c_1_potential_real_v1.RealOn R (c1Comp (c1TraceReverse (-1) S) a b) :=
    fun a b z hz => S_c_1_potential_real_v1.tr_real S _ (hreal z hz) a b
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ c1Polydisc (R / 2), ‖c1TraceReverse (-1) S x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : C1Pt) (R / 2)).exists_bound_of_continuousOn
      (hTd.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
    exact ⟨M, fun x hx => hM x (Metric.ball_subset_closedBall hx)⟩
  have hR2 : c1Polydisc (R / 2) ⊆ c1Polydisc R := Metric.ball_subset_ball (by linarith)
  have hfd := (hP (R / 2) M _ (by positivity) (hTd.mono hR2) hM).1
  have hρR : cp * (R / 2) ≤ R := by
    have := mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ R / 2) hcp1
    linarith
  have hy' : c1RealPt y ∈ c1Polydisc (cp * (R / 2)) := by
    rw [show cp * (R / 2) = cp / 2 * R by ring]
    exact hy
  unfold c1Potential
  exact S_c_1_potential_real_v1.tr_real _ _ (fun a b =>
    S_c_1_potential_real_v1.data_real h₂ h₃ R _ hρR _ hTd hTr hfd y hy' a b) a b

end ProjectiveTwistorEinsteinGerms.Cards
