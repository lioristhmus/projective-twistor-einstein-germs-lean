module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_homogeneous
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_solves
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_iterate_bounds
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Weighted homogeneity: `w^m g(w x) = w^e g(x)` for all `w, x`. -/
def S_c_1_potential_homogeneous_v1.H (g : C1Pt → ℂ) (m e : ℕ) : Prop :=
  ∀ (w : ℂ) (x : C1Pt), w ^ m * g (w • x) = w ^ e * g x

theorem S_c_1_potential_homogeneous_v1.H.lift {g : C1Pt → ℂ} {m e : ℕ}
    (h : S_c_1_potential_homogeneous_v1.H g m e) (n : ℕ) :
    S_c_1_potential_homogeneous_v1.H g (m + n) (e + n) := by
  intro w x
  calc w ^ (m + n) * g (w • x) = w ^ n * (w ^ m * g (w • x)) := by ring
    _ = w ^ n * (w ^ e * g x) := by rw [h w x]
    _ = w ^ (e + n) * g x := by ring

theorem S_c_1_potential_homogeneous_v1.H.zero (m e : ℕ) :
    S_c_1_potential_homogeneous_v1.H (fun _ => 0) m e := by
  intro w x
  simp

theorem S_c_1_potential_homogeneous_v1.H.add {g g' : C1Pt → ℂ} {m e : ℕ}
    (h : S_c_1_potential_homogeneous_v1.H g m e) (h' : S_c_1_potential_homogeneous_v1.H g' m e) :
    S_c_1_potential_homogeneous_v1.H (fun x => g x + g' x) m e := by
  intro w x
  show w ^ m * (g (w • x) + g' (w • x)) = w ^ e * (g x + g' x)
  linear_combination h w x + h' w x

theorem S_c_1_potential_homogeneous_v1.H.sub {g g' : C1Pt → ℂ} {m e : ℕ}
    (h : S_c_1_potential_homogeneous_v1.H g m e) (h' : S_c_1_potential_homogeneous_v1.H g' m e) :
    S_c_1_potential_homogeneous_v1.H (fun x => g x - g' x) m e := by
  intro w x
  show w ^ m * (g (w • x) - g' (w • x)) = w ^ e * (g x - g' x)
  linear_combination h w x - h' w x

theorem S_c_1_potential_homogeneous_v1.H.const_mul {g : C1Pt → ℂ} {m e : ℕ}
    (h : S_c_1_potential_homogeneous_v1.H g m e) (c : ℂ) :
    S_c_1_potential_homogeneous_v1.H (fun x => c * g x) m e := by
  intro w x
  show w ^ m * (c * g (w • x)) = w ^ e * (c * g x)
  linear_combination c * h w x

theorem S_c_1_potential_homogeneous_v1.line (G : C1Pt → ℂ) (P : C1Pt) (a : Fin 4) (c : ℂ)
    (hG : DifferentiableAt ℂ G P) :
    HasDerivAt (fun z : ℂ => G (P + (c * z) • (Pi.single a 1 : C1Pt))) (c * c1D a G P) 0 := by
  have hg : HasDerivAt (fun z : ℂ => P + (c * z) • (Pi.single a 1 : C1Pt))
      ((c * 1) • (Pi.single a 1 : C1Pt)) 0 :=
    (((hasDerivAt_id' (x := (0 : ℂ))).const_mul c).smul_const _).const_add P
  have h := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [mul_one, map_smul, smul_eq_mul] at h
  exact h

theorem S_c_1_potential_homogeneous_v1.H.D {g : C1Pt → ℂ} {m e : ℕ}
    (h : S_c_1_potential_homogeneous_v1.H g m e) (hg : Differentiable ℂ g) (a : Fin 4) :
    S_c_1_potential_homogeneous_v1.H (c1D a g) (m + 1) e := by
  intro w x
  have h1 := (S_c_1_potential_homogeneous_v1.line g (w • x) a w (hg _)).const_mul (w ^ m)
  have h2 := (S_c_1_potential_homogeneous_v1.line g x a 1 (hg _)).const_mul (w ^ e)
  have hfun : (fun z : ℂ => w ^ m * g (w • x + (w * z) • (Pi.single a 1 : C1Pt))) =
      fun z : ℂ => w ^ e * g (x + (1 * z) • (Pi.single a 1 : C1Pt)) := by
    funext z
    have h3 := h w (x + (1 * z) • (Pi.single a 1 : C1Pt))
    simp only [smul_add, smul_smul, one_mul] at h3 ⊢
    exact h3
  rw [hfun] at h1
  have h3 := h1.unique h2
  calc w ^ (m + 1) * c1D a g (w • x) = w ^ m * (w * c1D a g (w • x)) := by ring
    _ = w ^ e * (1 * c1D a g x) := h3
    _ = w ^ e * c1D a g x := by ring

theorem S_c_1_potential_homogeneous_v1.upd (w : ℂ) (x : C1Pt) (s : ℂ) :
    Function.update (w • x) 1 (s * (w • x) 1) = w • Function.update x 1 (s * x 1) := by
  funext i
  by_cases hi : i = 1
  · subst hi
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Function.update_of_ne hi, Pi.smul_apply]

theorem S_c_1_potential_homogeneous_v1.H.I1 {k : C1Pt → ℂ} {m e : ℕ}
    (h : S_c_1_potential_homogeneous_v1.H k (m + 1) e) :
    S_c_1_potential_homogeneous_v1.H (c1I1 k) m e := by
  intro w x
  simp only [c1I1]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [S_c_1_potential_homogeneous_v1.upd]
  have h1 := h w (Function.update x 1 ((s : ℂ) * x 1))
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination x 1 * h1

theorem S_c_1_potential_homogeneous_v1.at_smul (w : ℂ) (x : C1Pt) :
    c1AtTime 0 (w • x) = w • c1AtTime 0 x := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp [c1AtTime]
  · simp [c1AtTime, hi]

theorem S_c_1_potential_homogeneous_v1.H.slice {g : C1Pt → ℂ} {m e : ℕ}
    (h : S_c_1_potential_homogeneous_v1.H g m e) :
    S_c_1_potential_homogeneous_v1.H (c1Slice g) m e := by
  intro w x
  show w ^ m * g (c1AtTime 0 (w • x)) = w ^ e * g (c1AtTime 0 x)
  rw [S_c_1_potential_homogeneous_v1.at_smul]
  exact h w _

theorem S_c_1_potential_homogeneous_v1.H.iter (L : (C1Pt → ℂ) → C1Pt → ℂ) (k e : ℕ)
    (step : ∀ (f : C1Pt → ℂ) (m : ℕ), Differentiable ℂ f →
      S_c_1_potential_homogeneous_v1.H f m e → S_c_1_potential_homogeneous_v1.H (L f) (m + k) e)
    (g : C1Pt → ℂ) (m : ℕ) (hd : ∀ n, Differentiable ℂ (L^[n] g))
    (h : S_c_1_potential_homogeneous_v1.H g m e) :
    ∀ j : ℕ, S_c_1_potential_homogeneous_v1.H (L^[j] g) (m + k * j) e := by
  intro j
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply, mul_zero, add_zero]
    exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', show m + k * (j + 1) = m + k * j + k by ring]
    exact step _ _ (hd j) ih

theorem S_c_1_potential_homogeneous_v1.H.iterI1 (n : ℕ) :
    ∀ (k : C1Pt → ℂ) (m e : ℕ), S_c_1_potential_homogeneous_v1.H k (m + n) e →
      S_c_1_potential_homogeneous_v1.H (c1I1^[n] k) m e := by
  induction n with
  | zero =>
    intro k m e h
    exact h
  | succ n ih =>
    intro k m e h
    rw [Function.iterate_succ_apply']
    have h' : S_c_1_potential_homogeneous_v1.H k (m + 1 + n) e := by
      rwa [show m + 1 + n = m + (n + 1) by ring]
    exact (ih k (m + 1) e h').I1

theorem S_c_1_potential_homogeneous_v1.term (G : C1Pt → ℂ) (k e : ℕ)
    (h : S_c_1_potential_homogeneous_v1.H G k e) (w : ℂ) (x : C1Pt) :
    (w • x) 0 ^ k / (k.factorial : ℂ) * G (c1AtTime 0 (w • x)) =
      w ^ e * (x 0 ^ k / (k.factorial : ℂ) * G (c1AtTime 0 x)) := by
  rw [S_c_1_potential_homogeneous_v1.at_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
  linear_combination (x 0 ^ k / (k.factorial : ℂ)) * h w (c1AtTime 0 x)

theorem S_c_1_potential_homogeneous_v1.entire {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (g : C1Pt → F)
    (h : ∀ ρ : ℝ, 0 < ρ → DifferentiableOn ℂ g (c1Polydisc ρ)) : Differentiable ℂ g := by
  intro x
  have hx : x ∈ c1Polydisc (‖x‖ + 1) := mem_ball_zero_iff.2 (by linarith)
  exact (h _ (by positivity)).differentiableAt (Metric.isOpen_ball.mem_nhds hx)

theorem S_c_1_potential_homogeneous_v1.bdd {F : Type} [NormedAddCommGroup F] (g : C1Pt → F)
    (R : ℝ) (hg : ContinuousOn g (Metric.closedBall 0 R)) :
    ∃ M : ℝ, ∀ x ∈ c1Polydisc R, ‖g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : C1Pt) R).exists_bound_of_continuousOn hg
  exact ⟨M, fun x hx => hM x (Metric.ball_subset_closedBall hx)⟩

theorem S_c_1_potential_homogeneous_v1.trace_diff (ε : ℂ) (h : C1Field) (U : Set C1Pt)
    (hd : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (fun y => c1Trace ε (h y)) U := by
  show DifferentiableOn ℂ (fun y => ∑ a, c1EtaInv ε a * h y a a) U
  exact DifferentiableOn.fun_sum fun a _ =>
    (differentiableOn_pi.1 (differentiableOn_pi.1 hd a) a).const_mul _

theorem S_c_1_potential_homogeneous_v1.tr_diff (ε : ℂ) (h : C1Field) (U : Set C1Pt)
    (hd : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (c1TraceReverse ε h) U := by
  have heq : c1TraceReverse ε h =
      fun x => h x - (1 / 2 * c1Trace ε (h x)) • c1EtaTensor ε := by
    funext x a b
    simp only [c1TraceReverse, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact hd.fun_sub
    (((S_c_1_potential_homogeneous_v1.trace_diff ε h U hd).const_mul (1 / 2)).smul_const _)

theorem S_c_1_potential_homogeneous_v1.trace_smul (ε c : ℂ) (X : C1Tensor) :
    c1Trace ε (c • X) = c * c1Trace ε X := by
  unfold c1Trace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem S_c_1_potential_homogeneous_v1.tr_hom (ε : ℂ) (h : C1Field) (n : ℕ) (w : ℂ)
    (x : C1Pt) (hh : h (w • x) = w ^ n • h x) :
    c1TraceReverse ε h (w • x) = w ^ n • c1TraceReverse ε h x := by
  funext a b
  simp only [c1TraceReverse, hh, S_c_1_potential_homogeneous_v1.trace_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The data term of `c1HBar`. -/
def S_c_1_potential_homogeneous_v1.dterm (ε : ℂ) (T : C1Field) (a b : Fin 4) (x : C1Pt)
    (j : ℕ) : ℂ :=
  (x 0) ^ (2 * j) / ((2 * j).factorial : ℂ) *
      ((c1WaveStep ε)^[j] (c1Comp (c1DataA ε T) a b)) (c1AtTime 0 x)
    + (x 0) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) *
      ((c1WaveStep ε)^[j] (c1Comp (c1DataB ε T) a b)) (c1AtTime 0 x)

/-- The source term of `c1HBar`. -/
def S_c_1_potential_homogeneous_v1.sterm (ε : ℂ) (T : C1Field) (a b : Fin 4) (x : C1Pt)
    (p : ℕ × ℕ) : ℂ :=
  (x 0) ^ (p.1 + 2 * p.2 + 2) / ((p.1 + 2 * p.2 + 2).factorial : ℂ) *
    ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] (c1Comp T a b)))) (c1AtTime 0 x)

theorem S_c_1_potential_homogeneous_v1.hbar_eq (ε : ℂ) (T : C1Field) (x : C1Pt) (a b : Fin 4) :
    c1HBar ε T x a b = (∑' j, S_c_1_potential_homogeneous_v1.dterm ε T a b x j) +
      -2 * ε * ∑' p, S_c_1_potential_homogeneous_v1.sterm ε T a b x p := rfl

theorem S_c_1_potential_homogeneous_v1.hbar_hom (ε : ℂ) (T : C1Field) (n : ℕ)
    (hA : ∀ a b j, S_c_1_potential_homogeneous_v1.H
      ((c1WaveStep ε)^[j] (c1Comp (c1DataA ε T) a b)) (2 * j) n)
    (hB : ∀ a b j, S_c_1_potential_homogeneous_v1.H
      ((c1WaveStep ε)^[j] (c1Comp (c1DataB ε T) a b)) (2 * j + 1) n)
    (hS : ∀ a b l j, S_c_1_potential_homogeneous_v1.H
      ((c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] (c1Comp T a b)))) (l + 2 * j + 2) n)
    (w : ℂ) (x : C1Pt) : c1HBar ε T (w • x) = w ^ n • c1HBar ε T x := by
  funext a b
  have hd : ∀ j, S_c_1_potential_homogeneous_v1.dterm ε T a b (w • x) j =
      w ^ n * S_c_1_potential_homogeneous_v1.dterm ε T a b x j := by
    intro j
    simp only [S_c_1_potential_homogeneous_v1.dterm]
    rw [S_c_1_potential_homogeneous_v1.term _ _ _ (hA a b j) w x,
      S_c_1_potential_homogeneous_v1.term _ _ _ (hB a b j) w x]
    ring
  have hs : ∀ p, S_c_1_potential_homogeneous_v1.sterm ε T a b (w • x) p =
      w ^ n * S_c_1_potential_homogeneous_v1.sterm ε T a b x p := by
    intro p
    simp only [S_c_1_potential_homogeneous_v1.sterm]
    exact S_c_1_potential_homogeneous_v1.term _ _ _ (hS a b p.1 p.2) w x
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, S_c_1_potential_homogeneous_v1.hbar_eq,
    S_c_1_potential_homogeneous_v1.hbar_eq, tsum_congr hd, tsum_congr hs, tsum_mul_left,
    tsum_mul_left]
  ring

theorem S_c_1_potential_homogeneous_v1.A_cases (ε : ℂ) (T : C1Field) (a b : Fin 4) :
    c1Comp (c1DataA ε T) a b =
      if a = b ∧ a ≠ 0 then c1PoissonF ε T else fun _ => 0 := by
  funext x
  simp only [c1Comp, c1DataA]
  split_ifs <;> rfl

theorem S_c_1_potential_homogeneous_v1.B_cases (ε : ℂ) (T : C1Field) (a b : Fin 4) :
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

theorem S_c_1_potential_homogeneous_v1.hbar_hom_of (hI : T_c_1_I1_calculus)
    (hib : T_c_1_iterate_bounds) (ε : ℂ) (d : ℕ) (T : C1Field) (hT : Differentiable ℂ T)
    (hTh : ∀ (w : ℂ) (x : C1Pt), T (w • x) = w ^ d • T x)
    (hf : Differentiable ℂ (c1PoissonF ε T)) (w : ℂ) (x : C1Pt) :
    c1HBar ε T (w • x) = w ^ (d + 2) • c1HBar ε T x := by
  have hI' := hI
  unfold T_c_1_I1_calculus at hI'
  have hib' := hib
  unfold T_c_1_iterate_bounds at hib'
  have itB : ∀ g : C1Pt → ℂ, Differentiable ℂ g → ∀ n,
      (∀ a : Fin 4, Differentiable ℂ ((c1D a)^[n] g)) ∧
      Differentiable ℂ ((c1WaveStep ε)^[n] g) ∧ Differentiable ℂ (c1LapTan^[n] g) := by
    intro g hg n
    obtain ⟨h1, h2, h3⟩ := hib'.1 Set.univ g isOpen_univ hg.differentiableOn n
    exact ⟨fun a => differentiableOn_univ.1 (h1 a), differentiableOn_univ.1 (h2 ε),
      differentiableOn_univ.1 h3⟩
  have dD : ∀ (a : Fin 4) (g : C1Pt → ℂ), Differentiable ℂ g → Differentiable ℂ (c1D a g) :=
    fun a g hg => (itB g hg 1).1 a
  have dI : ∀ g : C1Pt → ℂ, Differentiable ℂ g → Differentiable ℂ (c1I1 g) := fun g hg =>
    S_c_1_potential_homogeneous_v1.entire _ fun ρ _ => (hI' ρ g hg.differentiableOn).1
  have hat : Differentiable ℂ (c1AtTime 0) := by
    have hrep : c1AtTime 0 = fun x : C1Pt => x + (0 - x 0) • (Pi.single 0 1 : C1Pt) := by
      funext x i
      by_cases hi : i = 0
      · subst hi
        simp [c1AtTime]
      · simp [c1AtTime, hi]
    rw [hrep]
    exact differentiable_id.add
      (((differentiable_const _).sub (differentiable_apply 0)).smul_const _)
  have dS : ∀ g : C1Pt → ℂ, Differentiable ℂ g → Differentiable ℂ (c1Slice g) :=
    fun g hg => hg.comp hat
  -- the operators raise the weight
  have stepW : ∀ (g : C1Pt → ℂ) (m : ℕ), Differentiable ℂ g →
      S_c_1_potential_homogeneous_v1.H g m (d + 2) →
      S_c_1_potential_homogeneous_v1.H (c1WaveStep ε g) (m + 2) (d + 2) := by
    intro g m hg h
    have h1 := (h.D hg 1).D (dD 1 g hg) 1
    have h2 := (h.D hg 2).D (dD 2 g hg) 2
    have h3 := (h.D hg 3).D (dD 3 g hg) 3
    exact (h1.add (h2.add h3)).const_mul (-ε)
  have stepL : ∀ (e : ℕ) (g : C1Pt → ℂ) (m : ℕ), Differentiable ℂ g →
      S_c_1_potential_homogeneous_v1.H g m e →
      S_c_1_potential_homogeneous_v1.H (c1LapTan g) (m + 2) e := by
    intro e g m hg h
    have h2 := (h.D hg 2).D (dD 2 g hg) 2
    have h3 := (h.D hg 3).D (dD 3 g hg) 3
    exact h2.add h3
  have hTc : ∀ a b, Differentiable ℂ (c1Comp T a b) := fun a b =>
    differentiable_pi.1 (differentiable_pi.1 hT a) b
  have hTH : ∀ a b, S_c_1_potential_homogeneous_v1.H (c1Comp T a b) 0 d := by
    intro a b w x
    show w ^ 0 * T (w • x) a b = w ^ d * T x a b
    rw [hTh w x, pow_zero, one_mul]
    rfl
  -- the Poisson series
  have hgj : ∀ j, S_c_1_potential_homogeneous_v1.H
      (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) 0 (d + 2) := by
    intro j
    apply S_c_1_potential_homogeneous_v1.H.iterI1
    have h0 : S_c_1_potential_homogeneous_v1.H (c1Slice (c1Comp T 0 0)) (0 + 2) (d + 2) :=
      (hTH 0 0).slice.lift 2
    have h1 := S_c_1_potential_homogeneous_v1.H.iter c1LapTan 2 (d + 2) (stepL (d + 2)) _ _
      (fun n => (itB _ (dS _ (hTc 0 0)) n).2.2) h0 j
    rwa [show 0 + 2 + 2 * j = 0 + (2 * j + 2) by ring] at h1
  have hfH : S_c_1_potential_homogeneous_v1.H (c1PoissonF ε T) 0 (d + 2) := by
    intro w x
    have hj : ∀ j : ℕ, (-1 : ℂ) ^ j *
        (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) (w • x) =
        w ^ (d + 2) * ((-1 : ℂ) ^ j *
          (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) x) := by
      intro j
      have h1 := hgj j w x
      rw [pow_zero, one_mul] at h1
      rw [h1]
      ring
    show w ^ 0 * (-2 * ε * ∑' j : ℕ, (-1 : ℂ) ^ j *
        (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) (w • x)) =
      w ^ (d + 2) * (-2 * ε * ∑' j : ℕ, (-1 : ℂ) ^ j *
        (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) x)
    rw [tsum_congr hj, tsum_mul_left]
    ring
  -- the data
  have hPA : ∀ a b, Differentiable ℂ (c1Comp (c1DataA ε T) a b) ∧
      S_c_1_potential_homogeneous_v1.H (c1Comp (c1DataA ε T) a b) 0 (d + 2) := by
    intro a b
    rw [S_c_1_potential_homogeneous_v1.A_cases]
    split_ifs
    · exact ⟨hf, hfH⟩
    · exact ⟨differentiable_const 0, S_c_1_potential_homogeneous_v1.H.zero _ _⟩
  have hB12 : Differentiable ℂ (c1DataB12 T) ∧
      S_c_1_potential_homogeneous_v1.H (c1DataB12 T) 0 (d + 1) := by
    refine ⟨(dI _ (dS _ (hTc 0 2))).const_mul 2, ?_⟩
    exact (((hTH 0 2).slice.lift 1).I1).const_mul 2
  have hB13 : Differentiable ℂ (c1DataB13 T) ∧
      S_c_1_potential_homogeneous_v1.H (c1DataB13 T) 0 (d + 1) := by
    refine ⟨(dI _ (dS _ (hTc 0 3))).const_mul 2, ?_⟩
    exact (((hTH 0 3).slice.lift 1).I1).const_mul 2
  have hB11 : Differentiable ℂ (c1DataB11 T) ∧
      S_c_1_potential_homogeneous_v1.H (c1DataB11 T) 0 (d + 1) := by
    refine ⟨dI _ ((((dS _ (hTc 0 1)).const_mul 2).fun_sub (dD 2 _ hB12.1)).fun_sub
      (dD 3 _ hB13.1)), ?_⟩
    have h1 : S_c_1_potential_homogeneous_v1.H (fun x => 2 * c1Slice (c1Comp T 0 1) x)
        (0 + 1) (d + 1) := ((hTH 0 1).slice.lift 1).const_mul 2
    exact ((h1.sub (hB12.2.D hB12.1 2)).sub (hB13.2.D hB13.1 3)).I1
  have hPB : ∀ a b, Differentiable ℂ (c1Comp (c1DataB ε T) a b) ∧
      S_c_1_potential_homogeneous_v1.H (c1Comp (c1DataB ε T) a b) 1 (d + 2) := by
    intro a b
    rw [S_c_1_potential_homogeneous_v1.B_cases]
    split_ifs
    · exact ⟨differentiable_const 0, S_c_1_potential_homogeneous_v1.H.zero _ _⟩
    · exact ⟨(dD b _ hf).const_mul _, (hfH.D hf b).const_mul _⟩
    · exact ⟨(dD a _ hf).const_mul _, (hfH.D hf a).const_mul _⟩
    · exact ⟨hB11.1, hB11.2.lift 1⟩
    · exact ⟨hB12.1, hB12.2.lift 1⟩
    · exact ⟨hB13.1, hB13.2.lift 1⟩
    · exact ⟨differentiable_const 0, S_c_1_potential_homogeneous_v1.H.zero _ _⟩
  apply S_c_1_potential_homogeneous_v1.hbar_hom
  · intro a b j
    have h1 := S_c_1_potential_homogeneous_v1.H.iter (c1WaveStep ε) 2 (d + 2) stepW _ _
      (fun n => (itB _ (hPA a b).1 n).2.1) (hPA a b).2 j
    rwa [zero_add] at h1
  · intro a b j
    have h1 := S_c_1_potential_homogeneous_v1.H.iter (c1WaveStep ε) 2 (d + 2) stepW _ _
      (fun n => (itB _ (hPB a b).1 n).2.1) (hPB a b).2 j
    rwa [add_comm] at h1
  · intro a b l j
    have h0 := S_c_1_potential_homogeneous_v1.H.iter (c1D 0) 1 d
      (fun g m hg h => h.D hg 0) _ _ (fun n => (itB _ (hTc a b) n).1 0) (hTH a b) l
    have h1 := S_c_1_potential_homogeneous_v1.H.iter (c1WaveStep ε) 2 (d + 2) stepW _ _
      (fun n => (itB _ (dS _ ((itB _ (hTc a b) l).1 0)) n).2.1) (h0.slice.lift 2) j
    rwa [show 0 + 1 * l + 2 + 2 * j = l + 2 * j + 2 by ring] at h1

theorem S_c_1_potential_homogeneous_v1 (h₁ : T_c_1_poisson_series) (h₂ : T_c_1_potential_solves)
    (h₃ : T_c_1_I1_calculus) (h₄ : T_c_1_iterate_bounds) : T_c_1_potential_homogeneous := by
  have hpois := h₁
  unfold T_c_1_poisson_series at hpois
  have hsol := h₂
  unfold T_c_1_potential_solves at hsol
  unfold T_c_1_potential_homogeneous
  intro ε hε d S hS hsym hcons hhom
  have hGd : Differentiable ℂ (c1Potential ε S) := by
    obtain ⟨c, C, hc, -, hG⟩ := hsol ε hε
    apply S_c_1_potential_homogeneous_v1.entire
    intro ρ hρ
    obtain ⟨M, hM⟩ := S_c_1_potential_homogeneous_v1.bdd S (ρ / c) hS.continuous.continuousOn
    have hsrc : IsC1Source ε (ρ / c) S :=
      ⟨hS.differentiableOn, fun x _ => hsym x (Set.mem_univ x),
        fun x _ => hcons x (Set.mem_univ x)⟩
    have h1 := (hG (ρ / c) M S (div_pos hρ hc) hsrc hM).1
    rwa [mul_div_cancel₀ ρ hc.ne'] at h1
  refine ⟨hGd, fun w x => ?_⟩
  have hT : Differentiable ℂ (c1TraceReverse ε S) := differentiableOn_univ.1
    (S_c_1_potential_homogeneous_v1.tr_diff ε S Set.univ hS.differentiableOn)
  have hTh : ∀ (w : ℂ) (x : C1Pt),
      c1TraceReverse ε S (w • x) = w ^ d • c1TraceReverse ε S x := fun w x =>
    S_c_1_potential_homogeneous_v1.tr_hom ε S d w x (hhom w x)
  have hf : Differentiable ℂ (c1PoissonF ε (c1TraceReverse ε S)) := by
    obtain ⟨c, C, hc, -, -, hP⟩ := hpois ε hε
    apply S_c_1_potential_homogeneous_v1.entire
    intro ρ hρ
    obtain ⟨M, hM⟩ := S_c_1_potential_homogeneous_v1.bdd (c1TraceReverse ε S) (ρ / c)
      hT.continuous.continuousOn
    have h1 := (hP (ρ / c) M _ (div_pos hρ hc) hT.differentiableOn hM).1
    rwa [mul_div_cancel₀ ρ hc.ne'] at h1
  unfold c1Potential
  exact S_c_1_potential_homogeneous_v1.tr_hom ε _ (d + 2) w x
    (S_c_1_potential_homogeneous_v1.hbar_hom_of h₃ h₄ ε d _ hT hTh hf w x)

end ProjectiveTwistorEinsteinGerms.Cards
