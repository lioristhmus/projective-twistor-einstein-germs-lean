module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_terms
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_constraint_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `k'' = z k + z' k'` on `U`. -/
def S_c_1_potential_linear_v1.Lin (z z' : ℂ) (U : Set C1Pt) (k'' k k' : C1Pt → ℂ) : Prop :=
  ∀ x ∈ U, k'' x = z * k x + z' * k' x

theorem S_c_1_potential_linear_v1.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_potential_linear_v1.D_lin2 (a : Fin 4) (x : C1Pt) (z z' : ℂ) (g h : C1Pt → ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x) :
    c1D a (fun y => z * g y + z' * h y) x = z * c1D a g x + z' * c1D a h x := by
  have hd : HasFDerivAt (fun y => z * g y + z' * h y)
      (z • fderiv ℂ g x + z' • fderiv ℂ h x) x :=
    (hg.hasFDerivAt.const_mul z).add (hh.hasFDerivAt.const_mul z')
  unfold c1D
  rw [hd.fderiv]
  rfl

theorem S_c_1_potential_linear_v1.D_lin3 (a : Fin 4) (x : C1Pt) (z z' : ℂ) (f g h : C1Pt → ℂ)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x) :
    c1D a (fun y => f y - (z * g y + z' * h y)) x = c1D a f x - (z * c1D a g x + z' * c1D a h x) := by
  have hd : HasFDerivAt (fun y => f y - (z * g y + z' * h y))
      (fderiv ℂ f x - (z • fderiv ℂ g x + z' • fderiv ℂ h x)) x :=
    hf.hasFDerivAt.sub ((hg.hasFDerivAt.const_mul z).add (hh.hasFDerivAt.const_mul z'))
  unfold c1D
  rw [hd.fderiv]
  rfl

theorem S_c_1_potential_linear_v1.Lin.mono {z z' : ℂ} {U V : Set C1Pt} {k'' k k' : C1Pt → ℂ}
    (h : S_c_1_potential_linear_v1.Lin z z' U k'' k k') (hVU : V ⊆ U) :
    S_c_1_potential_linear_v1.Lin z z' V k'' k k' := fun x hx => h x (hVU hx)

theorem S_c_1_potential_linear_v1.Lin.const_mul {z z' : ℂ} {U : Set C1Pt} {k'' k k' : C1Pt → ℂ}
    (h : S_c_1_potential_linear_v1.Lin z z' U k'' k k') (c : ℂ) :
    S_c_1_potential_linear_v1.Lin z z' U (fun x => c * k'' x) (fun x => c * k x)
      (fun x => c * k' x) := by
  intro x hx
  show c * k'' x = z * (c * k x) + z' * (c * k' x)
  rw [h x hx]
  ring

theorem S_c_1_potential_linear_v1.Lin.add {z z' : ℂ} {U : Set C1Pt} {k'' k k' l'' l l' : C1Pt → ℂ}
    (h : S_c_1_potential_linear_v1.Lin z z' U k'' k k')
    (h₂ : S_c_1_potential_linear_v1.Lin z z' U l'' l l') :
    S_c_1_potential_linear_v1.Lin z z' U (fun x => k'' x + l'' x) (fun x => k x + l x)
      (fun x => k' x + l' x) := by
  intro x hx
  show k'' x + l'' x = z * (k x + l x) + z' * (k' x + l' x)
  rw [h x hx, h₂ x hx]
  ring

theorem S_c_1_potential_linear_v1.Lin.sub {z z' : ℂ} {U : Set C1Pt} {k'' k k' l'' l l' : C1Pt → ℂ}
    (h : S_c_1_potential_linear_v1.Lin z z' U k'' k k')
    (h₂ : S_c_1_potential_linear_v1.Lin z z' U l'' l l') :
    S_c_1_potential_linear_v1.Lin z z' U (fun x => k'' x - l'' x) (fun x => k x - l x)
      (fun x => k' x - l' x) := by
  intro x hx
  show k'' x - l'' x = z * (k x - l x) + z' * (k' x - l' x)
  rw [h x hx, h₂ x hx]
  ring

theorem S_c_1_potential_linear_v1.Lin.D {z z' : ℂ} {U : Set C1Pt} {k'' k k' : C1Pt → ℂ}
    (h : S_c_1_potential_linear_v1.Lin z z' U k'' k k') (hU : IsOpen U)
    (hk : DifferentiableOn ℂ k U) (hk' : DifferentiableOn ℂ k' U) (a : Fin 4) :
    S_c_1_potential_linear_v1.Lin z z' U (c1D a k'') (c1D a k) (c1D a k') := by
  intro x hx
  rw [S_c_1_potential_linear_v1.D_congr a U hU x hx k'' (fun y => z * k y + z' * k' y) h]
  exact S_c_1_potential_linear_v1.D_lin2 a x z z' k k' (hk.differentiableAt (hU.mem_nhds hx))
    (hk'.differentiableAt (hU.mem_nhds hx))

theorem S_c_1_potential_linear_v1.memi (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) (i : Fin 4)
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

theorem S_c_1_potential_linear_v1.norm_le (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (w : ℂ) :
    ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg w) hs.2

theorem S_c_1_potential_linear_v1.Lin.I1 {z z' : ℂ} {ρ : ℝ} {k'' k k' : C1Pt → ℂ}
    (h : S_c_1_potential_linear_v1.Lin z z' (c1Polydisc ρ) k'' k k')
    (hk : ContinuousOn k (c1Polydisc ρ)) (hk' : ContinuousOn k' (c1Polydisc ρ)) :
    S_c_1_potential_linear_v1.Lin z z' (c1Polydisc ρ) (c1I1 k'') (c1I1 k) (c1I1 k') := by
  intro x hx
  have hmem : ∀ s ∈ Set.uIcc (0 : ℝ) 1, Function.update x 1 ((s : ℂ) * x 1) ∈ c1Polydisc ρ :=
    fun s hs => S_c_1_potential_linear_v1.memi ρ x hx 1 _
      (S_c_1_potential_linear_v1.norm_le s (by rwa [Set.uIcc_of_le zero_le_one] at hs) _)
  have hpath : Continuous (fun s : ℝ => Function.update x 1 ((s : ℂ) * x 1)) :=
    continuous_const.update 1 (Complex.continuous_ofReal.mul continuous_const)
  have hi : ∀ q : C1Pt → ℂ, ContinuousOn q (c1Polydisc ρ) →
      IntervalIntegrable (fun s : ℝ => x 1 * q (Function.update x 1 ((s : ℂ) * x 1)))
        MeasureTheory.volume 0 1 := fun q hq =>
    (continuousOn_const.mul (hq.comp hpath.continuousOn hmem)).intervalIntegrable
  have hcongr : Set.EqOn (fun s : ℝ => x 1 * k'' (Function.update x 1 ((s : ℂ) * x 1)))
      (fun s : ℝ => z * (x 1 * k (Function.update x 1 ((s : ℂ) * x 1))) +
        z' * (x 1 * k' (Function.update x 1 ((s : ℂ) * x 1)))) (Set.uIcc 0 1) := by
    intro s hs
    show x 1 * k'' (Function.update x 1 ((s : ℂ) * x 1)) =
      z * (x 1 * k (Function.update x 1 ((s : ℂ) * x 1))) +
        z' * (x 1 * k' (Function.update x 1 ((s : ℂ) * x 1)))
    rw [h _ (hmem s hs)]
    ring
  show (∫ s in (0 : ℝ)..1, x 1 * k'' (Function.update x 1 ((s : ℂ) * x 1))) =
    z * (∫ s in (0 : ℝ)..1, x 1 * k (Function.update x 1 ((s : ℂ) * x 1))) +
      z' * (∫ s in (0 : ℝ)..1, x 1 * k' (Function.update x 1 ((s : ℂ) * x 1)))
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add ((hi k hk).const_mul z) ((hi k' hk').const_mul z'),
    intervalIntegral.integral_const_mul z, intervalIntegral.integral_const_mul z']

theorem S_c_1_potential_linear_v1.at_mem (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) :
    c1AtTime 0 x ∈ c1Polydisc ρ :=
  S_c_1_potential_linear_v1.memi ρ x hx 0 0 (by simp)

theorem S_c_1_potential_linear_v1.slice_diff {ρ : ℝ} {g : C1Pt → ℂ}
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
  exact hg.comp hat.differentiableOn fun x hx => S_c_1_potential_linear_v1.at_mem ρ x hx

theorem S_c_1_potential_linear_v1.B_cases (ε : ℂ) (T : C1Field) (a b : Fin 4) :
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

/-- Linearity of the initial data `A`, `B` in `T` on `D_ρ`, `ρ ≤ R/16`. -/
theorem S_c_1_potential_linear_v1.data_lin (hI : T_c_1_I1_calculus) (hpt : T_c_1_poisson_terms)
    (hpb : T_c_1_poisson_bounds) (hpc : T_c_1_partial_calculus) (ε z z' : ℂ) (R ρ M M' : ℝ)
    (hR : 0 < R) (hρ : ρ ≤ R / 16) (T T' T'' : C1Field)
    (hTd : DifferentiableOn ℂ T (c1Polydisc R)) (hTd' : DifferentiableOn ℂ T' (c1Polydisc R))
    (hM : ∀ x ∈ c1Polydisc R, ‖T x‖ ≤ M) (hM' : ∀ x ∈ c1Polydisc R, ‖T' x‖ ≤ M')
    (hlin : ∀ x a b, T'' x a b = z * T x a b + z' * T' x a b)
    (hf : DifferentiableOn ℂ (c1PoissonF ε T) (c1Polydisc ρ))
    (hf' : DifferentiableOn ℂ (c1PoissonF ε T') (c1Polydisc ρ)) :
    (∀ a b, S_c_1_potential_linear_v1.Lin z z' (c1Polydisc ρ) (c1Comp (c1DataA ε T'') a b)
      (c1Comp (c1DataA ε T) a b) (c1Comp (c1DataA ε T') a b)) ∧
    (∀ a b, S_c_1_potential_linear_v1.Lin z z' (c1Polydisc ρ) (c1Comp (c1DataB ε T'') a b)
      (c1Comp (c1DataB ε T) a b) (c1Comp (c1DataB ε T') a b)) := by
  have hI' := hI
  unfold T_c_1_I1_calculus at hI'
  have hpt' := hpt
  unfold T_c_1_poisson_terms at hpt'
  have hpb' := hpb
  unfold T_c_1_poisson_bounds at hpb'
  have hpc' := hpc
  unfold T_c_1_partial_calculus at hpc'
  have hO : IsOpen (c1Polydisc R) := Metric.isOpen_ball
  have hρR : c1Polydisc ρ ⊆ c1Polydisc R := Metric.ball_subset_ball (by linarith)
  have hρ16 : c1Polydisc ρ ⊆ c1Polydisc (R / 16) := Metric.ball_subset_ball hρ
  have hTc : ∀ (U : C1Field), DifferentiableOn ℂ U (c1Polydisc R) → ∀ a b,
      DifferentiableOn ℂ (c1Comp U a b) (c1Polydisc R) := fun U hU a b =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hU a) b
  have hsl : ∀ a b, S_c_1_potential_linear_v1.Lin z z' (c1Polydisc R) (c1Slice (c1Comp T'' a b))
      (c1Slice (c1Comp T a b)) (c1Slice (c1Comp T' a b)) := fun a b x _ => hlin _ a b
  have hcomp : ∀ (U : C1Field), (∀ x ∈ c1Polydisc R, ‖U x‖ ≤ M) →
      ∀ x ∈ c1Polydisc R, ‖c1Slice (c1Comp U 0 0) x‖ ≤ M := by
    intro U hU x hx
    exact ((norm_le_pi_norm (U (c1AtTime 0 x) 0) 0).trans (norm_le_pi_norm (U (c1AtTime 0 x)) 0)).trans
      (hU _ (S_c_1_potential_linear_v1.at_mem R x hx))
  have hcomp' : ∀ x ∈ c1Polydisc R, ‖c1Slice (c1Comp T' 0 0) x‖ ≤ M' := by
    intro x hx
    exact ((norm_le_pi_norm (T' (c1AtTime 0 x) 0) 0).trans (norm_le_pi_norm (T' (c1AtTime 0 x)) 0)).trans
      (hM' _ (S_c_1_potential_linear_v1.at_mem R x hx))
  set g := c1Slice (c1Comp T 0 0) with hg
  set g' := c1Slice (c1Comp T' 0 0) with hg'
  have hgd : DifferentiableOn ℂ g (c1Polydisc R) := S_c_1_potential_linear_v1.slice_diff (hTc T hTd 0 0)
  have hgd' : DifferentiableOn ℂ g' (c1Polydisc R) :=
    S_c_1_potential_linear_v1.slice_diff (hTc T' hTd' 0 0)
  -- the terms of the Poisson series are linear
  have hLt : ∀ j, S_c_1_potential_linear_v1.Lin z z' (c1Polydisc R)
      (c1LapTan^[j] (c1Slice (c1Comp T'' 0 0))) (c1LapTan^[j] g) (c1LapTan^[j] g') := by
    intro j
    induction j with
    | zero => exact hsl 0 0
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h0 := ((hpt' R g hgd).1 0 j)
      have h0' := ((hpt' R g' hgd').1 0 j)
      have hd2 := (hpc' _ _ hO h0).1 2
      have hd2' := (hpc' _ _ hO h0').1 2
      have hd3 := (hpc' _ _ hO h0).1 3
      have hd3' := (hpc' _ _ hO h0').1 3
      exact ((ih.D hO h0 h0' 2).D hO hd2 hd2' 2).add ((ih.D hO h0 h0' 3).D hO hd3 hd3' 3)
  have hLn : ∀ j n, S_c_1_potential_linear_v1.Lin z z' (c1Polydisc R)
      (c1I1^[n] (c1LapTan^[j] (c1Slice (c1Comp T'' 0 0))))
      (c1I1^[n] (c1LapTan^[j] g)) (c1I1^[n] (c1LapTan^[j] g')) := by
    intro j n
    induction n with
    | zero => exact hLt j
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.I1 ((hpt' R g hgd).1 n j).continuousOn ((hpt' R g' hgd').1 n j).continuousOn
  -- summability of the Poisson series
  have hsum : ∀ (h : C1Pt → ℂ) (N : ℝ), DifferentiableOn ℂ h (c1Polydisc R) →
      (∀ x ∈ c1Polydisc R, ‖h x‖ ≤ N) → ∀ x ∈ c1Polydisc ρ,
        Summable (fun j : ℕ => (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] h)) x) := by
    intro h N hh hN x hx
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (4 * N * (R / 16) ^ 2)) fun j => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (hpb' R N h hR hh hN j x (hρ16 hx)).2
  have hfl : S_c_1_potential_linear_v1.Lin z z' (c1Polydisc ρ) (c1PoissonF ε T'')
      (c1PoissonF ε T) (c1PoissonF ε T') := by
    intro x hx
    have hs := hsum g M hgd (hcomp T hM) x hx
    have hs' := hsum g' M' hgd' hcomp' x hx
    have hterm : ∀ j : ℕ, (-1 : ℂ) ^ j *
        (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T'' 0 0)))) x =
        z * ((-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) x) +
          z' * ((-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g')) x) := by
      intro j
      rw [hLn j (2 * j + 2) x (hρR hx)]
      ring
    show -2 * ε * ∑' j : ℕ, (-1 : ℂ) ^ j *
        (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T'' 0 0)))) x =
      z * (-2 * ε * ∑' j : ℕ, (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g)) x) +
        z' * (-2 * ε * ∑' j : ℕ, (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] g')) x)
    rw [tsum_congr hterm, (hs.mul_left z).tsum_add (hs'.mul_left z'), tsum_mul_left,
      tsum_mul_left]
    ring
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · intro x hx
    show c1DataA ε T'' x a b = z * c1DataA ε T x a b + z' * c1DataA ε T' x a b
    simp only [c1DataA]
    split_ifs
    · exact hfl x hx
    · ring
  · have hB12 : DifferentiableOn ℂ (c1DataB12 T) (c1Polydisc R) ∧
        DifferentiableOn ℂ (c1DataB12 T') (c1Polydisc R) ∧
        S_c_1_potential_linear_v1.Lin z z' (c1Polydisc R) (c1DataB12 T'') (c1DataB12 T)
          (c1DataB12 T') :=
      ⟨(hI' R _ (S_c_1_potential_linear_v1.slice_diff (hTc T hTd 0 2))).1.const_mul 2,
        (hI' R _ (S_c_1_potential_linear_v1.slice_diff (hTc T' hTd' 0 2))).1.const_mul 2,
        ((hsl 0 2).I1 (S_c_1_potential_linear_v1.slice_diff (hTc T hTd 0 2)).continuousOn
          (S_c_1_potential_linear_v1.slice_diff (hTc T' hTd' 0 2)).continuousOn).const_mul 2⟩
    have hB13 : DifferentiableOn ℂ (c1DataB13 T) (c1Polydisc R) ∧
        DifferentiableOn ℂ (c1DataB13 T') (c1Polydisc R) ∧
        S_c_1_potential_linear_v1.Lin z z' (c1Polydisc R) (c1DataB13 T'') (c1DataB13 T)
          (c1DataB13 T') :=
      ⟨(hI' R _ (S_c_1_potential_linear_v1.slice_diff (hTc T hTd 0 3))).1.const_mul 2,
        (hI' R _ (S_c_1_potential_linear_v1.slice_diff (hTc T' hTd' 0 3))).1.const_mul 2,
        ((hsl 0 3).I1 (S_c_1_potential_linear_v1.slice_diff (hTc T hTd 0 3)).continuousOn
          (S_c_1_potential_linear_v1.slice_diff (hTc T' hTd' 0 3)).continuousOn).const_mul 2⟩
    have hin : ∀ U : C1Field, DifferentiableOn ℂ U (c1Polydisc R) →
        DifferentiableOn ℂ (c1DataB12 U) (c1Polydisc R) →
        DifferentiableOn ℂ (c1DataB13 U) (c1Polydisc R) →
        ContinuousOn (fun x => 2 * c1Slice (c1Comp U 0 1) x - c1D 2 (c1DataB12 U) x
          - c1D 3 (c1DataB13 U) x) (c1Polydisc R) := by
      intro U hU h12 h13
      exact ((((S_c_1_potential_linear_v1.slice_diff (hTc U hU 0 1)).const_mul 2).fun_sub
        ((hpc' _ _ hO h12).1 2)).fun_sub ((hpc' _ _ hO h13).1 3)).continuousOn
    have hB11 : S_c_1_potential_linear_v1.Lin z z' (c1Polydisc R) (c1DataB11 T'') (c1DataB11 T)
        (c1DataB11 T') :=
      ((((hsl 0 1).const_mul 2).sub (hB12.2.2.D hO hB12.1 hB12.2.1 2)).sub
        (hB13.2.2.D hO hB13.1 hB13.2.1 3)).I1 (hin T hTd hB12.1 hB13.1)
        (hin T' hTd' hB12.2.1 hB13.2.1)
    have hO' : IsOpen (c1Polydisc ρ) := Metric.isOpen_ball
    rw [S_c_1_potential_linear_v1.B_cases, S_c_1_potential_linear_v1.B_cases,
      S_c_1_potential_linear_v1.B_cases]
    split_ifs
    · intro x _
      simp
    · exact (hfl.D hO' hf hf' b).const_mul (-ε)
    · exact (hfl.D hO' hf hf' a).const_mul (-ε)
    · exact hB11.mono hρR
    · exact hB12.2.2.mono hρR
    · exact hB13.2.2.mono hρR
    · intro x _
      simp

theorem S_c_1_potential_linear_v1.box_lin3 (hpc : T_c_1_partial_calculus) (ε z z' : ℂ)
    (U : Set C1Pt) (hU : IsOpen U) (f g h : C1Pt → ℂ) (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) (hh : DifferentiableOn ℂ h U) (x : C1Pt) (hx : x ∈ U) :
    c1Box ε (fun y => f y - (z * g y + z' * h y)) x =
      c1Box ε f x - (z * c1Box ε g x + z' * c1Box ε h x) := by
  have hpc' := hpc
  unfold T_c_1_partial_calculus at hpc'
  have hdd : ∀ a : Fin 4, c1D a (c1D a (fun y => f y - (z * g y + z' * h y))) x =
      c1D a (c1D a f) x - (z * c1D a (c1D a g) x + z' * c1D a (c1D a h) x) := by
    intro a
    rw [S_c_1_potential_linear_v1.D_congr a U hU x hx _
      (fun y => c1D a f y - (z * c1D a g y + z' * c1D a h y)) fun y hy =>
        S_c_1_potential_linear_v1.D_lin3 a y z z' f g h (hf.differentiableAt (hU.mem_nhds hy))
          (hg.differentiableAt (hU.mem_nhds hy)) (hh.differentiableAt (hU.mem_nhds hy))]
    exact S_c_1_potential_linear_v1.D_lin3 a x z z' _ _ _
      (((hpc' U f hU hf).1 a).differentiableAt (hU.mem_nhds hx))
      (((hpc' U g hU hg).1 a).differentiableAt (hU.mem_nhds hx))
      (((hpc' U h hU hh).1 a).differentiableAt (hU.mem_nhds hx))
  show ∑ a, c1EtaInv ε a * c1D a (c1D a (fun y => f y - (z * g y + z' * h y))) x =
    ∑ a, c1EtaInv ε a * c1D a (c1D a f) x -
      (z * ∑ a, c1EtaInv ε a * c1D a (c1D a g) x + z' * ∑ a, c1EtaInv ε a * c1D a (c1D a h) x)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hdd a]
  ring

/-- Linearity of `h̄` from the wave equation, the initial values and uniqueness. -/
theorem S_c_1_potential_linear_v1.hbar_lin (hpc : T_c_1_partial_calculus)
    (hun : T_c_1_wave_uniqueness) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (ρ : ℝ) (hρ : 0 < ρ)
    (z z' : ℂ) (T T' T'' : C1Field)
    (hlin : ∀ x a b, T'' x a b = z * T x a b + z' * T' x a b)
    (hW : ∀ U : C1Field, U = T ∨ U = T' ∨ U = T'' →
      DifferentiableOn ℂ (c1HBar ε U) (c1Polydisc ρ) ∧
      (∀ x ∈ c1Polydisc ρ, ∀ a b, c1Box ε (c1Comp (c1HBar ε U) a b) x = -2 * U x a b) ∧
      (∀ x ∈ c1Polydisc ρ, x 0 = 0 → c1HBar ε U x = c1DataA ε U x ∧
        ∀ a b, c1D 0 (c1Comp (c1HBar ε U) a b) x = c1DataB ε U x a b))
    (hA : ∀ a b, S_c_1_potential_linear_v1.Lin z z' (c1Polydisc ρ) (c1Comp (c1DataA ε T'') a b)
      (c1Comp (c1DataA ε T) a b) (c1Comp (c1DataA ε T') a b))
    (hB : ∀ a b, S_c_1_potential_linear_v1.Lin z z' (c1Polydisc ρ) (c1Comp (c1DataB ε T'') a b)
      (c1Comp (c1DataB ε T) a b) (c1Comp (c1DataB ε T') a b)) :
    ∀ x ∈ c1Polydisc ρ, c1HBar ε T'' x = z • c1HBar ε T x + z' • c1HBar ε T' x := by
  have hun' := hun
  unfold T_c_1_wave_uniqueness at hun'
  have hO : IsOpen (c1Polydisc ρ) := Metric.isOpen_ball
  obtain ⟨hd, hbox, hini⟩ := hW T (Or.inl rfl)
  obtain ⟨hd', hbox', hini'⟩ := hW T' (Or.inr (Or.inl rfl))
  obtain ⟨hd'', hbox'', hini''⟩ := hW T'' (Or.inr (Or.inr rfl))
  intro x hx
  funext a b
  have hc : ∀ U : C1Field, DifferentiableOn ℂ (c1HBar ε U) (c1Polydisc ρ) →
      DifferentiableOn ℂ (c1Comp (c1HBar ε U) a b) (c1Polydisc ρ) := fun U hU =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hU a) b
  have hu := hun' ε hε ρ (fun y => c1Comp (c1HBar ε T'') a b y -
      (z * c1Comp (c1HBar ε T) a b y + z' * c1Comp (c1HBar ε T') a b y)) hρ
    ((hc T'' hd'').fun_sub (((hc T hd).const_mul z).fun_add ((hc T' hd').const_mul z')))
    (fun y hy => by
      rw [S_c_1_potential_linear_v1.box_lin3 hpc ε z z' _ hO _ _ _ (hc T'' hd'') (hc T hd)
        (hc T' hd') y hy, hbox'' y hy a b, hbox y hy a b, hbox' y hy a b, hlin y a b]
      ring)
    (fun y hy hy0 => by
      refine ⟨?_, ?_⟩
      · show c1HBar ε T'' y a b - (z * c1HBar ε T y a b + z' * c1HBar ε T' y a b) = 0
        rw [(hini'' y hy hy0).1, (hini y hy hy0).1, (hini' y hy hy0).1]
        have := hA a b y hy
        simp only [c1Comp] at this
        rw [this]
        ring
      · rw [S_c_1_potential_linear_v1.D_lin3 0 y z z' _ _ _
          ((hc T'' hd'').differentiableAt (hO.mem_nhds hy))
          ((hc T hd).differentiableAt (hO.mem_nhds hy))
          ((hc T' hd').differentiableAt (hO.mem_nhds hy)),
          (hini'' y hy hy0).2 a b, (hini y hy hy0).2 a b, (hini' y hy hy0).2 a b]
        have := hB a b y hy
        simp only [c1Comp] at this
        rw [this]
        ring)
    x hx
  simp only [c1Comp] at hu
  show c1HBar ε T'' x a b = z * c1HBar ε T x a b + z' * c1HBar ε T' x a b
  linear_combination hu

theorem S_c_1_potential_linear_v1.trace_lin (ε z z' : ℂ) (X Y : C1Tensor) :
    c1Trace ε (z • X + z' • Y) = z * c1Trace ε X + z' * c1Trace ε Y := by
  unfold c1Trace
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem S_c_1_potential_linear_v1.tr_lin (ε z z' : ℂ) (h h' h'' : C1Field) (x : C1Pt)
    (hx : h'' x = z • h x + z' • h' x) :
    c1TraceReverse ε h'' x = z • c1TraceReverse ε h x + z' • c1TraceReverse ε h' x := by
  funext a b
  simp only [c1TraceReverse, hx, S_c_1_potential_linear_v1.trace_lin, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem S_c_1_potential_linear_v1.tr_diff (ε : ℂ) (h : C1Field) (U : Set C1Pt)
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

theorem S_c_1_potential_linear_v1.eta_symm (ε : ℂ) (a b : Fin 4) :
    c1EtaTensor ε a b = c1EtaTensor ε b a := by
  by_cases h : a = b
  · subst h
    rfl
  · simp [c1EtaTensor, h, Ne.symm h]

theorem S_c_1_potential_linear_v1.tr_symm (ε : ℂ) (h : C1Field) (U : Set C1Pt)
    (hs : IsC1Symmetric h U) : IsC1Symmetric (c1TraceReverse ε h) U := by
  intro x hx a b
  simp only [c1TraceReverse]
  rw [hs x hx a b, S_c_1_potential_linear_v1.eta_symm ε a b]

theorem S_c_1_potential_linear_v1.bdd (U : C1Field) (R : ℝ) (hR : 0 < R)
    (hU : DifferentiableOn ℂ U (c1Polydisc R)) :
    ∃ M : ℝ, ∀ x ∈ c1Polydisc (R / 2), ‖U x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : C1Pt) (R / 2)).exists_bound_of_continuousOn
    (hU.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
  exact ⟨M, fun x hx => hM x (Metric.ball_subset_closedBall hx)⟩

theorem S_c_1_potential_linear_v1 (h₁ : T_c_1_poisson_series) (h₂ : T_c_1_poisson_bounds)
    (h₃ : T_c_1_poisson_terms) (h₄ : T_c_1_constraint_data) (h₅ : T_c_1_wave_series)
    (h₆ : T_c_1_wave_uniqueness) (h₇ : T_c_1_partial_calculus) (h₈ : T_c_1_I1_calculus) :
    T_c_1_potential_linear := by
  have hP := h₁
  unfold T_c_1_poisson_series at hP
  have hCD := h₄
  unfold T_c_1_constraint_data at hCD
  have hWS := h₅
  unfold T_c_1_wave_series at hWS
  unfold T_c_1_potential_linear
  intro ε hε
  obtain ⟨cp, _Cp, hcp, _hcp1, _hCp, hPε⟩ := hP ε hε
  obtain ⟨cd, Cd, hcd, hcd1, _hCd, hCDε⟩ := hCD ε hε
  obtain ⟨cw, _Cw, hcw, hcw1, _hCw, hWε⟩ := hWS ε hε
  set c0 : ℝ := min (min cp (1 / 16)) cd with hc0
  have hc0p : 0 < c0 := lt_min (lt_min hcp (by norm_num)) hcd
  refine ⟨cw * c0 / 2, by positivity, ?_⟩
  intro R S S' z z' hR hS hS' x hx
  obtain ⟨hSd, hSs, -⟩ := hS
  obtain ⟨hSd', hSs', -⟩ := hS'
  have hS''d : DifferentiableOn ℂ (z • S + z' • S') (c1Polydisc R) :=
    (hSd.const_smul z).add (hSd'.const_smul z')
  have hS''s : IsC1Symmetric (z • S + z' • S') (c1Polydisc R) := by
    intro y hy a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hSs y hy a b, hSs' y hy a b]
  have hlin : ∀ y a b, c1TraceReverse ε (z • S + z' • S') y a b =
      z * c1TraceReverse ε S y a b + z' * c1TraceReverse ε S' y a b := fun y a b =>
    congrFun (congrFun (S_c_1_potential_linear_v1.tr_lin ε z z' S S' _ y rfl) a) b
  set R' : ℝ := R / 2 with hR'
  have hR'p : 0 < R' := by positivity
  set ρ : ℝ := c0 * R' with hρ
  have hρp : 0 < ρ := by positivity
  have hρR' : ρ ≤ R' := by
    have : c0 ≤ 1 := (min_le_right _ _).trans hcd1
    nlinarith
  have hsub : c1Polydisc ρ ⊆ c1Polydisc R' := Metric.ball_subset_ball hρR'
  have hsubR : c1Polydisc R' ⊆ c1Polydisc R := Metric.ball_subset_ball (by linarith)
  -- data for each of the three sources
  have hT : ∀ U : C1Field, DifferentiableOn ℂ U (c1Polydisc R) → IsC1Symmetric U (c1Polydisc R) →
      DifferentiableOn ℂ (c1TraceReverse ε U) (c1Polydisc R) ∧
      (∃ M : ℝ, ∀ y ∈ c1Polydisc R', ‖c1TraceReverse ε U y‖ ≤ M) ∧
      DifferentiableOn ℂ (c1PoissonF ε (c1TraceReverse ε U)) (c1Polydisc ρ) ∧
      DifferentiableOn ℂ (c1HBar ε (c1TraceReverse ε U)) (c1Polydisc (cw * ρ)) ∧
      (∀ y ∈ c1Polydisc (cw * ρ), ∀ a b, c1Box ε (c1Comp (c1HBar ε (c1TraceReverse ε U)) a b) y =
        -2 * c1TraceReverse ε U y a b) ∧
      (∀ y ∈ c1Polydisc (cw * ρ), y 0 = 0 →
        c1HBar ε (c1TraceReverse ε U) y = c1DataA ε (c1TraceReverse ε U) y ∧
        ∀ a b, c1D 0 (c1Comp (c1HBar ε (c1TraceReverse ε U)) a b) y =
          c1DataB ε (c1TraceReverse ε U) y a b) := by
    intro U hUd hUs
    have hTd := S_c_1_potential_linear_v1.tr_diff ε U _ hUd
    obtain ⟨M, hM⟩ := S_c_1_potential_linear_v1.bdd _ R hR hTd
    have hTd' := hTd.mono hsubR
    have hf := (hPε R' M _ hR'p hTd' hM).1
    obtain ⟨hAd, hBd, hAb, hBb, -, -⟩ := hCDε R' M _ hR'p hTd' hM
    have hρcp : c1Polydisc ρ ⊆ c1Polydisc (cp * R') :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (min_le_left _ _)) hR'p.le)
    have hρcd : c1Polydisc ρ ⊆ c1Polydisc (cd * R') :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) hR'p.le)
    obtain ⟨hHd, -, hbox, -, hini⟩ := hWε ρ M (Cd * R' ^ 2 * M) (Cd * R' * M) _ hρp
      (hTd'.mono hsub) (fun y hy => S_c_1_potential_linear_v1.tr_symm ε U _ hUs y (hsubR (hsub hy)))
      (hAd.mono hρcd) (hBd.mono hρcd) (fun y hy => hM y (hsub hy))
      (fun y hy => hAb y (hρcd hy)) (fun y hy => hBb y (hρcd hy))
    exact ⟨hTd, ⟨M, hM⟩, hf.mono hρcp, hHd, hbox, hini⟩
  obtain ⟨hTd, ⟨M, hM⟩, hf, hHd, hbox, hini⟩ := hT S hSd hSs
  obtain ⟨hTd', ⟨M', hM'⟩, hf', hHd', hbox', hini'⟩ := hT S' hSd' hSs'
  obtain ⟨-, -, -, hHd'', hbox'', hini''⟩ := hT _ hS''d hS''s
  have hρ16 : ρ ≤ R' / 16 := by
    have : c0 ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
    nlinarith
  obtain ⟨hAl, hBl⟩ := S_c_1_potential_linear_v1.data_lin h₈ h₃ h₂ h₇ ε z z' R' ρ M M' hR'p hρ16
    _ _ _ (hTd.mono hsubR) (hTd'.mono hsubR) hM hM' hlin hf hf'
  have hcwρ : c1Polydisc (cw * ρ) ⊆ c1Polydisc ρ :=
    Metric.ball_subset_ball (mul_le_of_le_one_left hρp.le hcw1)
  have hH := S_c_1_potential_linear_v1.hbar_lin h₇ h₆ ε hε (cw * ρ) (by positivity) z z'
    (c1TraceReverse ε S) (c1TraceReverse ε S') (c1TraceReverse ε (z • S + z' • S')) hlin
    (fun U hU => by
      rcases hU with rfl | rfl | rfl
      · exact ⟨hHd, hbox, hini⟩
      · exact ⟨hHd', hbox', hini'⟩
      · exact ⟨hHd'', hbox'', hini''⟩)
    (fun a b => (hAl a b).mono hcwρ) (fun a b => (hBl a b).mono hcwρ)
  have hx' : x ∈ c1Polydisc (cw * ρ) := by
    rw [show cw * ρ = cw * c0 / 2 * R by rw [hρ, hR']; ring]
    exact hx
  unfold c1Potential
  exact S_c_1_potential_linear_v1.tr_lin ε z z' _ _ _ x (hH x hx')

end ProjectiveTwistorEinsteinGerms.Cards
