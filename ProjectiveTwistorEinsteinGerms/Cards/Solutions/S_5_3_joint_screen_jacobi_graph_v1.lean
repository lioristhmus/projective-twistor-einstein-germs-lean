module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_joint_screen_jacobi_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Set Filter
open scoped Topology

abbrev S_5_3_joint_screen_jacobi_graph_v1.Mat := Matrix (Fin 2) (Fin 2) ℂ

abbrev S_5_3_joint_screen_jacobi_graph_v1.Six := Matrix (Fin 6) (Fin 6) ℂ

def S_5_3_joint_screen_jacobi_graph_v1.pos (i : Fin 2) : Fin 6 := ⟨i.val,by omega⟩

def S_5_3_joint_screen_jacobi_graph_v1.vel (i : Fin 2) : Fin 6 := ⟨i.val+2,by omega⟩

def S_5_3_joint_screen_jacobi_graph_v1.odeA (R : Mat) : Six :=
  !![0,0,-1,0,0,0; 0,0,0,-1,0,0; R 0 0,R 0 1,0,0,0,0; R 1 0,R 1 1,0,0,0,0;
     0,0,0,0,0,0; 0,0,0,0,0,0]

theorem S_5_3_joint_screen_jacobi_graph_v1.posMul (R : Mat) (L : Six) (i : Fin 2) (j : Fin 6) :
    -((odeA R * L) (pos i) j) = L (vel i) j := by
  fin_cases i <;> simp [odeA,pos,vel,Matrix.mul_apply,Fin.sum_univ_succ]

theorem S_5_3_joint_screen_jacobi_graph_v1.velMul (R : Mat) (L : Six) (i : Fin 2) (j : Fin 6) :
    -((odeA R * L) (vel i) j) = -(∑ a : Fin 2, R i a * L (pos a) j) := by
  fin_cases i <;> simp [odeA,pos,vel,Matrix.mul_apply,Fin.sum_univ_succ]

theorem S_5_3_joint_screen_jacobi_graph_v1.main
    (star : T_holo_linear_ode_star)
    (osgood : T_holo_osgood)    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : Set E) (oa : IsOpen A) (T : ℝ) (posT : 0 < T)
    (R : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (tidal : ∀ i j, DifferentiableOn ℂ (fun p => R p i j) (A ×ˢ ball (0:ℂ) T)) :
    ∃ Y V Z W : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ p ∈ A, IsNormalizedScreenJacobiPair T (fun t => R (p,t))
        (fun t => Y (p,t)) (fun t => V (p,t)) (fun t => Z (p,t)) (fun t => W (p,t))) ∧
      (∀ p ∈ A ×ˢ ball (0:ℂ) T, ∀ i j, AnalyticAt ℂ (fun u => Y u i j) p ∧
        AnalyticAt ℂ (fun u => V u i j) p ∧ AnalyticAt ℂ (fun u => Z u i j) p ∧
        AnalyticAt ℂ (fun u => W u i j) p) ∧
      ∀ K : Set E, IsCompact K → K ⊆ A → ∃ B : Set E, ∃ δ : ℝ,
        IsOpen B ∧ K ⊆ B ∧ B ⊆ A ∧ 0 < δ ∧ δ ≤ T ∧
        ∀ p ∈ B ×ˢ ball (0:ℂ) δ, (Y p).det ≠ 0 ∧
          ∀ i j, AnalyticAt ℂ (fun u => ((Y u)⁻¹ * Z u) i j) p := by
  let Ω := A ×ˢ ball (0:ℂ) T
  have op : IsOpen Ω := oa.prod isOpen_ball
  have radial : ∀ p ∈ Ω, ∀ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 → (p.1,(s:ℂ)*p.2) ∈ Ω := by
    intro p hp s hs
    refine ⟨hp.1,mem_ball_zero_iff.mpr ?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt (by simpa using mem_ball_zero_iff.mp hp.2)
  have ha (l m : Fin 6) : DifferentiableOn ℂ (fun p => odeA (R p) l m) Ω := by
    fin_cases l <;> fin_cases m <;> first | exact differentiableOn_const _ | exact tidal _ _
  obtain ⟨L,lh,zero,der⟩ := star E Ω (fun p => odeA (R p)) op radial ha
  let block := fun (f h : Fin 2 → Fin 6) (q : E × ℂ) => Matrix.of fun i j => L q (f i) (h j)
  let Y := block pos pos
  let Z := block pos vel
  have regular (q : E × ℂ) (hq : q ∈ Ω) (i j : Fin 6) :
      AnalyticAt ℂ (fun u => L u i j) q := osgood (E × ℂ) Ω _ op (lh i j) q hq
  have pairs (p : E) (hp : p ∈ A) : IsNormalizedScreenJacobiPair T (fun t => R (p,t))
      (fun t => Y (p,t)) (fun t => block vel pos (p,t)) (fun t => Z (p,t)) (fun t => block vel vel (p,t)) := by
    have hQ : L (p,0) = 1 := zero (p,0) ⟨hp,mem_ball_self posT⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try (ext i j; fin_cases i <;> fin_cases j <;> simp [Y,Z,block,hQ,pos,vel])
    intro t ht i j
    have entry (i j : Fin 6) : HasDerivAt (fun s => L (p,s) i j) (-((odeA (R (p,t)) * L (p,t)) i j)) t := by
      have h := hasDerivAt_pi.mp (der (p,t) ⟨hp,mem_ball_zero_iff.mpr ht⟩ (Pi.single j 1)) i
      simpa only [Matrix.mulVec_single_one,Matrix.col_apply,Pi.neg_apply] using h
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Y,block,Matrix.of_apply,posMul] using entry (pos i) (pos j)
    · have h := entry (vel i) (pos j)
      rw [velMul] at h
      simpa only [Y,block,Matrix.of_apply,Matrix.mul_apply] using h
    · simpa only [Z,block,Matrix.of_apply,posMul] using entry (pos i) (vel j)
    · have h := entry (vel i) (vel j)
      rw [velMul] at h
      simpa only [Z,block,Matrix.of_apply,Matrix.mul_apply] using h
  refine ⟨Y,block vel pos,Z,block vel vel,pairs,fun p hp i j =>
    ⟨regular p hp _ _,regular p hp _ _,regular p hp _ _,regular p hp _ _⟩,?_⟩
  intro K compact within
  let U := {q : E × ℂ | q ∈ Ω ∧ (Y q).det ≠ 0}
  have cover : K ×ˢ ({0} : Set ℂ) ⊆ interior U := by
    rintro ⟨p,t⟩ ⟨hp,rt⟩
    have ht : t = 0 := rt
    subst t
    have mem : (p,(0:ℂ)) ∈ Ω := ⟨within hp,mem_ball_self posT⟩
    have initial : Y (p,0) = 1 := (pairs p (within hp)).1
    have nd : (Y (p,0)).det ≠ 0 := by rw [initial,Matrix.det_one]; exact one_ne_zero
    have cont : ContinuousAt (fun u => (Y u).det) (p,(0:ℂ)) :=
      (AnalyticMatrixInverse.analyticAt_det Y (fun i j => regular _ mem (pos i) (pos j))).continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [op.mem_nhds mem,cont.eventually_ne nd] with v hv nonzero
    exact ⟨hv,nonzero⟩
  obtain ⟨B,D,bop,dop,bin,din,sub⟩ := generalized_tube_lemma compact isCompact_singleton isOpen_interior cover
  obtain ⟨r,hr,rD⟩ := Metric.mem_nhds_iff.mp (dop.mem_nhds (din (Set.mem_singleton (0:ℂ))))
  refine ⟨B ∩ A,min r T,bop.inter oa,fun _ h => ⟨bin h,within h⟩,inter_subset_right,
    lt_min hr posT,min_le_right _ _,?_⟩
  intro p hp
  have hu : p ∈ U := interior_subset (sub ⟨hp.1.1,rD (ball_subset_ball (min_le_left r T) hp.2)⟩)
  refine ⟨hu.2,?_⟩
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum Finset.univ fun l _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component Y (fun a b => regular p hu.1 (pos a) (pos b)) hu.2 i l).fun_mul
      (regular p hu.1 (pos l) (vel j))

theorem S_5_3_joint_screen_jacobi_graph_v1 (h1 : T_holo_linear_ode_star) (h2 : T_holo_osgood) : T_5_3_joint_screen_jacobi_graph :=
  @S_5_3_joint_screen_jacobi_graph_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
