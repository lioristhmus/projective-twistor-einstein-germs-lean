module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_analytic_linear_observation_v4

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 1100000

variable {P ι J : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [Fintype J] [DecidableEq J]

private theorem evalBasis (l : (J → ℂ) →ₗ[ℂ] ℂ) (u : J → ℂ) :
    ∑ j, u j * l (Pi.single j (1 : ℂ)) = l u := by
  have e : ∑ j, u j • Pi.single j (1 : ℂ) = u := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  conv => rhs; rw [← e,map_sum]
  simp only [map_smul,smul_eq_mul]

private theorem separates (A : ι → J → ℂ)
    (h : ∀ x : J → ℂ, (∀ i, ∑ j, A i j * x j = 0) → x = 0) :
    Submodule.span ℂ (Set.range A) = ⊤ := by
  by_contra ne
  obtain ⟨l,hn,hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
  have zero := h (fun j => l (Pi.single j (1 : ℂ))) (fun i => by
    rw [evalBasis]
    exact hl (Submodule.subset_span (mem_range_self i)))
  apply hn
  apply LinearMap.ext
  intro x
  rw [← evalBasis l x]
  simp only [show ∀ i, l (Pi.single i (1 : ℂ)) = 0 from fun i => congrFun zero i,
     mul_zero,Finset.sum_const_zero,LinearMap.zero_apply]

private def usable (p : P) (OK : P → (J → ℂ) → Prop) (v : J → ℂ) :=
  ∃ (C : P → J → ℂ) (d : P → ℂ), C p = v ∧
    (∀ j, AnalyticAt ℂ (fun y => C y j) p) ∧ AnalyticAt ℂ d p ∧
    ∀ᶠ y in 𝓝 p, ∀ x, OK y x → ∑ j, C y j * x j = d y

omit [DecidableEq J] in
private theorem inSpan (p : P) (OK : P → (J → ℂ) → Prop) (A : ι → J → ℂ)
    (h : ∀ i, usable p OK (A i)) (v : J → ℂ)
    (hv : v ∈ Submodule.span ℂ (range A)) : usable p OK v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact h i
  | zero =>
    exact ⟨fun _ => 0,fun _ => 0,rfl,fun _ => analyticAt_const,analyticAt_const,
      Eventually.of_forall (fun _ _ _ => by simp)⟩
  | add u v _ _ hu hv =>
    obtain ⟨C,d,rfl,a,b,e⟩ := hu
    obtain ⟨F,g,rfl,f,j,l⟩ := hv
    refine ⟨fun y => C y + F y,fun y => d y + g y,rfl,fun i => (a i).add (f i),b.add j,?_⟩
    filter_upwards [e,l] with y hy hy'
    intro x hx
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hy _ hx,hy' _ hx]
  | smul c u _ hu =>
    obtain ⟨C,d,rfl,a,b,e⟩ := hu
    refine ⟨fun y => c • C y,fun y => c * d y,rfl,fun i => analyticAt_const.mul (a i),
      analyticAt_const.mul b,?_⟩
    filter_upwards [e] with y hy
    intro x hx
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hy _ hx]

theorem S_4_3_analytic_linear_observation_v4_v1 :
    T_4_3_analytic_linear_observation_v4 := by
  intro P ι J _ _ _ _ p A b OK a c eq sep
  have sp := separates (fun i => A i p) sep
  have rows : ∀ i : J, usable p OK (Pi.single i (1 : ℂ)) :=
    fun i => inSpan p OK (fun i => A i p) (fun i => ⟨A i,b i,rfl,a i,c i,eq i⟩) _
      (by rw [sp]; trivial)
  unfold usable at rows
  choose C d h using rows
  let M : P → Matrix J J ℂ := fun y => Matrix.of (fun i => C i y)
  have m0 : M p = 1 := by
    ext i j
    change C i p j = (1 : Matrix J J ℂ) i j
    rw [(h i).1]
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  have m (i j : J) : AnalyticAt ℂ (fun t => M t i j) p := (h i).2.1 j
  have det : (M p).det ≠ 0 := by rw [m0,Matrix.det_one]; exact one_ne_zero
  refine ⟨fun y => ((M y)⁻¹).mulVec (fun i => d i y),AnalyticAt.pi ?_,?_⟩
  · intro j
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component M m det j i).fun_mul (h i).2.2.1
  · filter_upwards [(AnalyticMatrixInverse.analyticAt_det M m).continuousAt.eventually
      (eventually_ne_nhds det),eventually_all.mpr (fun i => (h i).2.2.2)] with y hy h'
    intro x hx
    have eh : (M y).mulVec x = fun i => d i y := funext (fun i => h' i x hx)
    rw [← eh,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy),
      Matrix.one_mulVec]

end ProjectiveTwistorEinsteinGerms.Cards
