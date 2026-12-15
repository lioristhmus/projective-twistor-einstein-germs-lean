module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_ode
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Six := Matrix (Fin 6) (Fin 6) ℂ
private def pos (i : Fin 2) : Fin 6 := ⟨i.val,by omega⟩
private def vel (i : Fin 2) : Fin 6 := ⟨i.val+2,by omega⟩

private def odeA (R : Mat) : Six :=
  !![0,0,-1,0,0,0; 0,0,0,-1,0,0; R 0 0,R 0 1,0,0,0,0; R 1 0,R 1 1,0,0,0,0;
     0,0,0,0,0,0; 0,0,0,0,0,0]

private theorem posMul (R : Mat) (L : Six) (i : Fin 2) (j : Fin 6) :
    -((odeA R * L) (pos i) j) = L (vel i) j := by
  fin_cases i <;> simp [odeA,pos,vel,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem velMul (R : Mat) (L : Six) (i : Fin 2) (j : Fin 6) :
    -((odeA R * L) (vel i) j) = -(∑ a : Fin 2, R i a * L (pos a) j) := by
  fin_cases i <;> simp [odeA,pos,vel,Matrix.mul_apply,Fin.sum_univ_succ]

theorem S_5_3_normalized_jacobi_ode_v1 (star : T_holo_linear_ode_star) :
    T_5_3_normalized_jacobi_ode := by
  intro T R hT hR
  let Ω : Set (ℂ × ℂ) := {p | p.2 ∈ Metric.ball 0 T}
  have hopen : IsOpen Ω := Metric.isOpen_ball.preimage continuous_snd
  have hstar : ∀ p ∈ Ω, ∀ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 → (p.1,(s:ℂ)*p.2) ∈ Ω := by
    intro p hp s hs
    have h : ‖p.2‖ < T := by simpa only [Ω,Set.mem_ofPred_eq,Metric.mem_ball,dist_zero_right] using hp
    change dist ((s:ℂ)*p.2) 0 < T
    rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt (by simpa using h)
  have ha (l m : Fin 6) : DifferentiableOn ℂ (fun p : ℂ × ℂ => odeA (R p.2) l m) Ω := by
    have hr (i j : Fin 2) : DifferentiableOn ℂ (fun p : ℂ × ℂ => R p.2 i j) Ω :=
      (hR i j).comp differentiable_snd.differentiableOn (fun _ hp => hp)
    fin_cases l <;> fin_cases m <;> first | exact differentiableOn_const _ | exact hr _ _
  obtain ⟨L,_,h0,hd⟩ := star ℂ Ω (fun p => odeA (R p.2)) hopen hstar ha
  let Q := fun t : ℂ => L (0,t)
  have hQ : Q 0 = 1 := h0 (0,0) (Metric.mem_ball_self hT)
  have entry (t : ℂ) (ht : ‖t‖ < T) (i j : Fin 6) :
      HasDerivAt (fun s => Q s i j) (-((odeA (R t) * Q t) i j)) t := by
    have ht' : ((0:ℂ),t) ∈ Ω := by simpa only [Ω,Set.mem_ofPred_eq,Metric.mem_ball,dist_zero_right] using ht
    have d := hasDerivAt_pi.mp (hd (0,t) ht' (Pi.single j 1)) i
    simpa only [Q,Matrix.mulVec_single_one,Matrix.col_apply,Pi.neg_apply] using d
  let block := fun (f h : Fin 2 → Fin 6) (t : ℂ) => Matrix.of fun i j => Q t (f i) (h j)
  refine ⟨block pos pos,block vel pos,block pos vel,block vel vel,?_,?_,?_,?_,?_⟩
  all_goals try (ext i j; fin_cases i <;> fin_cases j <;> simp [block,hQ,pos,vel])
  intro t ht i j
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [block,Matrix.of_apply,posMul] using entry t ht (pos i) (pos j)
  · have e := entry t ht (vel i) (pos j)
    rw [velMul] at e
    simpa only [block,Matrix.of_apply,Matrix.mul_apply] using e
  · simpa only [block,Matrix.of_apply,posMul] using entry t ht (pos i) (vel j)
  · have e := entry t ht (vel i) (vel j)
    rw [velMul] at e
    simpa only [block,Matrix.of_apply,Matrix.mul_apply] using e

end ProjectiveTwistorEinsteinGerms.Cards
