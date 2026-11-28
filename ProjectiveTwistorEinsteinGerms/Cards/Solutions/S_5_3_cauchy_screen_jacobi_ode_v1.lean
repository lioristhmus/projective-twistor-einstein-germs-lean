module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cauchy_screen_jacobi_ode
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_frame_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_tidal_frame_full
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_null_terms

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

theorem S_5_3_cauchy_screen_jacobi_ode_v1.main (coordinates : T_5_3_parallel_frame_coordinates) (full : T_5_3_tidal_frame_full) (nullTerms : T_5_3_metric_null_terms) (g : MetricField)
    (x k J B : ℂ → Point) (H : ℂ → Matrix Index Index ℂ) (T : ℝ)
    (frame : ∀ t : ℂ, ‖t‖ < T → (H t).col (0,0) = k t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (x t) * H t =
        Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0) ∧
      ∀ i : Index, HasDerivAt (fun s => (H s).col i)
        (-christoffelAction g (x t) (k t) ((H t).col i)) t)
    (t : ℂ) (inside : ‖t‖ < T)
    (gA : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (x t))
    (gUnit : (g (x t)).det ≠ 0)
    (gSymm : ∀ᶠ y in 𝓝 (x t), ∀ i j, g y i j = g y j i)
    (contact : metricPair (g (x t)) (k t) (J t) = 0)
    (dJ : HasDerivAt J (B t - christoffelAction g (x t) (k t) (J t)) t) :
    let C := fun m => ∑ a, ∑ b, ∑ c, J t a * k t b * k t c * raisedCurvature g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (x t) a b c m
    HasDerivAt B (-(christoffelAction g (x t) (k t) (B t)) - C) t →
    let R := opticalScreenCurvature g (x t) (k t) ((H t).col ∘ fun i => (1,i))
    HasDerivAt (fun s => cauchyScreenCoordinate (H s) (J s))
      (cauchyScreenCoordinate (H t) (B t)) t ∧
    HasDerivAt (fun s => cauchyScreenCoordinate (H s) (B s))
      (-(R.mulVec (cauchyScreenCoordinate (H t) (J t)))) t := by
  intro C dB R
  have allFrames (s : ℂ) (hs : ‖s‖ < T) : (H s).det ≠ 0 ∧
      ∀ j : Index, HasDerivAt (fun u => (H u).col j)
        (-christoffelAction g (x s) (k s) ((H s).col j)) s :=
    ⟨(frame s hs).2.1,(frame s hs).2.2.2⟩
  have coordJ := coordinates g x k H T allFrames J t (B t) inside dJ
  have covB : HasDerivAt B (-C - christoffelAction g (x t) (k t) (B t)) t := by
    simpa only [sub_eq_add_neg,add_comm] using dB
  have coordB := coordinates g x k H T allFrames B t (-C) inside covB
  have read := full g (x t) (H t) (frame t inside).2.1 (frame t inside).2.2.1 (J t)
  rw [(frame t inside).1] at read
  have noDual : ((H t)⁻¹.mulVec (J t)) (0,1) = 0 := read.1.symm.trans contact
  have noNull (i : Fin 2) :
      opticalMetricRiemann g (x t) ((H t).col (0,0)) (k t) (k t) ((H t).col (1,i)) = 0 := by
    rw [(frame t inside).1]
    exact (nullTerms g (x t) (k t) ((H t).col (1,i)) gA gUnit gSymm).1
  have curvature (i : Fin 2) :
      ((H t)⁻¹.mulVec C) (1,i) = (R.mulVec (cauchyScreenCoordinate (H t) (J t))) i := by
    rw [show ((H t)⁻¹.mulVec C) (1,i) = _ from read.2 i,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,noNull,noDual,mul_zero,zero_mul,zero_add]
    change _ = ∑ j : Fin 2, R i j * ((H t)⁻¹.mulVec (J t)) (1,j)
    simp only [Fin.sum_univ_two,R,opticalScreenCurvature,Matrix.of_apply,Function.comp_apply,mul_comm]
  let screen : Point →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi (fun i : Fin 2 => ContinuousLinearMap.proj ((1,i) : Index))
  refine ⟨screen.hasFDerivAt.comp_hasDerivAt t coordJ,
    (screen.hasFDerivAt.comp_hasDerivAt t coordB).congr_deriv ?_⟩
  funext i
  change ((H t)⁻¹.mulVec (-C)) (1,i) = -(R.mulVec (cauchyScreenCoordinate (H t) (J t))) i
  rw [Matrix.mulVec_neg,Pi.neg_apply,curvature i]

theorem S_5_3_cauchy_screen_jacobi_ode_v1 (h1 : T_5_3_parallel_frame_coordinates) (h2 : T_5_3_tidal_frame_full) (h3 : T_5_3_metric_null_terms) : T_5_3_cauchy_screen_jacobi_ode :=
  @S_5_3_cauchy_screen_jacobi_ode_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
