module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_optical_cartan_coefficients
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude Filter
open scoped Topology

theorem S_6_3_optical_cartan_coefficients_v1 (basic : T_5_jet_coeff_basic)
    (spatial : T_6_amp_coeff_spatial_deriv) (coeff : T_6_jet_coeff_trunc_formula)
    (ringHom : T_6_jet_trunc_ring_hom) : T_6_3_optical_cartan_coefficients := by
  intro N D r K H hOpen hr hK hH hODE
  have hBall : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hr
  have truncCongr (f g : ℂ → ℂ) (h : f =ᶠ[𝓝 0] g) : jetTrunc N f = jetTrunc N g := by
    have hc (k : ℕ) : ampTaylorCoeff f k = ampTaylorCoeff g k :=
      congrArg (fun v : ℂ => ((k.factorial : ℂ))⁻¹ • v) (Filter.EventuallyEq.iteratedDeriv_eq k h)
    unfold jetTrunc jetTruncPoly
    simp_rw [hc]
  let Kf := fun t => jetTrunc N (fun ε => K (ε, t))
  let F : ℂ → Matrix (Fin 2) (Fin 2) (JetAlgebra N) :=
    fun t i j => jetTrunc N (fun ε => H (ε, t) i j)
  change F 0 = 1 ∧ _
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    intro i j
    have hG : (fun ε => H (ε, 0) i j) =ᶠ[𝓝 0] fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
      filter_upwards [hBall] with ε hε
      exact congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m i j) (hODE ε hε).2.2.1
    change jetTrunc N (fun ε => H (ε, 0) i j) = _
    rw [truncCongr _ _ hG,
      (ringHom N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · intro t ht j k hk
    have hCoeff (f : ℂ → ℂ) : jetCoeff N (jetTrunc N f) k = ampTaylorCoeff f k := by
      rw [coeff N f k, ite_eq_left hk]
    have hDeriv (i : Fin 2) :
        HasDerivAt (fun s => jetCoeff N (F s i j) k)
          (jetCoeff N (jetTrunc N (fun ε => deriv (fun s => H (ε, s) i j) t)) k) t := by
      simp only [F, hCoeff]
      have hSpatial := spatial ℂ D r (fun p => H p i j) hOpen hr (hH i j)
      have hd := (hSpatial.1 k t ht).differentiableAt.hasDerivAt
      have heq := hSpatial.2 k 1 t ht (fun _ => 1)
      simp only [iteratedFDeriv_one_apply, fderiv_apply_one_eq_deriv] at heq
      exact hd.congr_deriv heq
    have hTop : (fun ε => deriv (fun s => H (ε, s) 0 j) t) =ᶠ[𝓝 0] fun ε => H (ε, t) 1 j := by
      filter_upwards [hBall] with ε hε
      exact ((hODE ε hε).2.2.2 t ht j).1.deriv
    refine ⟨?_, ?_⟩
    · have hd := hDeriv 0
      rw [truncCongr _ _ hTop] at hd
      exact hd
    · have hBottom : (fun ε => deriv (fun s => H (ε, s) 1 j) t) =ᶠ[𝓝 0]
          fun ε => -(K (ε, t) * H (ε, t) 0 j) := by
        filter_upwards [hBall] with ε hε
        exact ((hODE ε hε).2.2.2 t ht j).2.deriv
      have hPair : AnalyticAt ℂ (fun ε : ℂ => (ε, t)) 0 := analyticAt_id.prod analyticAt_const
      have hK' : AnalyticAt ℂ (fun ε => K (ε, t)) 0 :=
        (hK (0, t) ⟨Metric.mem_ball_self hr, ht⟩).comp (f := fun ε => (ε, t)) hPair
      have hH' : AnalyticAt ℂ (fun ε => H (ε, t) 0 j) 0 :=
        (hH 0 j (0, t) ⟨Metric.mem_ball_self hr, ht⟩).comp (f := fun ε => (ε, t)) hPair
      have hRingNeg := ringHom N (fun _ => -1) (fun ε => K (ε, t) * H (ε, t) 0 j)
        analyticAt_const (hK'.mul hH')
      have hProd :
          jetTrunc N (fun ε => -(K (ε, t) * H (ε, t) 0 j)) = -(Kf t * F t 0 j) := by
        rw [show (fun ε => -(K (ε, t) * H (ε, t) 0 j)) =
          (fun ε => (-1 : ℂ) * (K (ε, t) * H (ε, t) 0 j)) by
            funext ε
            rw [neg_one_mul],
          hRingNeg.2.1, hRingNeg.2.2, map_neg, map_one, neg_one_mul,
          (ringHom N _ _ hK' hH').2.1]
      have hCoeffNeg (a : JetAlgebra N) : jetCoeff N (-a) k = -(jetCoeff N a k) := by
        have hHom := (basic N).2.1 (-1) a k
        simpa only [neg_smul, one_smul, neg_one_mul] using hHom
      have hd := hDeriv 1
      rw [truncCongr _ _ hBottom, hProd, hCoeffNeg] at hd
      exact hd

end ProjectiveTwistorEinsteinGerms.Cards
