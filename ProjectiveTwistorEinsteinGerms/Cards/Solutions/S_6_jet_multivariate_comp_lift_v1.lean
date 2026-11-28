module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter ProjectiveTwistorEinsteinGerms.Amplitude

private theorem jetLift_trunc_apply (hCoeff : T_6_jet_coeff_trunc_formula)
    (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : jetLift N (jetTrunc N f) z = ampTaylorPoly f N z := by
  have hPoly : coefficientPolynomial N (jetTrunc N f) = jetTruncPoly N f := by
    ext k
    change jetCoeff N (jetTrunc N f) k = _
    rw [hCoeff N f k, jetTruncPoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  rw [jetLift, hPoly]
  simp only [jetTruncPoly, ampTaylorPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem S_6_jet_multivariate_comp_lift_v1 (hComp : T_6_jet_multivariate_comp_congruent)
    (hCoeff : T_6_jet_coeff_trunc_formula) (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hLift : T_6_jet_trunc_lift) : T_6_jet_multivariate_comp_lift := by
  intro ι _ N F Y hY hF
  let P : ℂ × (ι → ℂ) → ℂ := fun p => jetLift N (jetTrunc N (fun δ => F (δ, p.2))) p.1
  let Z : ℂ → ι → ℂ := fun ε i => jetLift N (jetTruncVec N Y i) ε
  have hZ : AnalyticAt ℂ Z 0 := by
    apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun ε => jetLift N (jetTrunc N (fun δ => Y δ i)) ε) 0
    simp_rw [jetLift_trunc_apply hCoeff]
    unfold ampTaylorPoly
    exact (Finset.range (N + 1)).analyticAt_fun_sum (fun k _ => by fun_prop)
  obtain ⟨r, hr, hBall⟩ := hF.exists_ball_analyticOnNhd
  have hProd : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (Y 0) r) := by
    apply hBall.mono
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2)
  have hA := (hSpatial (ι → ℂ) (Metric.ball (Y 0) r) r F Metric.isOpen_ball hr hProd).1
  have hP : AnalyticAt ℂ P (0, Y 0) := by
    change AnalyticAt ℂ (fun p : ℂ × (ι → ℂ) =>
      jetLift N (jetTrunc N (fun δ => F (δ, p.2))) p.1) (0, Y 0)
    simp_rw [jetLift_trunc_apply hCoeff]
    unfold ampTaylorPoly
    refine (Finset.range (N + 1)).analyticAt_fun_sum (fun k _ => ?_)
    have hk : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun δ => F (δ, x)) k) (Y 0) :=
      hA k (Y 0) (Metric.mem_ball_self hr)
    have hProj : AnalyticAt ℂ (fun p : ℂ × (ι → ℂ) => p.2) (0, Y 0) := analyticAt_snd
    have hx : AnalyticAt ℂ (fun p : ℂ × (ι → ℂ) => ampTaylorCoeff (fun δ => F (δ, p.2)) k)
        (0, Y 0) := AnalyticAt.comp (g := fun x => ampTaylorCoeff (fun δ => F (δ, x)) k)
          (f := fun p : ℂ × (ι → ℂ) => p.2) (x := (0, Y 0)) hk hProj
    exact (analyticAt_fst.pow k).fun_mul hx
  have hOuter : ∀ᶠ x in nhds (Y 0),
      jetTrunc N (fun ε => F (ε, x)) = jetTrunc N (fun ε => P (ε, x)) :=
    Filter.Eventually.of_forall (fun x => (hLift N (jetTrunc N (fun δ => F (δ, x)))).symm)
  have hInner : jetTruncVec N Y = jetTruncVec N Z := by
    funext i
    exact (hLift N (jetTruncVec N Y i)).symm
  exact hComp ι N F P Y Z hY hZ hF hP hOuter hInner

end ProjectiveTwistorEinsteinGerms.Cards
