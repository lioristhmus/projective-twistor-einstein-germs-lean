module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_schouten_eta

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

theorem S_5_poly_schouten_eta_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_poly_schouten_eta_v1.ricci_apply (h : D5Tensor) (b c : Index) :
    d5LinRicci h b c = ∑ a, ∑ d, metricInverse a d • d5LinRiemann h a b c d := by
  simp [d5LinRicci, d5Ev4, d5Ev2, d5Ev1]

theorem S_5_poly_schouten_eta_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • MvPolynomial.pderiv a (MvPolynomial.pderiv c f) := by
  show d5Trace (d5Hess f) = _
  rw [S_5_poly_schouten_eta_v1.trace_apply]
  rfl

theorem S_5_poly_schouten_eta_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_poly_schouten_eta_v1.deltaR (a b : Index) :
    ∑ d, metricInverse a d * metric b d = if a = b then 1 else 0 := by
  rw [← S_5_poly_schouten_eta_v1.delta a b]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a d, metric_symmetric b d]

theorem S_5_poly_schouten_eta_v1.contract1 (F : Index → D5Poly) (b : Index) :
    ∑ a, ∑ d, metricInverse a d • (metric b d • F a) = F b := by
  simp_rw [smul_smul, ← Finset.sum_smul, S_5_poly_schouten_eta_v1.deltaR]
  simp

theorem S_5_poly_schouten_eta_v1.contract2 (F : Index → D5Poly) (c : Index) :
    ∑ a, ∑ d, metricInverse a d • (metric a c • F d) = F c := by
  simp_rw [smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, S_5_poly_schouten_eta_v1.delta]
  simp

theorem S_5_poly_schouten_eta_v1.contract3 (x : D5Poly) :
    ∑ a, ∑ d, metricInverse a d • (metric a d • x) = (4 : ℂ) • x := by
  simp_rw [smul_smul, ← Finset.sum_smul, S_5_poly_schouten_eta_v1.deltaR]
  norm_num

theorem S_5_poly_schouten_eta_v1.trace_eta (p : D5Poly) :
    d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
  rw [S_5_poly_schouten_eta_v1.trace_apply]
  exact S_5_poly_schouten_eta_v1.contract3 p

theorem S_5_poly_schouten_eta_v1.pd3_rev (x y z : Index) (p : D5Poly) :
    MvPolynomial.pderiv x (MvPolynomial.pderiv y (MvPolynomial.pderiv z p)) =
      MvPolynomial.pderiv z (MvPolynomial.pderiv y (MvPolynomial.pderiv x p)) := by
  rw [MvPolynomial.pderiv_comm y z, MvPolynomial.pderiv_comm x z, MvPolynomial.pderiv_comm x y]

theorem S_5_poly_schouten_eta_v1.ricci_eta (g : D5Poly) :
    d5LinRicci (d5EtaMul g) = -(d5Hess g) - (1 / 2 : ℂ) • d5EtaMul (d5Lap g) := by
  funext b c
  rw [S_5_poly_schouten_eta_v1.ricci_apply]
  show _ = -(MvPolynomial.pderiv b (MvPolynomial.pderiv c g)) -
    (1 / 2 : ℂ) • (metric b c • d5Lap g)
  have hR : ∀ a d, metricInverse a d • d5LinRiemann (d5EtaMul g) a b c d =
      (1 / 2 : ℂ) •
        (metricInverse a d • (metric b d • MvPolynomial.pderiv a (MvPolynomial.pderiv c g)) +
          metricInverse a d • (metric a c • MvPolynomial.pderiv b (MvPolynomial.pderiv d g)) -
          metricInverse a d • (metric b c • MvPolynomial.pderiv a (MvPolynomial.pderiv d g)) -
          metricInverse a d • (metric a d • MvPolynomial.pderiv b (MvPolynomial.pderiv c g))) := by
    intro a d
    show metricInverse a d • ((1 / 2 : ℂ) •
      (MvPolynomial.pderiv a (MvPolynomial.pderiv c (metric b d • g)) +
        MvPolynomial.pderiv b (MvPolynomial.pderiv d (metric a c • g)) -
        MvPolynomial.pderiv a (MvPolynomial.pderiv d (metric b c • g)) -
        MvPolynomial.pderiv b (MvPolynomial.pderiv c (metric a d • g)))) = _
    simp only [Derivation.map_smul]
    rw [smul_comm (metricInverse a d) (1 / 2 : ℂ)]
    simp only [smul_add, smul_sub]
  have e3 : ∑ a, ∑ d, metricInverse a d •
      (metric b c • MvPolynomial.pderiv a (MvPolynomial.pderiv d g)) =
        metric b c • d5Lap g := by
    rw [S_5_poly_schouten_eta_v1.lap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => smul_comm _ _ _
  simp_rw [hR, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ d, metricInverse a d •
      (metric b d • MvPolynomial.pderiv a (MvPolynomial.pderiv c g)) =
        MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    S_5_poly_schouten_eta_v1.contract1 (fun a => MvPolynomial.pderiv a
      (MvPolynomial.pderiv c g)) b
  have e2 : ∑ a, ∑ d, metricInverse a d •
      (metric a c • MvPolynomial.pderiv b (MvPolynomial.pderiv d g)) =
        MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    S_5_poly_schouten_eta_v1.contract2 (fun d => MvPolynomial.pderiv b
      (MvPolynomial.pderiv d g)) c
  have e4 : ∑ a, ∑ d, metricInverse a d •
      (metric a d • MvPolynomial.pderiv b (MvPolynomial.pderiv c g)) =
        (4 : ℂ) • MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    S_5_poly_schouten_eta_v1.contract3 _
  rw [e1, e2, e3, e4]
  module

theorem S_5_poly_schouten_eta_v1.schouten_eta (g : D5Poly) :
    d5SchoutenTF (d5EtaMul g) = (-(1 / 2) : ℂ) • d5Hess0 g := by
  show d5TF ((1 / 2 : ℂ) • (d5LinRicci (d5EtaMul g) -
    (1 / 6 : ℂ) • d5EtaMul (d5Trace (d5LinRicci (d5EtaMul g))))) =
      (-(1 / 2) : ℂ) • d5TF (d5Hess g)
  have htr : d5Trace (d5Hess g) = d5Lap g := rfl
  rw [S_5_poly_schouten_eta_v1.ricci_eta]
  simp only [map_sub, map_neg, map_smul, htr, S_5_poly_schouten_eta_v1.trace_eta]
  module

theorem S_5_poly_schouten_eta_v1 : T_5_poly_schouten_eta :=
  S_5_poly_schouten_eta_v1.schouten_eta

end ProjectiveTwistorEinsteinGerms.Cards
