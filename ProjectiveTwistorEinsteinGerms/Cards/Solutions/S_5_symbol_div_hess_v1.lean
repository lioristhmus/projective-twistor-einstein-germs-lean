module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_div_hess

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

theorem S_5_symbol_div_hess_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • MvPolynomial.pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_symbol_div_hess_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_symbol_div_hess_v1.hess0_apply (f : D5Poly) (a b : Index) :
    d5Hess0 f a b = MvPolynomial.pderiv a (MvPolynomial.pderiv b f) -
      (1 / 4 : ℂ) • (metric a b • d5Lap f) := rfl

theorem S_5_symbol_div_hess_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • MvPolynomial.pderiv a (MvPolynomial.pderiv c f) := by
  show d5Trace (d5Hess f) = _
  rw [S_5_symbol_div_hess_v1.trace_apply]
  rfl

theorem S_5_symbol_div_hess_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_symbol_div_hess_v1 : T_5_symbol_div_hess := by
  intro f b
  have key1 : ∑ a, ∑ c, metricInverse a c •
      MvPolynomial.pderiv c (MvPolynomial.pderiv a (MvPolynomial.pderiv b f)) =
        MvPolynomial.pderiv b (d5Lap f) := by
    rw [S_5_symbol_div_hess_v1.lap_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Derivation.map_smul]
    congr 1
    rw [MvPolynomial.pderiv_comm a b, MvPolynomial.pderiv_comm c b,
      MvPolynomial.pderiv_comm c a]
  have key2 : ∑ a, ∑ c, metricInverse a c • MvPolynomial.pderiv c (metric a b • d5Lap f) =
      MvPolynomial.pderiv b (d5Lap f) := by
    simp_rw [Derivation.map_smul, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, S_5_symbol_div_hess_v1.delta]
    simp
  have hterm : ∀ a c, metricInverse a c • MvPolynomial.pderiv c (d5Hess0 f a b) =
      metricInverse a c •
          MvPolynomial.pderiv c (MvPolynomial.pderiv a (MvPolynomial.pderiv b f)) -
        (1 / 4 : ℂ) • (metricInverse a c • MvPolynomial.pderiv c (metric a b • d5Lap f)) := by
    intro a c
    rw [S_5_symbol_div_hess_v1.hess0_apply, map_sub, Derivation.map_smul, smul_sub,
      smul_comm (metricInverse a c) (1 / 4 : ℂ)]
  rw [S_5_symbol_div_hess_v1.div_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [key1, key2]
  show _ = (3 / 4 : ℂ) • MvPolynomial.pderiv b (d5Lap f)
  rw [show (3 / 4 : ℂ) = 1 - 1 / 4 by norm_num, sub_smul, one_smul]

end ProjectiveTwistorEinsteinGerms.Cards
