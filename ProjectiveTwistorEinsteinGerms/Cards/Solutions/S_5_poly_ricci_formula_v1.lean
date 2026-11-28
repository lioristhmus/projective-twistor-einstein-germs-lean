module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_ricci_formula

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_ricci_formula_v1.invsym (a b : Index) :
    metricInverse a b = metricInverse b a := by
  rw [metricInverse_eq_metric]
  exact metric_symmetric a b

theorem S_5_poly_ricci_formula_v1.ricci_apply (h : D5Tensor) (b c : Index) :
    d5LinRicci h b c = ∑ a, ∑ d, metricInverse a d • d5LinRiemann h a b c d := by
  simp [d5LinRicci, d5Ev4, d5Ev2, d5Ev1]

theorem S_5_poly_ricci_formula_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_poly_ricci_formula_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_poly_ricci_formula_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c f) := by
  show d5Trace (d5Hess f) = _
  rw [S_5_poly_ricci_formula_v1.trace_apply]
  rfl

theorem S_5_poly_ricci_formula_v1 : T_5_poly_ricci_formula := by
  intro h hs b c
  have e1 : d5PD c (d5Div h b) = ∑ a, ∑ d, metricInverse a d • pderiv a (pderiv c (h b d)) := by
    show pderiv c (d5Div h b) = _
    rw [S_5_poly_ricci_formula_v1.div_apply, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.map_smul, S_5_poly_ricci_formula_v1.invsym d a, hs d b, pderiv_comm c a]
  have e2 : d5PD b (d5Div h c) = ∑ a, ∑ d, metricInverse a d • pderiv b (pderiv d (h a c)) := by
    show pderiv b (d5Div h c) = _
    rw [S_5_poly_ricci_formula_v1.div_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Derivation.map_smul]
  have e3 : d5Lap (h b c) = ∑ a, ∑ d, metricInverse a d • pderiv a (pderiv d (h b c)) :=
    S_5_poly_ricci_formula_v1.lap_apply _
  have e4 : d5PD b (d5PD c (d5Trace h)) =
      ∑ a, ∑ d, metricInverse a d • pderiv b (pderiv c (h a d)) := by
    show pderiv b (pderiv c (d5Trace h)) = _
    rw [S_5_poly_ricci_formula_v1.trace_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Derivation.map_smul, Derivation.map_smul]
  rw [S_5_poly_ricci_formula_v1.ricci_apply, e1, e2, e3, e4, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  show metricInverse a d • ((1 / 2 : ℂ) • (pderiv a (pderiv c (h b d)) +
    pderiv b (pderiv d (h a c)) - pderiv a (pderiv d (h b c)) - pderiv b (pderiv c (h a d)))) = _
  module

end ProjectiveTwistorEinsteinGerms.Cards
