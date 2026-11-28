module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_contracted_bianchi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_ricci_formula

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_contracted_bianchi_v1.invsym (a b : Index) :
    metricInverse a b = metricInverse b a := by
  rw [metricInverse_eq_metric]
  exact metric_symmetric a b

theorem S_5_poly_contracted_bianchi_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_poly_contracted_bianchi_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_poly_contracted_bianchi_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c f) := by
  show d5Trace (d5Hess f) = _
  rw [S_5_poly_contracted_bianchi_v1.trace_apply]
  rfl

theorem S_5_poly_contracted_bianchi_v1.lap_pd (c : Index) (f : D5Poly) :
    d5Lap (pderiv c f) = pderiv c (d5Lap f) := by
  rw [S_5_poly_contracted_bianchi_v1.lap_apply, S_5_poly_contracted_bianchi_v1.lap_apply,
    map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Derivation.map_smul, pderiv_comm e c, pderiv_comm a c]

theorem S_5_poly_contracted_bianchi_v1 (hRF : T_5_poly_ricci_formula) :
    T_5_poly_contracted_bianchi := by
  intro h hs b
  set δD : D5Poly := ∑ a, ∑ c, metricInverse a c • pderiv c (d5Div h a) with hδ
  have hR := hRF h hs
  have E1 : ∑ a, ∑ c, metricInverse a c • pderiv c (pderiv b (d5Div h a)) = pderiv b δD := by
    rw [hδ, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Derivation.map_smul, pderiv_comm c b]
  have E2 : ∑ a, ∑ c, metricInverse a c • pderiv c (pderiv a (d5Div h b)) =
      d5Lap (d5Div h b) := by
    rw [S_5_poly_contracted_bianchi_v1.lap_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
      rw [pderiv_comm c a]
  have E3 : ∑ a, ∑ c, metricInverse a c • pderiv c (d5Lap (h a b)) = d5Lap (d5Div h b) := by
    rw [S_5_poly_contracted_bianchi_v1.div_apply h b, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, S_5_poly_contracted_bianchi_v1.lap_pd]
  have E4 : ∑ a, ∑ c, metricInverse a c • pderiv c (pderiv a (pderiv b (d5Trace h))) =
      pderiv b (d5Lap (d5Trace h)) := by
    rw [S_5_poly_contracted_bianchi_v1.lap_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Derivation.map_smul, pderiv_comm c a, pderiv_comm c b, pderiv_comm a b]
  have F2 : ∑ a, ∑ c, metricInverse a c • pderiv a (d5Div h c) = δD := by
    rw [hδ, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
      rw [S_5_poly_contracted_bianchi_v1.invsym c a]
  have F3 : ∑ a, ∑ c, metricInverse a c • d5Lap (h a c) = d5Lap (d5Trace h) := by
    rw [S_5_poly_contracted_bianchi_v1.trace_apply h, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun c _ => (map_smul _ _ _).symm
  have F4 : ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c (d5Trace h)) =
      d5Lap (d5Trace h) := (S_5_poly_contracted_bianchi_v1.lap_apply _).symm
  have htr : d5Trace (d5LinRicci h) = δD - d5Lap (d5Trace h) := by
    rw [S_5_poly_contracted_bianchi_v1.trace_apply]
    simp only [hR]
    show ∑ a, ∑ c, metricInverse a c • ((1 / 2 : ℂ) • (pderiv c (d5Div h a) +
      pderiv a (d5Div h c) - d5Lap (h a c) - pderiv a (pderiv c (d5Trace h)))) = _
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      smul_comm (metricInverse _ _) (1 / 2 : ℂ), ← Finset.smul_sum]
    rw [← hδ, F2, F3, F4]
    module
  rw [htr, S_5_poly_contracted_bianchi_v1.div_apply]
  simp only [hR]
  show ∑ a, ∑ c, metricInverse a c • pderiv c ((1 / 2 : ℂ) • (pderiv b (d5Div h a) +
    pderiv a (d5Div h b) - d5Lap (h a b) - pderiv a (pderiv b (d5Trace h)))) =
      (1 / 2 : ℂ) • pderiv b (δD - d5Lap (d5Trace h))
  simp only [Derivation.map_smul, map_add, map_sub, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib,
    smul_comm (metricInverse _ _) (1 / 2 : ℂ), ← Finset.smul_sum]
  rw [E1, E2, E3, E4]
  module

end ProjectiveTwistorEinsteinGerms.Cards
