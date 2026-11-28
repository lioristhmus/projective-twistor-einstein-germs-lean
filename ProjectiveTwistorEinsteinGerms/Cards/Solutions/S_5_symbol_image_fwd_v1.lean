module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_image_fwd
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_contracted_bianchi

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_image_fwd_v1.invsym (a b : Index) : metricInverse a b = metricInverse b a := by
  rw [metricInverse_eq_metric]
  exact metric_symmetric a b

theorem S_5_symbol_image_fwd_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_symbol_image_fwd_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_symbol_image_fwd_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_symbol_image_fwd_v1.trace_eta (p : D5Poly) :
    d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
  rw [S_5_symbol_image_fwd_v1.trace_apply]
  show ∑ a, ∑ d, metricInverse a d • (metric a d • p) = (4 : ℂ) • p
  have hd : ∀ a, ∑ d, metricInverse a d * metric a d = 1 := by
    intro a
    have h1 : ∑ x, metricInverse x a * metric x a = 1 := by
      simpa using S_5_symbol_image_fwd_v1.delta a a
    rw [← h1]
    exact Finset.sum_congr rfl fun d _ => by
      rw [S_5_symbol_image_fwd_v1.invsym a d, metric_symmetric a d]
  simp_rw [smul_smul, ← Finset.sum_smul, hd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

theorem S_5_symbol_image_fwd_v1.div_eta (g : D5Poly) (b : Index) :
    d5Div (d5EtaMul g) b = d5PD b g := by
  rw [S_5_symbol_image_fwd_v1.div_apply]
  show ∑ a, ∑ c, metricInverse a c • pderiv c (metric a b • g) = pderiv b g
  simp_rw [Derivation.map_smul, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, S_5_symbol_image_fwd_v1.delta, ite_smul, one_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_symbol_image_fwd_v1 (hCB : T_5_poly_contracted_bianchi) : T_5_symbol_image_fwd := by
  intro m _ h hh
  have hs : ∀ a b, h a b = h b a := by
    intro a b
    have h' : h ∈ (⨅ a, ⨅ b, LinearMap.ker (d5Ev2 a b - d5Ev2 b a)) :=
      (Submodule.mem_inf.mp (Submodule.mem_inf.mp hh).1).2
    exact sub_eq_zero.mp
      (LinearMap.mem_ker.mp (Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp h' a) b))
  have hB := hCB h hs
  have hY : ∀ b, d5Div (d5SchoutenTF h) b =
      (1 / 8 : ℂ) • d5PD b (d5Trace (d5LinRicci h)) := by
    intro b
    show d5Div ((1 / 2 : ℂ) • (d5LinRicci h - (1 / 6 : ℂ) • d5EtaMul (d5Trace (d5LinRicci h))) -
      (1 / 4 : ℂ) • d5EtaMul (d5Trace ((1 / 2 : ℂ) • (d5LinRicci h -
        (1 / 6 : ℂ) • d5EtaMul (d5Trace (d5LinRicci h)))))) b = _
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, S_5_symbol_image_fwd_v1.div_eta,
      S_5_symbol_image_fwd_v1.trace_eta, hB]
    module
  funext a b
  show d5PD a (d5Div (d5SchoutenTF h) b) - d5PD b (d5Div (d5SchoutenTF h) a) = 0
  rw [hY b, hY a, map_smul, map_smul]
  show (1 / 8 : ℂ) • pderiv a (pderiv b (d5Trace (d5LinRicci h))) -
    (1 / 8 : ℂ) • pderiv b (pderiv a (d5Trace (d5LinRicci h))) = 0
  rw [pderiv_comm a b, sub_self]

end ProjectiveTwistorEinsteinGerms.Cards
