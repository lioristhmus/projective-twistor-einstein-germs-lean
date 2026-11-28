module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_lap_q
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_euler

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_lap_q_v1.invsym (a b : Index) : metricInverse a b = metricInverse b a := by
  rw [metricInverse_eq_metric]
  exact metric_symmetric a b

theorem S_5_poly_lap_q_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_poly_lap_q_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c f) := by
  show d5Trace (d5Hess f) = _
  simp [d5Trace, d5Ev2, d5Ev1, d5Hess, d5PD]

theorem S_5_poly_lap_q_v1.pd_lin (a : Index) (H : Index → D5Poly) :
    pderiv a (∑ q, (X q : D5Poly) * H q) = H a + ∑ q, (X q : D5Poly) * pderiv a (H q) := by
  simp only [map_sum, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_poly_lap_q_v1.pd_y (c a : Index) :
    pderiv c (∑ b, metric a b • (X b : D5Poly)) = metric a c • (1 : D5Poly) := by
  simp only [map_sum, Derivation.map_smul, pderiv_X, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `∂_c q = 2 y_c` with `y_c = Σ_b η_cb x^b`. -/
theorem S_5_poly_lap_q_v1.pd_q (c : Index) :
    pderiv c (∑ a, (X a : D5Poly) * ∑ b, metric a b • (X b : D5Poly)) =
      (2 : ℂ) • ∑ b, metric c b • (X b : D5Poly) := by
  rw [S_5_poly_lap_q_v1.pd_lin]
  simp only [S_5_poly_lap_q_v1.pd_y, mul_smul_comm, mul_one]
  rw [two_smul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [metric_symmetric a c]

theorem S_5_poly_lap_q_v1.lap_mul (f g : D5Poly) :
    d5Lap (f * g) = f * d5Lap g + g * d5Lap f +
      (2 : ℂ) • ∑ a, ∑ c, metricInverse a c • (pderiv a f * pderiv c g) := by
  have hT2 : ∑ a, ∑ c, metricInverse a c • (pderiv c f * pderiv a g) =
      ∑ a, ∑ c, metricInverse a c • (pderiv a f * pderiv c g) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
      rw [S_5_poly_lap_q_v1.invsym c a]
  have hpt : ∀ a c, metricInverse a c • pderiv a (pderiv c (f * g)) =
      f * (metricInverse a c • pderiv a (pderiv c g)) +
        g * (metricInverse a c • pderiv a (pderiv c f)) +
        metricInverse a c • (pderiv a f * pderiv c g) +
        metricInverse a c • (pderiv c f * pderiv a g) := by
    intro a c
    simp only [MvPolynomial.smul_eq_C_mul, pderiv_mul, map_add]
    ring
  rw [S_5_poly_lap_q_v1.lap_apply (f * g), S_5_poly_lap_q_v1.lap_apply g,
    S_5_poly_lap_q_v1.lap_apply f]
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hT2]
  rw [two_smul]
  abel

theorem S_5_poly_lap_q_v1 (hEul : T_5_poly_euler) : T_5_poly_lap_q := by
  intro d h hh
  have hgrad : ∀ c, ∑ a, metricInverse a c •
      pderiv a (∑ a, (X a : D5Poly) * ∑ b, metric a b • (X b : D5Poly)) =
      (2 : ℂ) • (X c : D5Poly) := by
    intro c
    simp only [S_5_poly_lap_q_v1.pd_q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hs : ∀ b, ∑ a, metricInverse a c * ((2 : ℂ) * metric a b) =
        (2 : ℂ) * (if c = b then 1 else 0) := by
      intro b
      rw [← S_5_poly_lap_q_v1.delta c b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [hs, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hlapq : d5Lap (∑ a, (X a : D5Poly) * ∑ b, metric a b • (X b : D5Poly)) =
      (8 : ℂ) • (1 : D5Poly) := by
    rw [S_5_poly_lap_q_v1.lap_apply]
    simp only [S_5_poly_lap_q_v1.pd_q, Derivation.map_smul, S_5_poly_lap_q_v1.pd_y, smul_smul]
    simp_rw [← Finset.sum_smul]
    have hd : ∀ a, ∑ c, metricInverse a c * ((2 : ℂ) * metric c a) = 2 := by
      intro a
      have h1 : ∑ c, metricInverse c a * metric c a = 1 := by
        simpa using S_5_poly_lap_q_v1.delta a a
      calc ∑ c, metricInverse a c * ((2 : ℂ) * metric c a) =
          2 * ∑ c, metricInverse c a * metric c a := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => by rw [S_5_poly_lap_q_v1.invsym a c]; ring
        _ = 2 := by rw [h1, mul_one]
    have h4 : ∑ a, ∑ c, metricInverse a c * ((2 : ℂ) * metric c a) = 8 := by
      simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    rw [h4]
  have hg : ∑ a, ∑ c, metricInverse a c •
      (pderiv a (∑ a, (X a : D5Poly) * ∑ b, metric a b • (X b : D5Poly)) * pderiv c h) =
      (2 : ℂ) • ∑ c, (X c : D5Poly) * pderiv c h := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [← smul_mul_assoc, ← Finset.sum_mul]
    rw [hgrad c, smul_mul_assoc]
  have heu : ∑ c, (X c : D5Poly) * pderiv c h = (d : ℂ) • h := hEul d h hh
  rw [S_5_poly_lap_q_v1.lap_mul, hlapq, hg, heu, mul_smul_comm, mul_one]
  push_cast
  module

end ProjectiveTwistorEinsteinGerms.Cards
