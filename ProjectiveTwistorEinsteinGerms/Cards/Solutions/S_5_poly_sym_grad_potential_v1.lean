module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_sym_grad_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_ricci_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_euler
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_lap_q
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom

/-!
Explicit potential. With `y_a = η_ab x^b`, `s = x^e V_e`, `δ = ∂^c V_c`, `q = x^a y_a`:
`h = c₁ (y⊗V + V⊗y − s η − (n+2)⁻¹ (y⊗y δ − ½ q δ η))`, `c₁ = ((n+3)/2)⁻¹`.
`𝖱(y⊗V + V⊗y − s η) = (n+3)/2 · sym∂V + Z` and `𝖱(y⊗y δ − ½ q δ η) = (n+2) Z` with
`Z = 2 δ η + ½ (y ⊗ dδ + dδ ⊗ y)` (Ricci formula, Euler, `Δ V = 0`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

def S_5_poly_sym_grad_potential_v1.y (a : Index) : D5Poly := ∑ b, metric a b • (X b : D5Poly)

def S_5_poly_sym_grad_potential_v1.q : D5Poly :=
  ∑ a, (X a : D5Poly) * S_5_poly_sym_grad_potential_v1.y a

def S_5_poly_sym_grad_potential_v1.s (V : D5Vec) : D5Poly := ∑ e, (X e : D5Poly) * V e

def S_5_poly_sym_grad_potential_v1.del (V : D5Vec) : D5Poly :=
  ∑ c, ∑ e, metricInverse c e • pderiv e (V c)

def S_5_poly_sym_grad_potential_v1.qd (V : D5Vec) : D5Poly :=
  S_5_poly_sym_grad_potential_v1.q * S_5_poly_sym_grad_potential_v1.del V

def S_5_poly_sym_grad_potential_v1.w1 (V : D5Vec) : D5Tensor := fun a b =>
  S_5_poly_sym_grad_potential_v1.y a * V b + S_5_poly_sym_grad_potential_v1.y b * V a

def S_5_poly_sym_grad_potential_v1.w2 (V : D5Vec) : D5Tensor := fun a b =>
  metric a b • S_5_poly_sym_grad_potential_v1.s V

def S_5_poly_sym_grad_potential_v1.w3 (V : D5Vec) : D5Tensor := fun a b =>
  S_5_poly_sym_grad_potential_v1.y a *
    (S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V)

def S_5_poly_sym_grad_potential_v1.w4 (V : D5Vec) : D5Tensor := fun a b =>
  metric a b • S_5_poly_sym_grad_potential_v1.qd V

theorem S_5_poly_sym_grad_potential_v1.pd_eq (a : Index) (f : D5Poly) :
    d5PD a f = pderiv a f := rfl

theorem S_5_poly_sym_grad_potential_v1.invsym (a b : Index) :
    metricInverse a b = metricInverse b a := by
  rw [metricInverse_eq_metric]
  exact metric_symmetric a b

theorem S_5_poly_sym_grad_potential_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_poly_sym_grad_potential_v1.trace4 :
    ∑ a, ∑ c, metricInverse a c * metric a c = 4 := by
  have h : ∀ a, ∑ c, metricInverse a c * metric a c = 1 := fun a => by
    have h1 : ∑ c, metricInverse c a * metric c a = 1 := by
      simpa using S_5_poly_sym_grad_potential_v1.delta a a
    rw [← h1]
    exact Finset.sum_congr rfl fun c _ => by
      rw [S_5_poly_sym_grad_potential_v1.invsym a c, metric_symmetric a c]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

theorem S_5_poly_sym_grad_potential_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c f) := by
  show d5Trace (d5Hess f) = _
  simp [d5Trace, d5Ev2, d5Ev1, d5Hess, d5PD]

theorem S_5_poly_sym_grad_potential_v1.div_apply (T : D5Tensor) (b : Index) :
    d5Div T b = ∑ a, ∑ c, metricInverse a c • pderiv c (T a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_poly_sym_grad_potential_v1.tr_apply (T : D5Tensor) :
    d5Trace T = ∑ a, ∑ b, metricInverse a b • T a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_poly_sym_grad_potential_v1.lap_pd (c : Index) (f : D5Poly) :
    d5Lap (pderiv c f) = pderiv c (d5Lap f) := by
  rw [S_5_poly_sym_grad_potential_v1.lap_apply, S_5_poly_sym_grad_potential_v1.lap_apply,
    map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Derivation.map_smul, pderiv_comm e c, pderiv_comm a c]

theorem S_5_poly_sym_grad_potential_v1.lap_mul (f g : D5Poly) :
    d5Lap (f * g) = f * d5Lap g + g * d5Lap f +
      (2 : ℂ) • ∑ a, ∑ c, metricInverse a c • (pderiv a f * pderiv c g) := by
  have hT2 : ∑ a, ∑ c, metricInverse a c • (pderiv c f * pderiv a g) =
      ∑ a, ∑ c, metricInverse a c • (pderiv a f * pderiv c g) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
      rw [S_5_poly_sym_grad_potential_v1.invsym c a]
  have hpt : ∀ a c, metricInverse a c • pderiv a (pderiv c (f * g)) =
      f * (metricInverse a c • pderiv a (pderiv c g)) +
        g * (metricInverse a c • pderiv a (pderiv c f)) +
        metricInverse a c • (pderiv a f * pderiv c g) +
        metricInverse a c • (pderiv c f * pderiv a g) := by
    intro a c
    simp only [MvPolynomial.smul_eq_C_mul, pderiv_mul, map_add]
    ring
  rw [S_5_poly_sym_grad_potential_v1.lap_apply (f * g), S_5_poly_sym_grad_potential_v1.lap_apply g,
    S_5_poly_sym_grad_potential_v1.lap_apply f]
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hT2]
  rw [two_smul]
  abel

theorem S_5_poly_sym_grad_potential_v1.pd_y (c a : Index) :
    pderiv c (S_5_poly_sym_grad_potential_v1.y a) = metric a c • (1 : D5Poly) := by
  simp only [S_5_poly_sym_grad_potential_v1.y, map_sum, Derivation.map_smul, pderiv_X,
    Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_poly_sym_grad_potential_v1.lap_y (a : Index) :
    d5Lap (S_5_poly_sym_grad_potential_v1.y a) = 0 := by
  rw [S_5_poly_sym_grad_potential_v1.lap_apply]
  simp only [S_5_poly_sym_grad_potential_v1.pd_y, Derivation.map_smul, pderiv_one, smul_zero,
    Finset.sum_const_zero]

theorem S_5_poly_sym_grad_potential_v1.pd2_X (a c e : Index) :
    pderiv a (pderiv c (X e : D5Poly)) = 0 := by
  rw [pderiv_X, Pi.single_apply]
  split_ifs
  · exact pderiv_one
  · exact map_zero (pderiv a)

theorem S_5_poly_sym_grad_potential_v1.lap_X (e : Index) : d5Lap (X e : D5Poly) = 0 := by
  rw [S_5_poly_sym_grad_potential_v1.lap_apply]
  simp only [S_5_poly_sym_grad_potential_v1.pd2_X, smul_zero, Finset.sum_const_zero]

/-- `η^{ac} y_a = x^c`. -/
theorem S_5_poly_sym_grad_potential_v1.raise (c : Index) :
    ∑ a, metricInverse a c • S_5_poly_sym_grad_potential_v1.y a = (X c : D5Poly) := by
  simp only [S_5_poly_sym_grad_potential_v1.y, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, S_5_poly_sym_grad_potential_v1.delta, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `η^{ac} ∂_a y_e ∂_c g = ∂_e g`. -/
theorem S_5_poly_sym_grad_potential_v1.pair_y (e : Index) (g : D5Poly) :
    ∑ a, ∑ c, metricInverse a c • (pderiv a (S_5_poly_sym_grad_potential_v1.y e) * pderiv c g) =
      pderiv e g := by
  simp only [S_5_poly_sym_grad_potential_v1.pd_y, smul_mul_assoc, one_mul, smul_smul]
  rw [Finset.sum_comm]
  have hd : ∀ c, ∑ a, metricInverse a c * metric e a = if c = e then 1 else 0 := fun c => by
    rw [← S_5_poly_sym_grad_potential_v1.delta c e]
    exact Finset.sum_congr rfl fun a _ => by rw [metric_symmetric e a]
  simp only [← Finset.sum_smul, hd, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- `η^{ac} ∂_a x^e ∂_c g = η^{ec} ∂_c g`. -/
theorem S_5_poly_sym_grad_potential_v1.pair_X (e : Index) (g : D5Poly) :
    ∑ a, ∑ c, metricInverse a c • (pderiv a (X e : D5Poly) * pderiv c g) =
      ∑ c, metricInverse e c • pderiv c g := by
  have h0 : ∀ a ∈ (Finset.univ : Finset Index), a ≠ e →
      ∑ c, metricInverse a c • (pderiv a (X e : D5Poly) * pderiv c g) = 0 := by
    intro a _ hae
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [pderiv_X_of_ne (Ne.symm hae), zero_mul, smul_zero]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e) h0]
  simp only [pderiv_X_self, one_mul]

theorem S_5_poly_sym_grad_potential_v1.lap_yU (a : Index) (g : D5Poly) (hg : d5Lap g = 0) :
    d5Lap (S_5_poly_sym_grad_potential_v1.y a * g) = (2 : ℂ) • pderiv a g := by
  rw [S_5_poly_sym_grad_potential_v1.lap_mul]
  simp only [hg, S_5_poly_sym_grad_potential_v1.lap_y, S_5_poly_sym_grad_potential_v1.pair_y,
    mul_zero, zero_add]

theorem S_5_poly_sym_grad_potential_v1.lap_s (V : D5Vec) (hV : ∀ b, d5Lap (V b) = 0) :
    d5Lap (S_5_poly_sym_grad_potential_v1.s V) = (2 : ℂ) • S_5_poly_sym_grad_potential_v1.del V := by
  rw [S_5_poly_sym_grad_potential_v1.s, map_sum, S_5_poly_sym_grad_potential_v1.del,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [S_5_poly_sym_grad_potential_v1.lap_mul]
  simp only [hV e, S_5_poly_sym_grad_potential_v1.lap_X, S_5_poly_sym_grad_potential_v1.pair_X,
    mul_zero, zero_add]

theorem S_5_poly_sym_grad_potential_v1.lap_del (V : D5Vec) (hV : ∀ b, d5Lap (V b) = 0) :
    d5Lap (S_5_poly_sym_grad_potential_v1.del V) = 0 := by
  rw [S_5_poly_sym_grad_potential_v1.del, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [map_smul, S_5_poly_sym_grad_potential_v1.lap_pd, hV c, map_zero, smul_zero]

theorem S_5_poly_sym_grad_potential_v1.y_hom (a : Index) :
    (S_5_poly_sym_grad_potential_v1.y a).IsHomogeneous 1 :=
  Submodule.sum_mem (d5Hom 1) fun b _ => Submodule.smul_mem _ _ (isHomogeneous_X ℂ b)

theorem S_5_poly_sym_grad_potential_v1.q_hom : S_5_poly_sym_grad_potential_v1.q.IsHomogeneous 2 := by
  refine Submodule.sum_mem (d5Hom 2) fun a _ => ?_
  exact (isHomogeneous_X ℂ a).mul (S_5_poly_sym_grad_potential_v1.y_hom a)

theorem S_5_poly_sym_grad_potential_v1.del_zero (hPD : T_5_poly_pderiv_hom) (V : D5Vec)
    (hVh : ∀ b, V b ∈ d5Hom 0) : S_5_poly_sym_grad_potential_v1.del V = 0 := by
  rw [S_5_poly_sym_grad_potential_v1.del]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
  rw [show pderiv e (V c) = 0 from (hPD 0 e (V c) (hVh c)).2 rfl, smul_zero]

theorem S_5_poly_sym_grad_potential_v1.del_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (V : D5Vec)
    (hVh : ∀ b, V b ∈ d5Hom (m + 1)) : S_5_poly_sym_grad_potential_v1.del V ∈ d5Hom m := by
  rw [S_5_poly_sym_grad_potential_v1.del]
  refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
  have h := (hPD (m + 1) e (V c) (hVh c)).1
  rw [Nat.add_sub_cancel] at h
  exact h

theorem S_5_poly_sym_grad_potential_v1.ydel_hom (hPD : T_5_poly_pderiv_hom) (n : ℕ) (V : D5Vec)
    (hVh : ∀ b, V b ∈ d5Hom n) (b : Index) :
    S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V ∈ d5Hom n := by
  cases n with
  | zero =>
    rw [S_5_poly_sym_grad_potential_v1.del_zero hPD V hVh, mul_zero]
    exact Submodule.zero_mem _
  | succ m =>
    have h := (S_5_poly_sym_grad_potential_v1.y_hom b).mul
      (show (S_5_poly_sym_grad_potential_v1.del V).IsHomogeneous m from
        S_5_poly_sym_grad_potential_v1.del_hom hPD m V hVh)
    rw [add_comm] at h
    exact h

theorem S_5_poly_sym_grad_potential_v1.qd_hom (hPD : T_5_poly_pderiv_hom) (n : ℕ) (V : D5Vec)
    (hVh : ∀ b, V b ∈ d5Hom n) : S_5_poly_sym_grad_potential_v1.qd V ∈ d5Hom (n + 1) := by
  cases n with
  | zero =>
    rw [S_5_poly_sym_grad_potential_v1.qd, S_5_poly_sym_grad_potential_v1.del_zero hPD V hVh,
      mul_zero]
    exact Submodule.zero_mem _
  | succ m =>
    have h := S_5_poly_sym_grad_potential_v1.q_hom.mul
      (show (S_5_poly_sym_grad_potential_v1.del V).IsHomogeneous m from
        S_5_poly_sym_grad_potential_v1.del_hom hPD m V hVh)
    rw [show 2 + m = m + 1 + 1 by omega] at h
    exact h

theorem S_5_poly_sym_grad_potential_v1.s_hom (n : ℕ) (V : D5Vec) (hVh : ∀ b, V b ∈ d5Hom n) :
    S_5_poly_sym_grad_potential_v1.s V ∈ d5Hom (n + 1) := by
  rw [S_5_poly_sym_grad_potential_v1.s]
  refine Submodule.sum_mem _ fun e _ => ?_
  have h := (isHomogeneous_X ℂ e).mul (show (V e).IsHomogeneous n from hVh e)
  rw [add_comm] at h
  exact h

theorem S_5_poly_sym_grad_potential_v1.yV_hom (n : ℕ) (V : D5Vec) (hVh : ∀ b, V b ∈ d5Hom n)
    (a b : Index) : S_5_poly_sym_grad_potential_v1.y a * V b ∈ d5Hom (n + 1) := by
  have h := (S_5_poly_sym_grad_potential_v1.y_hom a).mul (show (V b).IsHomogeneous n from hVh b)
  rw [add_comm] at h
  exact h

theorem S_5_poly_sym_grad_potential_v1.lap_qd (hLQ : T_5_poly_lap_q) (hPD : T_5_poly_pderiv_hom)
    (n : ℕ) (V : D5Vec) (hVh : ∀ b, V b ∈ d5Hom n) (hV : ∀ b, d5Lap (V b) = 0) :
    d5Lap (S_5_poly_sym_grad_potential_v1.qd V) =
      ((4 : ℂ) * n + 4) • S_5_poly_sym_grad_potential_v1.del V := by
  cases n with
  | zero =>
    rw [S_5_poly_sym_grad_potential_v1.qd, S_5_poly_sym_grad_potential_v1.del_zero hPD V hVh,
      mul_zero, map_zero, smul_zero]
  | succ m =>
    have h := hLQ m (S_5_poly_sym_grad_potential_v1.del V)
      (S_5_poly_sym_grad_potential_v1.del_hom hPD m V hVh)
    rw [show S_5_poly_sym_grad_potential_v1.qd V =
        (∑ a, (X a : D5Poly) * ∑ b, metric a b • (X b : D5Poly)) *
          S_5_poly_sym_grad_potential_v1.del V from rfl, h,
      S_5_poly_sym_grad_potential_v1.lap_del V hV, mul_zero, zero_add]
    push_cast
    module

/-- `∂^c (y_c g) = (m + 4) g` for `g` homogeneous of degree `m`. -/
theorem S_5_poly_sym_grad_potential_v1.div_y (hEul : T_5_poly_euler) (m : ℕ) (g : D5Poly)
    (hg : g ∈ d5Hom m) :
    ∑ a, ∑ c, metricInverse a c • pderiv c (S_5_poly_sym_grad_potential_v1.y a * g) =
      ((m : ℂ) + 4) • g := by
  have h1 : ∀ a c, metricInverse a c • pderiv c (S_5_poly_sym_grad_potential_v1.y a * g) =
      (metricInverse a c * metric a c) • g +
        metricInverse a c • (S_5_poly_sym_grad_potential_v1.y a * pderiv c g) := by
    intro a c
    rw [pderiv_mul, S_5_poly_sym_grad_potential_v1.pd_y, smul_mul_assoc, one_mul, smul_add,
      smul_smul]
  have hA : ∑ a, ∑ c, (metricInverse a c * metric a c) • g = (4 : ℂ) • g := by
    simp only [← Finset.sum_smul, S_5_poly_sym_grad_potential_v1.trace4]
  have hB : ∑ a, ∑ c, metricInverse a c • (S_5_poly_sym_grad_potential_v1.y a * pderiv c g) =
      ∑ c, (X c : D5Poly) * pderiv c g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← S_5_poly_sym_grad_potential_v1.raise c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc]
  have hE : ∑ c, (X c : D5Poly) * pderiv c g = (m : ℂ) • g := hEul m g hg
  simp only [h1, Finset.sum_add_distrib]
  rw [hA, hB, hE]
  module

/-- `∂^a (y_b U_a) = U_b + y_b δU`. -/
theorem S_5_poly_sym_grad_potential_v1.div_y2 (b : Index) (U : D5Vec) :
    ∑ a, ∑ c, metricInverse a c • pderiv c (S_5_poly_sym_grad_potential_v1.y b * U a) =
      U b + S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del U := by
  have h1 : ∀ a c, metricInverse a c • pderiv c (S_5_poly_sym_grad_potential_v1.y b * U a) =
      (metricInverse a c * metric b c) • U a +
        S_5_poly_sym_grad_potential_v1.y b * (metricInverse a c • pderiv c (U a)) := by
    intro a c
    rw [pderiv_mul, S_5_poly_sym_grad_potential_v1.pd_y, smul_mul_assoc, one_mul, smul_add,
      smul_smul, mul_smul_comm]
  have hd : ∀ a, ∑ c, metricInverse a c * metric b c = if a = b then 1 else 0 := fun a => by
    rw [← S_5_poly_sym_grad_potential_v1.delta a b]
    exact Finset.sum_congr rfl fun c _ => by
      rw [S_5_poly_sym_grad_potential_v1.invsym a c, metric_symmetric b c]
  have hA : ∑ a, ∑ c, (metricInverse a c * metric b c) • U a = U b := by
    simp only [← Finset.sum_smul, hd, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hB : ∑ a, ∑ c, S_5_poly_sym_grad_potential_v1.y b * (metricInverse a c • pderiv c (U a)) =
      S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del U := by
    rw [S_5_poly_sym_grad_potential_v1.del, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  simp only [h1, Finset.sum_add_distrib]
  rw [hA, hB]

/-- `∂^a (η_ab f) = ∂_b f`. -/
theorem S_5_poly_sym_grad_potential_v1.div_eta (f : D5Poly) (b : Index) :
    ∑ a, ∑ c, metricInverse a c • pderiv c (metric a b • f) = pderiv b f := by
  simp only [Derivation.map_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, S_5_poly_sym_grad_potential_v1.delta, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_poly_sym_grad_potential_v1.tr_yU (U : D5Vec) :
    ∑ a, ∑ b, metricInverse a b • (S_5_poly_sym_grad_potential_v1.y a * U b) =
      ∑ b, (X b : D5Poly) * U b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← S_5_poly_sym_grad_potential_v1.raise b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc]

theorem S_5_poly_sym_grad_potential_v1.tr_yU' (U : D5Vec) :
    ∑ a, ∑ b, metricInverse a b • (S_5_poly_sym_grad_potential_v1.y b * U a) =
      ∑ b, (X b : D5Poly) * U b := by
  rw [Finset.sum_comm, ← S_5_poly_sym_grad_potential_v1.tr_yU U]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
    rw [S_5_poly_sym_grad_potential_v1.invsym b a]

theorem S_5_poly_sym_grad_potential_v1.tr_eta (f : D5Poly) :
    ∑ a, ∑ b, metricInverse a b • (metric a b • f) = (4 : ℂ) • f := by
  simp only [smul_smul, ← Finset.sum_smul, S_5_poly_sym_grad_potential_v1.trace4]

theorem S_5_poly_sym_grad_potential_v1.div_w1 (hEul : T_5_poly_euler) (n : ℕ) (V : D5Vec)
    (hVh : ∀ b, V b ∈ d5Hom n) (b : Index) :
    d5Div (S_5_poly_sym_grad_potential_v1.w1 V) b =
      ((n : ℂ) + 5) • V b + S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V := by
  rw [S_5_poly_sym_grad_potential_v1.div_apply]
  show ∑ a, ∑ c, metricInverse a c • pderiv c (S_5_poly_sym_grad_potential_v1.y a * V b +
    S_5_poly_sym_grad_potential_v1.y b * V a) = _
  simp only [map_add, smul_add, Finset.sum_add_distrib]
  rw [S_5_poly_sym_grad_potential_v1.div_y hEul n (V b) (hVh b),
    S_5_poly_sym_grad_potential_v1.div_y2 b V]
  module

theorem S_5_poly_sym_grad_potential_v1.div_w2 (V : D5Vec) (b : Index) :
    d5Div (S_5_poly_sym_grad_potential_v1.w2 V) b = pderiv b (S_5_poly_sym_grad_potential_v1.s V) := by
  rw [S_5_poly_sym_grad_potential_v1.div_apply]
  exact S_5_poly_sym_grad_potential_v1.div_eta (S_5_poly_sym_grad_potential_v1.s V) b

theorem S_5_poly_sym_grad_potential_v1.div_w3 (hEul : T_5_poly_euler) (hPD : T_5_poly_pderiv_hom)
    (n : ℕ) (V : D5Vec) (hVh : ∀ b, V b ∈ d5Hom n) (b : Index) :
    d5Div (S_5_poly_sym_grad_potential_v1.w3 V) b =
      ((n : ℂ) + 4) • (S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V) := by
  rw [S_5_poly_sym_grad_potential_v1.div_apply]
  exact S_5_poly_sym_grad_potential_v1.div_y hEul n
    (S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V)
    (S_5_poly_sym_grad_potential_v1.ydel_hom hPD n V hVh b)

theorem S_5_poly_sym_grad_potential_v1.div_w4 (V : D5Vec) (b : Index) :
    d5Div (S_5_poly_sym_grad_potential_v1.w4 V) b = pderiv b (S_5_poly_sym_grad_potential_v1.qd V) := by
  rw [S_5_poly_sym_grad_potential_v1.div_apply]
  exact S_5_poly_sym_grad_potential_v1.div_eta (S_5_poly_sym_grad_potential_v1.qd V) b

theorem S_5_poly_sym_grad_potential_v1.tr_w1 (V : D5Vec) :
    d5Trace (S_5_poly_sym_grad_potential_v1.w1 V) =
      S_5_poly_sym_grad_potential_v1.s V + S_5_poly_sym_grad_potential_v1.s V := by
  rw [S_5_poly_sym_grad_potential_v1.tr_apply]
  show ∑ a, ∑ b, metricInverse a b • (S_5_poly_sym_grad_potential_v1.y a * V b +
    S_5_poly_sym_grad_potential_v1.y b * V a) = _
  simp only [smul_add, Finset.sum_add_distrib]
  rw [S_5_poly_sym_grad_potential_v1.tr_yU, S_5_poly_sym_grad_potential_v1.tr_yU']
  rfl

theorem S_5_poly_sym_grad_potential_v1.tr_w2 (V : D5Vec) :
    d5Trace (S_5_poly_sym_grad_potential_v1.w2 V) = (4 : ℂ) • S_5_poly_sym_grad_potential_v1.s V := by
  rw [S_5_poly_sym_grad_potential_v1.tr_apply]
  exact S_5_poly_sym_grad_potential_v1.tr_eta _

theorem S_5_poly_sym_grad_potential_v1.tr_w3 (V : D5Vec) :
    d5Trace (S_5_poly_sym_grad_potential_v1.w3 V) = S_5_poly_sym_grad_potential_v1.qd V := by
  rw [S_5_poly_sym_grad_potential_v1.tr_apply]
  refine (S_5_poly_sym_grad_potential_v1.tr_yU
    (fun b => S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V)).trans ?_
  rw [S_5_poly_sym_grad_potential_v1.qd, S_5_poly_sym_grad_potential_v1.q, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

theorem S_5_poly_sym_grad_potential_v1.tr_w4 (V : D5Vec) :
    d5Trace (S_5_poly_sym_grad_potential_v1.w4 V) = (4 : ℂ) • S_5_poly_sym_grad_potential_v1.qd V := by
  rw [S_5_poly_sym_grad_potential_v1.tr_apply]
  exact S_5_poly_sym_grad_potential_v1.tr_eta _

theorem S_5_poly_sym_grad_potential_v1.lap_w1 (V : D5Vec) (hV : ∀ b, d5Lap (V b) = 0)
    (b c : Index) :
    d5Lap (S_5_poly_sym_grad_potential_v1.w1 V b c) =
      (2 : ℂ) • pderiv b (V c) + (2 : ℂ) • pderiv c (V b) := by
  show d5Lap (S_5_poly_sym_grad_potential_v1.y b * V c + S_5_poly_sym_grad_potential_v1.y c * V b) = _
  rw [map_add, S_5_poly_sym_grad_potential_v1.lap_yU b (V c) (hV c),
    S_5_poly_sym_grad_potential_v1.lap_yU c (V b) (hV b)]

theorem S_5_poly_sym_grad_potential_v1.lap_w2 (V : D5Vec) (hV : ∀ b, d5Lap (V b) = 0)
    (b c : Index) :
    d5Lap (S_5_poly_sym_grad_potential_v1.w2 V b c) =
      metric b c • ((2 : ℂ) • S_5_poly_sym_grad_potential_v1.del V) := by
  show d5Lap (metric b c • S_5_poly_sym_grad_potential_v1.s V) = _
  rw [map_smul, S_5_poly_sym_grad_potential_v1.lap_s V hV]

theorem S_5_poly_sym_grad_potential_v1.lap_w3 (V : D5Vec) (hV : ∀ b, d5Lap (V b) = 0)
    (b c : Index) :
    d5Lap (S_5_poly_sym_grad_potential_v1.w3 V b c) =
      (2 : ℂ) • (metric b c • S_5_poly_sym_grad_potential_v1.del V) +
        (2 : ℂ) • (S_5_poly_sym_grad_potential_v1.y c * pderiv b (S_5_poly_sym_grad_potential_v1.del V) +
          S_5_poly_sym_grad_potential_v1.y b * pderiv c (S_5_poly_sym_grad_potential_v1.del V)) := by
  show d5Lap (S_5_poly_sym_grad_potential_v1.y b *
    (S_5_poly_sym_grad_potential_v1.y c * S_5_poly_sym_grad_potential_v1.del V)) = _
  rw [S_5_poly_sym_grad_potential_v1.lap_mul, S_5_poly_sym_grad_potential_v1.lap_y,
    S_5_poly_sym_grad_potential_v1.pair_y,
    S_5_poly_sym_grad_potential_v1.lap_yU c _ (S_5_poly_sym_grad_potential_v1.lap_del V hV),
    pderiv_mul, S_5_poly_sym_grad_potential_v1.pd_y, mul_zero, add_zero, mul_smul_comm,
    smul_mul_assoc, one_mul, metric_symmetric c b]
  module

theorem S_5_poly_sym_grad_potential_v1.lap_w4 (hLQ : T_5_poly_lap_q) (hPD : T_5_poly_pderiv_hom)
    (n : ℕ) (V : D5Vec) (hVh : ∀ b, V b ∈ d5Hom n) (hV : ∀ b, d5Lap (V b) = 0) (b c : Index) :
    d5Lap (S_5_poly_sym_grad_potential_v1.w4 V b c) =
      metric b c • (((4 : ℂ) * n + 4) • S_5_poly_sym_grad_potential_v1.del V) := by
  show d5Lap (metric b c • S_5_poly_sym_grad_potential_v1.qd V) = _
  rw [map_smul, S_5_poly_sym_grad_potential_v1.lap_qd hLQ hPD n V hVh hV]

theorem S_5_poly_sym_grad_potential_v1.ric_a (hRF : T_5_poly_ricci_formula)
    (hEul : T_5_poly_euler) (n : ℕ) (V : D5Vec) (hVh : ∀ b, V b ∈ d5Hom n)
    (hV : ∀ b, d5Lap (V b) = 0) (b c : Index) :
    d5LinRicci (S_5_poly_sym_grad_potential_v1.w1 V - S_5_poly_sym_grad_potential_v1.w2 V) b c =
      (((n : ℂ) + 3) / 2) • (pderiv b (V c) + pderiv c (V b)) +
        ((2 : ℂ) • (metric b c • S_5_poly_sym_grad_potential_v1.del V) +
          (1 / 2 : ℂ) • (S_5_poly_sym_grad_potential_v1.y c *
              pderiv b (S_5_poly_sym_grad_potential_v1.del V) +
            S_5_poly_sym_grad_potential_v1.y b * pderiv c (S_5_poly_sym_grad_potential_v1.del V))) := by
  have hsym : ∀ a d, (S_5_poly_sym_grad_potential_v1.w1 V - S_5_poly_sym_grad_potential_v1.w2 V) a d =
      (S_5_poly_sym_grad_potential_v1.w1 V - S_5_poly_sym_grad_potential_v1.w2 V) d a := by
    intro a d
    show S_5_poly_sym_grad_potential_v1.y a * V d + S_5_poly_sym_grad_potential_v1.y d * V a -
        metric a d • S_5_poly_sym_grad_potential_v1.s V =
      S_5_poly_sym_grad_potential_v1.y d * V a + S_5_poly_sym_grad_potential_v1.y a * V d -
        metric d a • S_5_poly_sym_grad_potential_v1.s V
    rw [add_comm (S_5_poly_sym_grad_potential_v1.y a * V d), metric_symmetric a d]
  rw [hRF _ hsym b c]
  simp only [S_5_poly_sym_grad_potential_v1.pd_eq, map_sub, Pi.sub_apply,
    S_5_poly_sym_grad_potential_v1.div_w1 hEul n V hVh, S_5_poly_sym_grad_potential_v1.div_w2,
    S_5_poly_sym_grad_potential_v1.tr_w1, S_5_poly_sym_grad_potential_v1.tr_w2,
    S_5_poly_sym_grad_potential_v1.lap_w1 V hV, S_5_poly_sym_grad_potential_v1.lap_w2 V hV,
    map_add, Derivation.map_smul, pderiv_mul, S_5_poly_sym_grad_potential_v1.pd_y,
    smul_mul_assoc, one_mul]
  rw [pderiv_comm c b (S_5_poly_sym_grad_potential_v1.s V), metric_symmetric c b]
  module

theorem S_5_poly_sym_grad_potential_v1.ric_b (hRF : T_5_poly_ricci_formula)
    (hEul : T_5_poly_euler) (hLQ : T_5_poly_lap_q) (hPD : T_5_poly_pderiv_hom) (n : ℕ)
    (V : D5Vec) (hVh : ∀ b, V b ∈ d5Hom n) (hV : ∀ b, d5Lap (V b) = 0) (b c : Index) :
    d5LinRicci (S_5_poly_sym_grad_potential_v1.w3 V -
        (1 / 2 : ℂ) • S_5_poly_sym_grad_potential_v1.w4 V) b c =
      ((n : ℂ) + 2) • ((2 : ℂ) • (metric b c • S_5_poly_sym_grad_potential_v1.del V) +
          (1 / 2 : ℂ) • (S_5_poly_sym_grad_potential_v1.y c *
              pderiv b (S_5_poly_sym_grad_potential_v1.del V) +
            S_5_poly_sym_grad_potential_v1.y b * pderiv c (S_5_poly_sym_grad_potential_v1.del V))) := by
  have hsym : ∀ a d, (S_5_poly_sym_grad_potential_v1.w3 V -
      (1 / 2 : ℂ) • S_5_poly_sym_grad_potential_v1.w4 V) a d =
      (S_5_poly_sym_grad_potential_v1.w3 V - (1 / 2 : ℂ) • S_5_poly_sym_grad_potential_v1.w4 V) d a := by
    intro a d
    show S_5_poly_sym_grad_potential_v1.y a *
        (S_5_poly_sym_grad_potential_v1.y d * S_5_poly_sym_grad_potential_v1.del V) -
        (1 / 2 : ℂ) • (metric a d • S_5_poly_sym_grad_potential_v1.qd V) =
      S_5_poly_sym_grad_potential_v1.y d *
        (S_5_poly_sym_grad_potential_v1.y a * S_5_poly_sym_grad_potential_v1.del V) -
        (1 / 2 : ℂ) • (metric d a • S_5_poly_sym_grad_potential_v1.qd V)
    rw [mul_left_comm (S_5_poly_sym_grad_potential_v1.y a), metric_symmetric a d]
  rw [hRF _ hsym b c]
  simp only [S_5_poly_sym_grad_potential_v1.pd_eq, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
    S_5_poly_sym_grad_potential_v1.div_w3 hEul hPD n V hVh, S_5_poly_sym_grad_potential_v1.div_w4,
    S_5_poly_sym_grad_potential_v1.tr_w3, S_5_poly_sym_grad_potential_v1.tr_w4,
    S_5_poly_sym_grad_potential_v1.lap_w3 V hV,
    S_5_poly_sym_grad_potential_v1.lap_w4 hLQ hPD n V hVh hV,
    pderiv_mul, S_5_poly_sym_grad_potential_v1.pd_y, smul_mul_assoc, one_mul]
  rw [pderiv_comm c b (S_5_poly_sym_grad_potential_v1.qd V), metric_symmetric c b]
  module

theorem S_5_poly_sym_grad_potential_v1 (hRF : T_5_poly_ricci_formula) (hEul : T_5_poly_euler)
    (hLQ : T_5_poly_lap_q) (hPD : T_5_poly_pderiv_hom) : T_5_poly_sym_grad_potential := by
  intro n V hVh hV
  have hn3 : ((n : ℂ) + 3) / 2 ≠ 0 := by
    have h : ((n + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h
    exact div_ne_zero h two_ne_zero
  have hn2 : (n : ℂ) + 2 ≠ 0 := by
    have h : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h
    exact h
  refine ⟨(((n : ℂ) + 3) / 2)⁻¹ •
      ((S_5_poly_sym_grad_potential_v1.w1 V - S_5_poly_sym_grad_potential_v1.w2 V) -
        ((n : ℂ) + 2)⁻¹ • (S_5_poly_sym_grad_potential_v1.w3 V -
          (1 / 2 : ℂ) • S_5_poly_sym_grad_potential_v1.w4 V)), fun a b => ?_, fun a b => ?_, ?_⟩
  · show (((n : ℂ) + 3) / 2)⁻¹ •
        ((S_5_poly_sym_grad_potential_v1.y a * V b + S_5_poly_sym_grad_potential_v1.y b * V a -
            metric a b • S_5_poly_sym_grad_potential_v1.s V) -
          ((n : ℂ) + 2)⁻¹ • (S_5_poly_sym_grad_potential_v1.y a *
              (S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V) -
            (1 / 2 : ℂ) • (metric a b • S_5_poly_sym_grad_potential_v1.qd V))) ∈ d5Hom (n + 1)
    have h3 : S_5_poly_sym_grad_potential_v1.y a *
        (S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V) ∈
          d5Hom (n + 1) := by
      have h := (S_5_poly_sym_grad_potential_v1.y_hom a).mul
        (show (S_5_poly_sym_grad_potential_v1.y b *
          S_5_poly_sym_grad_potential_v1.del V).IsHomogeneous n from
          S_5_poly_sym_grad_potential_v1.ydel_hom hPD n V hVh b)
      rw [add_comm] at h
      exact h
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.sub_mem _ (Submodule.add_mem _ (S_5_poly_sym_grad_potential_v1.yV_hom n V hVh a b)
        (S_5_poly_sym_grad_potential_v1.yV_hom n V hVh b a))
        (Submodule.smul_mem _ _ (S_5_poly_sym_grad_potential_v1.s_hom n V hVh)))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ h3 (Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (S_5_poly_sym_grad_potential_v1.qd_hom hPD n V hVh))))))
  · show (((n : ℂ) + 3) / 2)⁻¹ •
        ((S_5_poly_sym_grad_potential_v1.y a * V b + S_5_poly_sym_grad_potential_v1.y b * V a -
            metric a b • S_5_poly_sym_grad_potential_v1.s V) -
          ((n : ℂ) + 2)⁻¹ • (S_5_poly_sym_grad_potential_v1.y a *
              (S_5_poly_sym_grad_potential_v1.y b * S_5_poly_sym_grad_potential_v1.del V) -
            (1 / 2 : ℂ) • (metric a b • S_5_poly_sym_grad_potential_v1.qd V))) =
      (((n : ℂ) + 3) / 2)⁻¹ •
        ((S_5_poly_sym_grad_potential_v1.y b * V a + S_5_poly_sym_grad_potential_v1.y a * V b -
            metric b a • S_5_poly_sym_grad_potential_v1.s V) -
          ((n : ℂ) + 2)⁻¹ • (S_5_poly_sym_grad_potential_v1.y b *
              (S_5_poly_sym_grad_potential_v1.y a * S_5_poly_sym_grad_potential_v1.del V) -
            (1 / 2 : ℂ) • (metric b a • S_5_poly_sym_grad_potential_v1.qd V)))
    rw [add_comm (S_5_poly_sym_grad_potential_v1.y a * V b), metric_symmetric a b,
      mul_left_comm (S_5_poly_sym_grad_potential_v1.y a)]
  · funext b c
    simp only [S_5_poly_sym_grad_potential_v1.pd_eq]
    rw [map_smul, map_sub, map_smul]
    simp only [Pi.smul_apply, Pi.sub_apply]
    rw [S_5_poly_sym_grad_potential_v1.ric_a hRF hEul n V hVh hV b c,
      S_5_poly_sym_grad_potential_v1.ric_b hRF hEul hLQ hPD n V hVh hV b c,
      inv_smul_smul₀ hn2, add_sub_cancel_right, inv_smul_smul₀ hn3]

end ProjectiveTwistorEinsteinGerms.Cards
