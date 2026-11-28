module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_polynomial_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_ricci_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_lap_onto
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_sym_grad_potential

/-!
Harmonic-gauge construction. Solve `Δ w = S` componentwise (symmetrized), so that
`𝖱(-2 w) = S − sym∂ V` with `V = div w − ½ d tr w` (Ricci formula). `Δ V = div S − ½ d tr S = 0`
by the conservation law, and `V` has degree `k + 1`; `T_5_poly_sym_grad_potential` gives `h₁`
with `𝖱(h₁) = sym∂ V`. Then `h = -2 w + h₁`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_c_1_polynomial_potential_v1.pd_eq (a : Index) (f : D5Poly) :
    d5PD a f = pderiv a f := rfl

theorem S_c_1_polynomial_potential_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c f) := by
  show d5Trace (d5Hess f) = _
  simp [d5Trace, d5Ev2, d5Ev1, d5Hess, d5PD]

theorem S_c_1_polynomial_potential_v1.div_apply (T : D5Tensor) (b : Index) :
    d5Div T b = ∑ a, ∑ c, metricInverse a c • pderiv c (T a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_c_1_polynomial_potential_v1.tr_apply (T : D5Tensor) :
    d5Trace T = ∑ a, ∑ b, metricInverse a b • T a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_c_1_polynomial_potential_v1.lap_pd (c : Index) (f : D5Poly) :
    d5Lap (pderiv c f) = pderiv c (d5Lap f) := by
  rw [S_c_1_polynomial_potential_v1.lap_apply, S_c_1_polynomial_potential_v1.lap_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Derivation.map_smul, pderiv_comm e c, pderiv_comm a c]

theorem S_c_1_polynomial_potential_v1.lap_div (U S : D5Tensor)
    (hU : ∀ a b, d5Lap (U a b) = S a b) (b : Index) : d5Lap (d5Div U b) = d5Div S b := by
  rw [S_c_1_polynomial_potential_v1.div_apply, S_c_1_polynomial_potential_v1.div_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, S_c_1_polynomial_potential_v1.lap_pd, hU]

theorem S_c_1_polynomial_potential_v1.lap_tr (U S : D5Tensor)
    (hU : ∀ a b, d5Lap (U a b) = S a b) : d5Lap (d5Trace U) = d5Trace S := by
  rw [S_c_1_polynomial_potential_v1.tr_apply, S_c_1_polynomial_potential_v1.tr_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, hU]

theorem S_c_1_polynomial_potential_v1.pd_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (p : D5Poly)
    (hp : p ∈ d5Hom (m + 1)) (c : Index) : pderiv c p ∈ d5Hom m := by
  have h := (hPD (m + 1) c p hp).1
  rw [Nat.add_sub_cancel] at h
  exact h

theorem S_c_1_polynomial_potential_v1.div_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (U : D5Tensor)
    (hU : ∀ a b, U a b ∈ d5Hom (m + 1)) (b : Index) : d5Div U b ∈ d5Hom m := by
  rw [S_c_1_polynomial_potential_v1.div_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ =>
    Submodule.smul_mem _ _ (S_c_1_polynomial_potential_v1.pd_hom hPD m _ (hU a b) c)

theorem S_c_1_polynomial_potential_v1.tr_hom (m : ℕ) (U : D5Tensor)
    (hU : ∀ a b, U a b ∈ d5Hom m) : d5Trace U ∈ d5Hom m := by
  rw [S_c_1_polynomial_potential_v1.tr_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (hU a b)

theorem S_c_1_polynomial_potential_v1 (hRF : T_5_poly_ricci_formula) (hLO : T_5_poly_lap_onto)
    (hPD : T_5_poly_pderiv_hom) (hSG : T_5_poly_sym_grad_potential) :
    T_c_1_polynomial_potential := by
  intro k S hS hSs hcons
  obtain ⟨u, hu⟩ : ∃ u : D5Tensor, ∀ a b, u a b ∈ d5Hom (k + 2) ∧ d5Lap (u a b) = S a b :=
    ⟨fun a b => Classical.choose (hLO k (S a b) (hS a b)),
      fun a b => Classical.choose_spec (hLO k (S a b) (hS a b))⟩
  obtain ⟨w, hw⟩ : ∃ w : D5Tensor, w = fun a b => (1 / 2 : ℂ) • (u a b + u b a) := ⟨_, rfl⟩
  have hwh : ∀ a b, w a b ∈ d5Hom (k + 2) := fun a b => by
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hu a b).1 (hu b a).1)
  have hws : ∀ a b, w a b = w b a := fun a b => by
    rw [hw]
    show (1 / 2 : ℂ) • (u a b + u b a) = (1 / 2 : ℂ) • (u b a + u a b)
    rw [add_comm]
  have hwl : ∀ a b, d5Lap (w a b) = S a b := fun a b => by
    rw [hw]
    show d5Lap ((1 / 2 : ℂ) • (u a b + u b a)) = S a b
    rw [map_smul, map_add, (hu a b).2, (hu b a).2, hSs b a]
    module
  obtain ⟨V, hV⟩ : ∃ V : D5Vec,
      V = fun b => d5Div w b - (1 / 2 : ℂ) • pderiv b (d5Trace w) := ⟨_, rfl⟩
  have hVh : ∀ b, V b ∈ d5Hom (k + 1) := fun b => by
    rw [hV]
    exact Submodule.sub_mem _ (S_c_1_polynomial_potential_v1.div_hom hPD (k + 1) w hwh b)
      (Submodule.smul_mem _ _ (S_c_1_polynomial_potential_v1.pd_hom hPD (k + 1) _
        (S_c_1_polynomial_potential_v1.tr_hom (k + 2) w hwh) b))
  have hVl : ∀ b, d5Lap (V b) = 0 := fun b => by
    rw [hV]
    show d5Lap (d5Div w b - (1 / 2 : ℂ) • pderiv b (d5Trace w)) = 0
    rw [map_sub, map_smul, S_c_1_polynomial_potential_v1.lap_pd,
      S_c_1_polynomial_potential_v1.lap_div w S hwl b,
      S_c_1_polynomial_potential_v1.lap_tr w S hwl, hcons b]
    exact sub_self _
  obtain ⟨h1, hh1, hs1, hR1⟩ := hSG (k + 1) V hVh hVl
  refine ⟨(-2 : ℂ) • w + h1, fun a b => ?_, fun a b => ?_, ?_⟩
  · show (-2 : ℂ) • w a b + h1 a b ∈ d5Hom (k + 2)
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hwh a b)) (hh1 a b)
  · show (-2 : ℂ) • w a b + h1 a b = (-2 : ℂ) • w b a + h1 b a
    rw [hws a b, hs1 a b]
  · funext b c
    have e1 : d5LinRicci h1 b c = pderiv b (V c) + pderiv c (V b) :=
      congrFun (congrFun hR1 b) c
    rw [map_add, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [e1, hRF w hws b c, hwl b c, hV]
    simp only [S_c_1_polynomial_potential_v1.pd_eq, map_sub, Derivation.map_smul]
    rw [pderiv_comm c b (d5Trace w)]
    module

end ProjectiveTwistorEinsteinGerms.Cards
