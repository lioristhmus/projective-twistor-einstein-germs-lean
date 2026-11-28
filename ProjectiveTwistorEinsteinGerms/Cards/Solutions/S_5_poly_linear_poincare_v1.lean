module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_linear_poincare
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_closed_one_exact

/-!
Two Euler homotopies. `ω^{(d)}_ab = ∂_a k_bd − ∂_b k_ad` is closed in `d` when `R⁽¹⁾(k) = 0`,
so `Θ_ab = m⁻¹ Σ_d x^d ω^{(d)}_ab` has `∂_d Θ_ab = ω^{(d)}_ab`. Then `M_bc = ½(k_bc + Θ_bc)` is
closed in `b` (symmetry of `k`), so `ξ_c = (m+1)⁻¹ Σ_b x^b M_bc` has `∂_b ξ_c = M_bc`, and
`∂_a ξ_b + ∂_b ξ_a = k_ab` because `Θ` is antisymmetric.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

def S_5_poly_linear_poincare_v1.om (k : D5Tensor) (d a b : Index) : D5Poly :=
  d5PD a (k b d) - d5PD b (k a d)

def S_5_poly_linear_poincare_v1.th (m : ℕ) (k : D5Tensor) (a b : Index) : D5Poly :=
  (((m - 1 : ℕ) : ℂ) + 1)⁻¹ • ∑ c, (X c : D5Poly) * S_5_poly_linear_poincare_v1.om k c a b

def S_5_poly_linear_poincare_v1.mm (m : ℕ) (k : D5Tensor) (b c : Index) : D5Poly :=
  (1 / 2 : ℂ) • (k b c + S_5_poly_linear_poincare_v1.th m k b c)

def S_5_poly_linear_poincare_v1.xi (m : ℕ) (k : D5Tensor) : D5Vec := fun c =>
  ((m : ℂ) + 1)⁻¹ • ∑ b, (X b : D5Poly) * S_5_poly_linear_poincare_v1.mm m k b c

theorem S_5_poly_linear_poincare_v1.comm (x y : Index) (p : D5Poly) :
    d5PD x (d5PD y p) = d5PD y (d5PD x p) :=
  pderiv_comm x y p

theorem S_5_poly_linear_poincare_v1.om_closed (k : D5Tensor) (hR : d5LinRiemann k = 0)
    (a b c d : Index) :
    d5PD c (S_5_poly_linear_poincare_v1.om k d a b) =
      d5PD d (S_5_poly_linear_poincare_v1.om k c a b) := by
  have h := congrFun (congrFun (congrFun (congrFun hR a) b) c) d
  have h' : (1 / 2 : ℂ) • (d5PD a (d5PD c (k b d)) + d5PD b (d5PD d (k a c)) -
      d5PD a (d5PD d (k b c)) - d5PD b (d5PD c (k a d))) = 0 := h
  unfold S_5_poly_linear_poincare_v1.om
  rw [map_sub, map_sub, S_5_poly_linear_poincare_v1.comm c a, S_5_poly_linear_poincare_v1.comm c b,
    S_5_poly_linear_poincare_v1.comm d a, S_5_poly_linear_poincare_v1.comm d b]
  linear_combination (norm := module) (2 : ℂ) • h'

theorem S_5_poly_linear_poincare_v1.om_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (k : D5Tensor)
    (hk : ∀ a b, k a b ∈ d5Hom m) (d a b : Index) :
    S_5_poly_linear_poincare_v1.om k d a b ∈ d5Hom (m - 1) :=
  Submodule.sub_mem _ (hPD m a (k b d) (hk b d)).1 (hPD m b (k a d) (hk a d)).1

theorem S_5_poly_linear_poincare_v1.th_deriv (hPD : T_5_poly_pderiv_hom)
    (hCO : T_5_poly_closed_one_exact) (m : ℕ) (k : D5Tensor) (hk : ∀ a b, k a b ∈ d5Hom m)
    (hR : d5LinRiemann k = 0) (d a b : Index) :
    d5PD d (S_5_poly_linear_poincare_v1.th m k a b) = S_5_poly_linear_poincare_v1.om k d a b := by
  have hext : d5Ext (fun e => S_5_poly_linear_poincare_v1.om k e a b) = 0 := by
    funext c e
    show d5PD c (S_5_poly_linear_poincare_v1.om k e a b) -
      d5PD e (S_5_poly_linear_poincare_v1.om k c a b) = 0
    rw [S_5_poly_linear_poincare_v1.om_closed k hR a b c e, sub_self]
  exact hCO (m - 1) (fun e => S_5_poly_linear_poincare_v1.om k e a b)
    (fun e => S_5_poly_linear_poincare_v1.om_hom hPD m k hk e a b) hext d

theorem S_5_poly_linear_poincare_v1.th_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (hm : 1 ≤ m)
    (k : D5Tensor) (hk : ∀ a b, k a b ∈ d5Hom m) (a b : Index) :
    S_5_poly_linear_poincare_v1.th m k a b ∈ d5Hom m := by
  unfold S_5_poly_linear_poincare_v1.th
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => ?_)
  have ho : (S_5_poly_linear_poincare_v1.om k c a b).IsHomogeneous (m - 1) :=
    S_5_poly_linear_poincare_v1.om_hom hPD m k hk c a b
  have h := (isHomogeneous_X ℂ c).mul ho
  rw [show 1 + (m - 1) = m by omega] at h
  exact h

theorem S_5_poly_linear_poincare_v1.th_anti (m : ℕ) (k : D5Tensor) (a b : Index) :
    S_5_poly_linear_poincare_v1.th m k a b + S_5_poly_linear_poincare_v1.th m k b a = 0 := by
  unfold S_5_poly_linear_poincare_v1.th
  rw [← smul_add, ← Finset.sum_add_distrib]
  have h : ∀ c, (X c : D5Poly) * S_5_poly_linear_poincare_v1.om k c a b +
      (X c : D5Poly) * S_5_poly_linear_poincare_v1.om k c b a = 0 := by
    intro c
    unfold S_5_poly_linear_poincare_v1.om
    ring
  rw [Finset.sum_eq_zero fun c _ => h c, smul_zero]

theorem S_5_poly_linear_poincare_v1.mm_closed (hPD : T_5_poly_pderiv_hom)
    (hCO : T_5_poly_closed_one_exact) (m : ℕ) (k : D5Tensor) (hk : ∀ a b, k a b ∈ d5Hom m)
    (hs : ∀ a b, k a b = k b a) (hR : d5LinRiemann k = 0) (c : Index) :
    d5Ext (fun b => S_5_poly_linear_poincare_v1.mm m k b c) = 0 := by
  funext a b
  show d5PD a (S_5_poly_linear_poincare_v1.mm m k b c) -
    d5PD b (S_5_poly_linear_poincare_v1.mm m k a c) = 0
  unfold S_5_poly_linear_poincare_v1.mm
  simp only [map_smul, map_add]
  rw [S_5_poly_linear_poincare_v1.th_deriv hPD hCO m k hk hR a b c,
    S_5_poly_linear_poincare_v1.th_deriv hPD hCO m k hk hR b a c]
  unfold S_5_poly_linear_poincare_v1.om
  rw [hs c a, hs c b, hs b a]
  module

theorem S_5_poly_linear_poincare_v1.mm_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (hm : 1 ≤ m)
    (k : D5Tensor) (hk : ∀ a b, k a b ∈ d5Hom m) (b c : Index) :
    S_5_poly_linear_poincare_v1.mm m k b c ∈ d5Hom m :=
  Submodule.smul_mem _ _
    (Submodule.add_mem _ (hk b c) (S_5_poly_linear_poincare_v1.th_hom hPD m hm k hk b c))

theorem S_5_poly_linear_poincare_v1.xi_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (hm : 1 ≤ m)
    (k : D5Tensor) (hk : ∀ a b, k a b ∈ d5Hom m) (c : Index) :
    S_5_poly_linear_poincare_v1.xi m k c ∈ d5Hom (m + 1) := by
  unfold S_5_poly_linear_poincare_v1.xi
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => ?_)
  have ho : (S_5_poly_linear_poincare_v1.mm m k b c).IsHomogeneous m :=
    S_5_poly_linear_poincare_v1.mm_hom hPD m hm k hk b c
  have h := (isHomogeneous_X ℂ b).mul ho
  rw [show 1 + m = m + 1 by omega] at h
  exact h

theorem S_5_poly_linear_poincare_v1 (hPD : T_5_poly_pderiv_hom)
    (hCO : T_5_poly_closed_one_exact) : T_5_poly_linear_poincare := by
  intro m k hm hk hs hR
  have hξ : ∀ c b, d5PD b (S_5_poly_linear_poincare_v1.xi m k c) =
      S_5_poly_linear_poincare_v1.mm m k b c := fun c b =>
    hCO m (fun e => S_5_poly_linear_poincare_v1.mm m k e c)
      (fun e => S_5_poly_linear_poincare_v1.mm_hom hPD m hm k hk e c)
      (S_5_poly_linear_poincare_v1.mm_closed hPD hCO m k hk hs hR c) b
  refine ⟨S_5_poly_linear_poincare_v1.xi m k, ?_, ?_⟩
  · show S_5_poly_linear_poincare_v1.xi m k ∈ ⨅ a, (d5Hom (m + 1)).comap (d5Ev1 a)
    exact (Submodule.mem_iInf _).mpr fun c =>
      Submodule.mem_comap.mpr (S_5_poly_linear_poincare_v1.xi_hom hPD m hm k hk c)
  · intro a b
    rw [hξ b a, hξ a b]
    unfold S_5_poly_linear_poincare_v1.mm
    rw [hs b a]
    linear_combination (norm := module) (-(1 / 2 : ℂ)) • S_5_poly_linear_poincare_v1.th_anti m k a b

end ProjectiveTwistorEinsteinGerms.Cards
