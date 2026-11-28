module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_ddiv_target
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_ddiv_target_v1.pd (hPD : T_5_poly_pderiv_hom) {k : ℕ} {p : D5Poly}
    (hp : p ∈ d5Hom k) (i : Index) : pderiv i p ∈ d5Hom (k - 1) :=
  (hPD k i p hp).1

theorem S_5_symbol_ddiv_target_v1.pd2_zero (hPD : T_5_poly_pderiv_hom) {k : ℕ} {p : D5Poly}
    (hp : p ∈ d5Hom k) (hk : k ≤ 1) (i j : Index) : pderiv i (pderiv j p) = 0 :=
  (hPD (k - 1) i _ (S_5_symbol_ddiv_target_v1.pd hPD hp j)).2 (by omega)

theorem S_5_symbol_ddiv_target_v1.mem_symTF (k : ℕ) (X : D5Tensor) :
    X ∈ d5SymTF k ↔ (∀ a b, X a b ∈ d5Hom k) ∧ (∀ a b, X a b = X b a) ∧ d5Trace X = 0 := by
  simp only [d5SymTF, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, and_assoc]
  exact Iff.rfl

theorem S_5_symbol_ddiv_target_v1.mem_closed (k : ℕ) (X : D5Tensor) :
    X ∈ d5ClosedTwo k ↔
      (∀ a b, X a b ∈ d5Hom k) ∧ (∀ a b, X a b + X b a = 0) ∧ d5Ext2 X = 0 := by
  simp only [d5ClosedTwo, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, LinearMap.add_apply, and_assoc]
  exact Iff.rfl

theorem S_5_symbol_ddiv_target_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_symbol_ddiv_target_v1.ext_apply (α : D5Vec) (a b : Index) :
    d5Ext α a b = pderiv a (α b) - pderiv b (α a) := rfl

theorem S_5_symbol_ddiv_target_v1.ext_closed (α : D5Vec) : d5Ext2 (d5Ext α) = 0 := by
  funext a b c
  show pderiv a (pderiv b (α c) - pderiv c (α b)) + pderiv b (pderiv c (α a) - pderiv a (α c)) +
    pderiv c (pderiv a (α b) - pderiv b (α a)) = 0
  rw [map_sub, map_sub, map_sub, pderiv_comm b a (α c), pderiv_comm c a (α b),
    pderiv_comm c b (α a)]
  abel

theorem S_5_symbol_ddiv_target_v1 (hPD : T_5_poly_pderiv_hom) : T_5_symbol_ddiv_target := by
  intro m hm A hA
  obtain ⟨hhom, -, -⟩ := (S_5_symbol_ddiv_target_v1.mem_symTF (m - 2) A).mp hA
  have hdiv : ∀ b, d5Div A b ∈ d5Hom (m - 2 - 1) := by
    intro b
    rw [S_5_symbol_ddiv_target_v1.div_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ (S_5_symbol_ddiv_target_v1.pd hPD (hhom a b) c)
  unfold d5Target
  split_ifs with h4
  · refine (S_5_symbol_ddiv_target_v1.mem_closed _ _).mpr ⟨fun a b => ?_, fun a b => ?_,
      S_5_symbol_ddiv_target_v1.ext_closed _⟩
    · rw [S_5_symbol_ddiv_target_v1.ext_apply]
      have e : m - 2 - 1 - 1 = m - 4 := by omega
      have h1 := S_5_symbol_ddiv_target_v1.pd hPD (hdiv b) a
      have h2 := S_5_symbol_ddiv_target_v1.pd hPD (hdiv a) b
      rw [e] at h1 h2
      exact Submodule.sub_mem _ h1 h2
    · rw [S_5_symbol_ddiv_target_v1.ext_apply, S_5_symbol_ddiv_target_v1.ext_apply]
      abel
  · rw [Submodule.mem_bot]
    have hz : ∀ i j x y, pderiv i (pderiv j (A x y)) = 0 := fun i j x y =>
      S_5_symbol_ddiv_target_v1.pd2_zero hPD (hhom x y) (by omega) i j
    funext a b
    rw [S_5_symbol_ddiv_target_v1.ext_apply, S_5_symbol_ddiv_target_v1.div_apply,
      S_5_symbol_ddiv_target_v1.div_apply]
    simp only [map_sum, Derivation.map_smul, hz, smul_zero, Finset.sum_const_zero, sub_self,
      Pi.zero_apply]

end ProjectiveTwistorEinsteinGerms.Cards
