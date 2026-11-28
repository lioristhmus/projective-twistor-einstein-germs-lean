module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_image_bwd
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_polynomial_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_closed_one_exact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_schouten_eta

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_image_bwd_v1.invsym (a b : Index) : metricInverse a b = metricInverse b a := by
  rw [metricInverse_eq_metric]
  exact metric_symmetric a b

theorem S_5_symbol_image_bwd_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_symbol_image_bwd_v1.mem_symTF (k : ℕ) (X : D5Tensor) :
    X ∈ d5SymTF k ↔ (∀ a b, X a b ∈ d5Hom k) ∧ (∀ a b, X a b = X b a) ∧ d5Trace X = 0 := by
  simp only [d5SymTF, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, and_assoc]
  exact Iff.rfl

theorem S_5_symbol_image_bwd_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_symbol_image_bwd_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_symbol_image_bwd_v1.trace_eta (p : D5Poly) :
    d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
  rw [S_5_symbol_image_bwd_v1.trace_apply]
  show ∑ a, ∑ d, metricInverse a d • (metric a d • p) = (4 : ℂ) • p
  have hd : ∀ a, ∑ d, metricInverse a d * metric a d = 1 := by
    intro a
    have h1 : ∑ x, metricInverse x a * metric x a = 1 := by
      simpa using S_5_symbol_image_bwd_v1.delta a a
    rw [← h1]
    exact Finset.sum_congr rfl fun d _ => by
      rw [S_5_symbol_image_bwd_v1.invsym a d, metric_symmetric a d]
  simp_rw [smul_smul, ← Finset.sum_smul, hd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

theorem S_5_symbol_image_bwd_v1.div_eta (g : D5Poly) (b : Index) :
    d5Div (d5EtaMul g) b = d5PD b g := by
  rw [S_5_symbol_image_bwd_v1.div_apply]
  show ∑ a, ∑ c, metricInverse a c • pderiv c (metric a b • g) = pderiv b g
  simp_rw [Derivation.map_smul, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, S_5_symbol_image_bwd_v1.delta, ite_smul, one_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_symbol_image_bwd_v1.tf_eta (f : D5Poly) : d5TF (d5EtaMul f) = 0 := by
  show d5EtaMul f - (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5EtaMul f)) = 0
  rw [S_5_symbol_image_bwd_v1.trace_eta, map_smul, smul_smul]
  norm_num

theorem S_5_symbol_image_bwd_v1.sch_of_ric (h₀ A : D5Tensor) (g : D5Poly)
    (hRic : d5LinRicci h₀ = (2 : ℂ) • A + (2 : ℂ) • d5EtaMul g) (hAtr : d5Trace A = 0) :
    d5SchoutenTF h₀ = A := by
  show d5TF ((1 / 2 : ℂ) • (d5LinRicci h₀ -
    (1 / 6 : ℂ) • d5EtaMul (d5Trace (d5LinRicci h₀)))) = A
  rw [hRic, map_smul, map_sub, map_smul, S_5_symbol_image_bwd_v1.tf_eta, smul_zero, sub_zero,
    map_add, map_smul, map_smul, S_5_symbol_image_bwd_v1.tf_eta, smul_zero, add_zero]
  have hTA : d5TF A = A := by
    show A - (1 / 4 : ℂ) • d5EtaMul (d5Trace A) = A
    rw [hAtr, map_zero, smul_zero, sub_zero]
  rw [hTA, smul_smul]
  norm_num

theorem S_5_symbol_image_bwd_v1.key (hSE : T_5_poly_schouten_eta) (h₀ A : D5Tensor)
    (hSch : d5SchoutenTF h₀ = A) :
    d5SchoutenTF (d5TF h₀) - A = d5Hess0 ((1 / 8 : ℂ) • d5Trace h₀) := by
  have hTFh : d5TF h₀ = h₀ - (1 / 4 : ℂ) • d5EtaMul (d5Trace h₀) := rfl
  rw [hTFh, map_sub, map_smul, hSch, hSE, map_smul, smul_smul]
  module

theorem S_5_symbol_image_bwd_v1.cons (A : D5Tensor) (g : D5Poly) (hAtr : d5Trace A = 0)
    (hg : ∀ b, d5PD b g = d5Div A b) (b : FixedTangent.Index) :
    d5Div ((2 : ℂ) • A + (2 : ℂ) • d5EtaMul g) b =
      (1 / 2 : ℂ) • d5PD b (d5Trace ((2 : ℂ) • A + (2 : ℂ) • d5EtaMul g)) := by
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hAtr,
    S_5_symbol_image_bwd_v1.trace_eta]
  show (2 : ℂ) • d5Div A b + (2 : ℂ) • d5Div (d5EtaMul g) b = _
  rw [S_5_symbol_image_bwd_v1.div_eta, hg b, smul_zero, zero_add, map_smul, map_smul, hg b]
  module

theorem S_5_symbol_image_bwd_v1 (hPP : T_c_1_polynomial_potential)
    (hCO : T_5_poly_closed_one_exact) (hPD : T_5_poly_pderiv_hom)
    (hSE : T_5_poly_schouten_eta) : T_5_symbol_image_bwd := by
  intro m hm A hA hdA
  obtain ⟨hAhom, hAs, hAtr⟩ := (S_5_symbol_image_bwd_v1.mem_symTF (m - 2) A).mp hA
  have hα : ∀ b, d5Div A b ∈ d5Hom (m - 3) := by
    intro b
    rw [S_5_symbol_image_bwd_v1.div_apply]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ ?_
    have h := (hPD (m - 2) c (A a b) (hAhom a b)).1
    rwa [show m - 2 - 1 = m - 3 by omega] at h
  obtain ⟨g, hgdef⟩ : ∃ g : D5Poly,
      g = (((m - 3 : ℕ) : ℂ) + 1)⁻¹ • ∑ c, (X c : D5Poly) * d5Div A c := ⟨_, rfl⟩
  have hg : ∀ b, d5PD b g = d5Div A b := by
    rw [hgdef]
    exact hCO (m - 3) (d5Div A) hα hdA
  have hgdeg : g ∈ d5Hom (m - 2) := by
    rw [hgdef]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => ?_)
    by_cases h2 : m = 2
    · have h0 : d5Div A c = 0 := by
        rw [S_5_symbol_image_bwd_v1.div_apply]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ => ?_
        have hz : pderiv e (A a c) = 0 := (hPD (m - 2) e (A a c) (hAhom a c)).2 (by omega)
        rw [hz, smul_zero]
      rw [h0, mul_zero]
      exact Submodule.zero_mem _
    · have h := (isHomogeneous_X ℂ c).mul (show (d5Div A c).IsHomogeneous (m - 3) from hα c)
      rwa [show 1 + (m - 3) = m - 2 by omega] at h
  obtain ⟨S, hSdef⟩ : ∃ S : D5Tensor, S = (2 : ℂ) • A + (2 : ℂ) • d5EtaMul g := ⟨_, rfl⟩
  have hSdeg : ∀ a b, S a b ∈ d5Hom (m - 2) := fun a b => by
    rw [hSdef]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hAhom a b))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hgdeg))
  have hSsym : ∀ a b, S a b = S b a := by
    intro a b
    rw [hSdef]
    show (2 : ℂ) • A a b + (2 : ℂ) • (metric a b • g) = (2 : ℂ) • A b a + (2 : ℂ) • (metric b a • g)
    rw [hAs a b, metric_symmetric a b]
  have hScons : ∀ b, d5Div S b = (1 / 2 : ℂ) • d5PD b (d5Trace S) := by
    rw [hSdef]
    exact S_5_symbol_image_bwd_v1.cons A g hAtr hg
  obtain ⟨h₀, hh₀deg, hh₀s, hRic⟩ := hPP (m - 2) S hSdeg hSsym hScons
  rw [show m - 2 + 2 = m by omega] at hh₀deg
  have hTr₀ : d5Trace h₀ ∈ d5Hom m := by
    rw [S_5_symbol_image_bwd_v1.trace_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (hh₀deg a b)
  have hmem : d5TF h₀ ∈ d5SymTF m := by
    refine (S_5_symbol_image_bwd_v1.mem_symTF m _).mpr ⟨fun a b => ?_, fun a b => ?_, ?_⟩
    · show h₀ a b - (1 / 4 : ℂ) • (metric a b • d5Trace h₀) ∈ d5Hom m
      exact Submodule.sub_mem _ (hh₀deg a b)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hTr₀))
    · show h₀ a b - (1 / 4 : ℂ) • (metric a b • d5Trace h₀) =
        h₀ b a - (1 / 4 : ℂ) • (metric b a • d5Trace h₀)
      rw [hh₀s a b, metric_symmetric a b]
    · show d5Trace (h₀ - (1 / 4 : ℂ) • d5EtaMul (d5Trace h₀)) = 0
      rw [map_sub, map_smul, S_5_symbol_image_bwd_v1.trace_eta, smul_smul]
      norm_num
  have hSch₀ : d5SchoutenTF h₀ = A :=
    S_5_symbol_image_bwd_v1.sch_of_ric h₀ A g (hRic.trans hSdef) hAtr
  refine ⟨d5TF h₀, hmem, ?_⟩
  have hkey := S_5_symbol_image_bwd_v1.key hSE h₀ A hSch₀
  rw [hkey]
  exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ hTr₀)

end ProjectiveTwistorEinsteinGerms.Cards
