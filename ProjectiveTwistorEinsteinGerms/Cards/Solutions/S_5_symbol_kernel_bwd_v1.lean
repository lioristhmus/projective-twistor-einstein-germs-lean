module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_kernel_bwd
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_ricci_gauge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_jet_compatible
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_jet_vanish
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_linear_poincare
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_3_radial_vacuum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_curv_poly_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_radial_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom

/-!
Manuscript D.5, 3285–3289. `𝖯(h)° ∈ Hess₀ P_m` gives `g ∈ P_m` with `h₂ = h + g η` Ricci-flat
(`T_5_symbol_ricci_gauge`). Its record `U = Π[h₂]` reads a compatible jet
(`T_5_symbol_jet_compatible`), so by Lemma A.2 (`ofInputs_readouts`) the curvature jet of `h₂`
is `ofInputs U`, which is also the curvature jet of `v(U)` (`T_c_3_radial_vacuum`,
`T_5_symbol_curv_poly_jet`). Hence `R⁽¹⁾(h₂ − v(U))` is homogeneous of degree `m − 2` with zero
`(m−2)`-jet, so it vanishes (`T_5_poly_jet_vanish`), and `h₂ − v(U) = ∂ξ + (∂ξ)ᵀ`
(`T_5_poly_linear_poincare`). Taking traces, `g = ½ ∂^c ξ_c`, so `h − v(U)° = 𝖪 ξ`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_kernel_bwd_v1.mem_symtf (m : ℕ) (h : D5Tensor) (hh : h ∈ d5SymTF m) :
    (∀ a b, h a b ∈ d5Hom m) ∧ (∀ a b, h a b = h b a) ∧ d5Trace h = 0 := by
  refine ⟨fun a b => ?_, fun a b => ?_, LinearMap.mem_ker.mp (Submodule.mem_inf.mp hh).2⟩
  · have h1 : h ∈ (⨅ a, ⨅ b, (d5Hom m).comap (d5Ev2 a b)) :=
      (Submodule.mem_inf.mp (Submodule.mem_inf.mp hh).1).1
    exact Submodule.mem_comap.mp (Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp h1 a) b)
  · have h1 : h ∈ (⨅ a, ⨅ b, LinearMap.ker (d5Ev2 a b - d5Ev2 b a)) :=
      (Submodule.mem_inf.mp (Submodule.mem_inf.mp hh).1).2
    have h' : h a b - h b a = 0 :=
      LinearMap.mem_ker.mp (Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp h1 a) b)
    exact sub_eq_zero.mp h'

theorem S_5_symbol_kernel_bwd_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_symbol_kernel_bwd_v1.invsym (a b : Index) :
    metricInverse a b = metricInverse b a := by
  rw [metricInverse_eq_metric]
  exact metric_symmetric a b

theorem S_5_symbol_kernel_bwd_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_symbol_kernel_bwd_v1.deltaR (a b : Index) :
    ∑ d, metricInverse a d * metric b d = if a = b then 1 else 0 := by
  rw [← S_5_symbol_kernel_bwd_v1.delta a b]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a d, metric_symmetric b d]

theorem S_5_symbol_kernel_bwd_v1.trace_eta (p : D5Poly) :
    d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
  rw [S_5_symbol_kernel_bwd_v1.trace_apply]
  show ∑ a, ∑ d, metricInverse a d • (metric a d • p) = (4 : ℂ) • p
  simp_rw [smul_smul, ← Finset.sum_smul, S_5_symbol_kernel_bwd_v1.deltaR]
  norm_num

theorem S_5_symbol_kernel_bwd_v1.tr_symgrad (ξ : D5Vec) :
    d5Trace (fun a b => d5PD a (ξ b) + d5PD b (ξ a)) = (2 : ℂ) • d5DivVec ξ := by
  have hdv : d5DivVec ξ = ∑ c, ∑ e, metricInverse c e • pderiv e (ξ c) := by
    simp [d5DivVec, d5Ev1, d5PD]
  rw [S_5_symbol_kernel_bwd_v1.trace_apply, hdv]
  show ∑ a, ∑ b, metricInverse a b • (pderiv a (ξ b) + pderiv b (ξ a)) = _
  simp only [smul_add, Finset.sum_add_distrib]
  have e2 : ∑ a, ∑ b, metricInverse a b • pderiv a (ξ b) =
      ∑ c, ∑ e, metricInverse c e • pderiv e (ξ c) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by
      rw [S_5_symbol_kernel_bwd_v1.invsym e c]
  rw [e2, two_smul]

theorem S_5_symbol_kernel_bwd_v1.pd2 (hPD : T_5_poly_pderiv_hom) (m : ℕ) (p : D5Poly)
    (hp : p ∈ d5Hom m) (a c : Index) : d5PD a (d5PD c p) ∈ d5Hom (m - 2) := by
  have h := (hPD (m - 1) a _ (hPD m c p hp).1).1
  rw [show m - 1 - 1 = m - 2 by omega] at h
  exact h

theorem S_5_symbol_kernel_bwd_v1.riem_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (X : D5Tensor)
    (hX : ∀ a b, X a b ∈ d5Hom m) (a b c d : Index) :
    d5LinRiemann X a b c d ∈ d5Hom (m - 2) := by
  show (1 / 2 : ℂ) • (d5PD a (d5PD c (X b d)) + d5PD b (d5PD d (X a c)) -
    d5PD a (d5PD d (X b c)) - d5PD b (d5PD c (X a d))) ∈ d5Hom (m - 2)
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_)
  · exact S_5_symbol_kernel_bwd_v1.pd2 hPD m _ (hX b d) a c
  · exact S_5_symbol_kernel_bwd_v1.pd2 hPD m _ (hX a c) b d
  · exact S_5_symbol_kernel_bwd_v1.pd2 hPD m _ (hX b c) a d
  · exact S_5_symbol_kernel_bwd_v1.pd2 hPD m _ (hX a d) b c

theorem S_5_symbol_kernel_bwd_v1.weyl_eq (h : D5Tensor) (hRic : d5LinRicci h = 0) :
    d5LinWeyl h = d5LinRiemann h := by
  have hS0 : d5Schouten h = 0 := by
    rw [show d5Schouten = (1 / 2 : ℂ) • (d5LinRicci - (1 / 6 : ℂ) •
      (d5EtaMul ∘ₗ d5Trace ∘ₗ d5LinRicci)) from rfl]
    simp [hRic]
  rw [show d5LinWeyl = d5LinRiemann - d5KN ∘ₗ d5Schouten from rfl, LinearMap.sub_apply,
    LinearMap.comp_apply, hS0, map_zero, sub_zero]

theorem S_5_symbol_kernel_bwd_v1.iter_sub (l : List Index) (P Q : D5Poly) :
    d5IterPD l (P - Q) = d5IterPD l P - d5IterPD l Q := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show pderiv b (d5IterPD l (P - Q)) = pderiv b (d5IterPD l P) - pderiv b (d5IterPD l Q)
    rw [ih, map_sub]

theorem S_5_symbol_kernel_bwd_v1 (hG : T_5_symbol_ricci_gauge)
    (hJC : T_5_symbol_jet_compatible) (hJV : T_5_poly_jet_vanish)
    (hLP : T_5_poly_linear_poincare) (hRV : T_c_3_radial_vacuum)
    (hCPJ : T_5_symbol_curv_poly_jet) (hRB : T_5_symbol_radial_basic)
    (hPD : T_5_poly_pderiv_hom) : T_5_symbol_kernel_bwd := by
  intro m hm h hh hP
  obtain ⟨hhom, hsym, htr⟩ := S_5_symbol_kernel_bwd_v1.mem_symtf m h hh
  obtain ⟨g, hg, hRic⟩ := hG m hm h hhom hsym hP
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : D5Tensor, h₂ = h + d5EtaMul g := ⟨_, rfl⟩
  rw [← hh₂] at hRic
  have hsym₂ : ∀ a b, h₂ a b = h₂ b a := by
    intro a b
    rw [hh₂]
    show h a b + metric a b • g = h b a + metric b a • g
    rw [hsym a b, metric_symmetric a b]
  have hhom₂ : ∀ a b, h₂ a b ∈ d5Hom m := by
    intro a b
    rw [hh₂]
    show h a b + metric a b • g ∈ d5Hom m
    exact Submodule.add_mem _ (hhom a b) (Submodule.smul_mem _ _ hg)
  obtain ⟨U, hU⟩ : ∃ U : D5W m, U = d5RecordFun (m - 2) h₂ := ⟨_, rfl⟩
  have hJ : HighestCurvature.ofInputs U.1 U.2 = d5RecordJet (m - 2) h₂ := by
    rw [hU]
    unfold d5RecordFun Paper.averagedProjection
    rw [TensorCurvature.components_tensor]
    exact HighestCurvature.ofInputs_readouts (hJC (m - 2) h₂ hsym₂ hRic)
  obtain ⟨hRvU, -, htrV⟩ := hRV (m - 2) U
  obtain ⟨hRB1, -⟩ := hRB
  obtain ⟨v, hv⟩ : ∃ v : D5Tensor, v = d5RadialMetric (m - 2) U := ⟨_, rfl⟩
  rw [← hv] at hRvU htrV
  have hvhom : ∀ a b, v a b ∈ d5Hom m := by
    intro a b
    have h1 := (hRB1 (m - 2) U a b).1
    rw [show m - 2 + 2 = m by omega, ← hv] at h1
    exact h1
  have hvsym : ∀ a b, v a b = v b a := fun a b => by
    rw [hv]
    exact (hRB1 (m - 2) U a b).2
  obtain ⟨k, hk⟩ : ∃ k : D5Tensor, k = h₂ - v := ⟨_, rfl⟩
  have hksym : ∀ a b, k a b = k b a := by
    intro a b
    rw [hk]
    show h₂ a b - v a b = h₂ b a - v b a
    rw [hsym₂ a b, hvsym a b]
  have hkhom : ∀ a b, k a b ∈ d5Hom m := by
    intro a b
    rw [hk]
    show h₂ a b - v a b ∈ d5Hom m
    exact Submodule.sub_mem _ (hhom₂ a b) (hvhom a b)
  have hRk : d5LinRiemann k = 0 := by
    have e : d5LinRiemann k = d5LinRiemann h₂ - d5LinRiemann v := by
      rw [hk, map_sub]
    funext a b c d
    show d5LinRiemann k a b c d = 0
    refine hJV (m - 2) _ (S_5_symbol_kernel_bwd_v1.riem_hom hPD m k hkhom a b c d) fun w => ?_
    rw [e]
    show constantCoeff (d5IterPD (List.ofFn w)
      (d5LinRiemann h₂ a b c d - d5LinRiemann v a b c d)) = 0
    rw [S_5_symbol_kernel_bwd_v1.iter_sub, map_sub, hRvU a b c d]
    have h1 : constantCoeff (d5IterPD (List.ofFn w) (d5LinRiemann h₂ a b c d)) =
        d5RecordJet (m - 2) h₂ w a b c d := by
      show _ = constantCoeff (d5IterPD (List.ofFn w) (d5LinWeyl h₂ a b c d))
      rw [S_5_symbol_kernel_bwd_v1.weyl_eq h₂ hRic]
    have h2 := hCPJ (m - 2) _
      (fun σ u => (HighestCurvature.ofInputs_compatible U.1 U.2).derivative_perm σ u) w a b c d
    rw [h1, h2, ← hJ, sub_self]
  obtain ⟨ξ, hξ, hkξ⟩ := hLP m k (by omega) hkhom hksym hRk
  have hTFv : d5TF v = v := by
    show v - (1 / 4 : ℂ) • d5EtaMul (d5Trace v) = v
    rw [htrV, map_zero, smul_zero, sub_zero]
  have htrk : d5Trace k = (4 : ℂ) • g := by
    rw [hk, map_sub, htrV, sub_zero, hh₂, map_add, htr, zero_add,
      S_5_symbol_kernel_bwd_v1.trace_eta]
  have htrk' : d5Trace k = (2 : ℂ) • d5DivVec ξ := by
    have hkf : k = fun a b => d5PD a (ξ b) + d5PD b (ξ a) :=
      funext fun a => funext fun b => hkξ a b
    rw [hkf, S_5_symbol_kernel_bwd_v1.tr_symgrad]
  have hg2 : g = (1 / 2 : ℂ) • d5DivVec ξ := by
    have h4 := htrk.symm.trans htrk'
    linear_combination (norm := module) (1 / 4 : ℂ) • h4
  refine ⟨U, ?_⟩
  rw [← hv]
  refine Submodule.mem_map.mpr ⟨ξ, hξ, ?_⟩
  rw [hTFv]
  funext a b
  show d5PD a (ξ b) + d5PD b (ξ a) - ((1 / 2 : ℂ) * metric a b) • d5DivVec ξ = h a b - v a b
  have hk' : k a b = h a b + metric a b • g - v a b := by
    subst hk hh₂
    rfl
  rw [← hkξ a b, hk', hg2]
  module

end ProjectiveTwistorEinsteinGerms.Cards
