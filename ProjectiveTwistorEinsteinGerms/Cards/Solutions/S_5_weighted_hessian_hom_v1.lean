module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_hessian_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_weighted_hessian_hom_v1 (hPD : T_5_poly_pderiv_hom) : T_5_weighted_hessian_hom := by
  intro n f hf
  have hstep (a : Index) : d5PD a f ∈ d5Hom (n+1) := by simpa using (hPD (n+2) a f hf).1
  have hh (a b : Index) : d5Hess f a b ∈ d5Hom n := by
    change d5PD a (d5PD b f) ∈ d5Hom n
    simpa using (hPD (n+1) a _ (hstep b)).1
  have tr : d5Trace (d5Hess f) ∈ d5Hom n := by
    change (∑ a : Index, ∑ b : Index, metricInverse a b • d5Hess f a b) ∈ d5Hom n
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hh a b)
  have trEta (p : D5Poly) : d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
    change (∑ a : Index, ∑ b : Index, metricInverse a b • (metric a b • p)) = _
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, metric, epsilonLower, epsilonUpper]
  have memTF (X : D5Tensor) : X ∈ d5SymTF n ↔ (∀ a b, X a b ∈ d5Hom n) ∧
      (∀ a b, X a b = X b a) ∧ d5Trace X = 0 := by
    simp only [d5SymTF, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, and_assoc]
    exact Iff.rfl
  apply (memTF _).mpr
  refine ⟨fun a b => ?_, fun a b => ?_, ?_⟩
  · exact Submodule.sub_mem _ (hh a b) (Submodule.smul_mem _ (1/4 : ℂ) (Submodule.smul_mem _ (metric a b) tr))
  · change pderiv a (pderiv b f) - (1/4 : ℂ) • (metric a b • _) =
        pderiv b (pderiv a f) - (1/4 : ℂ) • (metric b a • _)
    rw [pderiv_comm a b, metric_symmetric a b]
  · change d5Trace (d5Hess f - (1/4 : ℂ) • d5EtaMul (d5Trace (d5Hess f))) = 0
    rw [map_sub, map_smul, trEta, smul_smul]
    norm_num

end ProjectiveTwistorEinsteinGerms.Cards
