module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_rep_facts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_ricci_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_weyl_killing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_record_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_killing_schouten
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_div_hess
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_ddiv_target
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_radial_basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_rep_facts_v1.pd (hPD : T_5_poly_pderiv_hom) {k : ℕ} {p : D5Poly}
    (hp : p ∈ d5Hom k) (i : Index) : pderiv i p ∈ d5Hom (k - 1) :=
  (hPD k i p hp).1

theorem S_5_symbol_rep_facts_v1.pd2 (hPD : T_5_poly_pderiv_hom) {k : ℕ} {p : D5Poly}
    (hp : p ∈ d5Hom k) (i j : Index) : pderiv i (pderiv j p) ∈ d5Hom (k - 2) := by
  have h := S_5_symbol_rep_facts_v1.pd hPD (S_5_symbol_rep_facts_v1.pd hPD hp j) i
  rwa [Nat.sub_sub] at h

theorem S_5_symbol_rep_facts_v1.pd2_zero (hPD : T_5_poly_pderiv_hom) {k : ℕ} {p : D5Poly}
    (hp : p ∈ d5Hom k) (hk : k ≤ 1) (i j : Index) : pderiv i (pderiv j p) = 0 :=
  (hPD (k - 1) i _ (S_5_symbol_rep_facts_v1.pd hPD hp j)).2 (by omega)

theorem S_5_symbol_rep_facts_v1.mem_symTF (k : ℕ) (X : D5Tensor) :
    X ∈ d5SymTF k ↔ (∀ a b, X a b ∈ d5Hom k) ∧ (∀ a b, X a b = X b a) ∧ d5Trace X = 0 := by
  simp only [d5SymTF, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, and_assoc]
  exact Iff.rfl

theorem S_5_symbol_rep_facts_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_symbol_rep_facts_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_symbol_rep_facts_v1.ricci_apply (h : D5Tensor) (b c : Index) :
    d5LinRicci h b c = ∑ a, ∑ d, metricInverse a d • d5LinRiemann h a b c d := by
  simp [d5LinRicci, d5Ev4, d5Ev2, d5Ev1]

theorem S_5_symbol_rep_facts_v1.tf_apply (X : D5Tensor) (a b : Index) :
    d5TF X a b = X a b - (1 / 4 : ℂ) • (metric a b • d5Trace X) := rfl

theorem S_5_symbol_rep_facts_v1.trace_eta (p : D5Poly) :
    d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
  rw [S_5_symbol_rep_facts_v1.trace_apply]
  have hd : ∀ a b : Index, ∑ d, metricInverse a d * metric b d = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun metric_mul_self a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [metricInverse_eq_metric, metric_symmetric b d]
  show ∑ a, ∑ d, metricInverse a d • (metric a d • p) = (4 : ℂ) • p
  simp_rw [smul_smul, ← Finset.sum_smul, hd]
  norm_num

theorem S_5_symbol_rep_facts_v1.trace_mem {k : ℕ} {X : D5Tensor}
    (hh : ∀ a b, X a b ∈ d5Hom k) : d5Trace X ∈ d5Hom k := by
  rw [S_5_symbol_rep_facts_v1.trace_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (hh a b)

theorem S_5_symbol_rep_facts_v1.tf_mem (k : ℕ) (X : D5Tensor) (hh : ∀ a b, X a b ∈ d5Hom k)
    (hs : ∀ a b, X a b = X b a) : d5TF X ∈ d5SymTF k := by
  refine (S_5_symbol_rep_facts_v1.mem_symTF k _).mpr ⟨fun a b => ?_, fun a b => ?_, ?_⟩
  · rw [S_5_symbol_rep_facts_v1.tf_apply]
    exact Submodule.sub_mem _ (hh a b) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (S_5_symbol_rep_facts_v1.trace_mem hh)))
  · rw [S_5_symbol_rep_facts_v1.tf_apply, S_5_symbol_rep_facts_v1.tf_apply, hs a b,
      metric_symmetric a b]
  · show d5Trace (X - (1 / 4 : ℂ) • d5EtaMul (d5Trace X)) = 0
    rw [map_sub, map_smul, S_5_symbol_rep_facts_v1.trace_eta, smul_smul]
    norm_num

theorem S_5_symbol_rep_facts_v1.schouten_mem (hPD : T_5_poly_pderiv_hom)
    (hRF : T_5_poly_ricci_formula) (m : ℕ) (h : D5Tensor) (hh : h ∈ d5SymTF m) :
    d5SchoutenTF h ∈ d5SymTF (m - 2) := by
  obtain ⟨hhom, hs, -⟩ := (S_5_symbol_rep_facts_v1.mem_symTF m h).mp hh
  have rhom : ∀ b c, d5LinRicci h b c ∈ d5Hom (m - 2) := by
    intro b c
    rw [S_5_symbol_rep_facts_v1.ricci_apply]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun d _ =>
      Submodule.smul_mem _ _ ?_
    show (1 / 2 : ℂ) • (pderiv a (pderiv c (h b d)) + pderiv b (pderiv d (h a c)) -
      pderiv a (pderiv d (h b c)) - pderiv b (pderiv c (h a d))) ∈ d5Hom (m - 2)
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (S_5_symbol_rep_facts_v1.pd2 hPD (hhom b d) a c)
      (S_5_symbol_rep_facts_v1.pd2 hPD (hhom a c) b d))
      (S_5_symbol_rep_facts_v1.pd2 hPD (hhom b c) a d))
      (S_5_symbol_rep_facts_v1.pd2 hPD (hhom a d) b c)
  have rsym : ∀ b c, d5LinRicci h b c = d5LinRicci h c b := by
    intro b c
    have hc : d5PD c (d5PD b (d5Trace h)) = d5PD b (d5PD c (d5Trace h)) :=
      MvPolynomial.pderiv_comm c b _
    rw [hRF h hs b c, hRF h hs c b, hc, hs c b, add_comm (d5PD b (d5Div h c))]
  refine S_5_symbol_rep_facts_v1.tf_mem (m - 2) (d5Schouten h) (fun b c => ?_) (fun b c => ?_)
  · show (1 / 2 : ℂ) • (d5LinRicci h b c -
      (1 / 6 : ℂ) • (metric b c • d5Trace (d5LinRicci h))) ∈ d5Hom (m - 2)
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (rhom b c) (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (S_5_symbol_rep_facts_v1.trace_mem rhom))))
  · show (1 / 2 : ℂ) • (d5LinRicci h b c -
        (1 / 6 : ℂ) • (metric b c • d5Trace (d5LinRicci h))) =
      (1 / 2 : ℂ) • (d5LinRicci h c b - (1 / 6 : ℂ) • (metric c b • d5Trace (d5LinRicci h)))
    rw [rsym b c, metric_symmetric b c]

theorem S_5_symbol_rep_facts_v1 (hPD : T_5_poly_pderiv_hom) (hRF : T_5_poly_ricci_formula)
    (hWK : T_5_symbol_weyl_killing) (hRL : T_5_symbol_record_linear)
    (hKS : T_5_symbol_killing_schouten) (hDH : T_5_symbol_div_hess)
    (hDT : T_5_symbol_ddiv_target) (hRB : T_5_symbol_radial_basic) :
    T_5_symbol_rep_facts := by
  intro m hm
  refine ⟨fun h hh => S_5_symbol_rep_facts_v1.schouten_mem hPD hRF m h hh, hDT m hm,
    fun U => ?_, fun ξ hξ => ?_, fun f _ => ?_, fun ξ _ => ?_, hRL (m - 2), hRB.2 (m - 2)⟩
  · refine S_5_symbol_rep_facts_v1.tf_mem m _ (fun a b => ?_) (fun a b => (hRB.1 (m - 2) U a b).2)
    have h := (hRB.1 (m - 2) U a b).1
    rwa [Nat.sub_add_cancel hm] at h
  · rw [hKS ξ]
    refine Submodule.mem_map_of_mem (Submodule.smul_mem _ _ ?_)
    have hc : ∀ c, ξ c ∈ d5Hom (m + 1) := fun c =>
      Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp hξ c)
    have hdv : d5DivVec ξ = ∑ c, ∑ e, metricInverse c e • pderiv e (ξ c) := by
      simp [d5DivVec, d5Ev1, d5PD]
    rw [hdv]
    refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun e _ =>
      Submodule.smul_mem _ _ ?_
    have h := S_5_symbol_rep_facts_v1.pd hPD (hc c) e
    rwa [Nat.add_sub_cancel] at h
  · funext a b
    show pderiv a (d5Div (d5Hess0 f) b) - pderiv b (d5Div (d5Hess0 f) a) = 0
    rw [hDH f b, hDH f a]
    show pderiv a ((3 / 4 : ℂ) • pderiv b (d5Lap f)) -
      pderiv b ((3 / 4 : ℂ) • pderiv a (d5Lap f)) = 0
    rw [Derivation.map_smul, Derivation.map_smul, MvPolynomial.pderiv_comm a b, sub_self]
  · have hjet : d5RecordJet (m - 2) (d5Killing ξ) = d5RecordJet (m - 2) 0 := by
      funext v a b c d
      show constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl (d5Killing ξ) a b c d)) =
        constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl 0 a b c d))
      rw [hWK ξ, map_zero]
    show Paper.averagedProjection (TensorCurvature.tensor (d5RecordJet (m - 2) (d5Killing ξ))) = 0
    rw [hjet]
    exact (hRL (m - 2)).map_zero

end ProjectiveTwistorEinsteinGerms.Cards
