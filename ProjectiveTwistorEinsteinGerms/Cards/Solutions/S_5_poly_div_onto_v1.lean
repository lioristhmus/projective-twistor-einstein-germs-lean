module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_div_onto
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_lap_onto
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_div_onto_v1.invsym (a b : Index) : metricInverse a b = metricInverse b a := by
  rw [metricInverse_eq_metric]
  exact metric_symmetric a b

theorem S_5_poly_div_onto_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_poly_div_onto_v1.mem_symTF (k : ℕ) (X : D5Tensor) :
    X ∈ d5SymTF k ↔ (∀ a b, X a b ∈ d5Hom k) ∧ (∀ a b, X a b = X b a) ∧ d5Trace X = 0 := by
  simp only [d5SymTF, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, and_assoc]
  exact Iff.rfl

theorem S_5_poly_div_onto_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_poly_div_onto_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_poly_div_onto_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c f) := by
  show d5Trace (d5Hess f) = _
  rw [S_5_poly_div_onto_v1.trace_apply]
  rfl

theorem S_5_poly_div_onto_v1.trace_eta (p : D5Poly) :
    d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
  rw [S_5_poly_div_onto_v1.trace_apply]
  show ∑ a, ∑ d, metricInverse a d • (metric a d • p) = (4 : ℂ) • p
  have hd : ∀ a, ∑ d, metricInverse a d * metric a d = 1 := by
    intro a
    have h1 : ∑ x, metricInverse x a * metric x a = 1 := by
      simpa using S_5_poly_div_onto_v1.delta a a
    rw [← h1]
    exact Finset.sum_congr rfl fun d _ => by
      rw [S_5_poly_div_onto_v1.invsym a d, metric_symmetric a d]
  simp_rw [smul_smul, ← Finset.sum_smul, hd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

theorem S_5_poly_div_onto_v1.div_eta (g : D5Poly) (b : Index) :
    d5Div (d5EtaMul g) b = pderiv b g := by
  rw [S_5_poly_div_onto_v1.div_apply]
  show ∑ a, ∑ c, metricInverse a c • pderiv c (metric a b • g) = _
  simp_rw [Derivation.map_smul, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, S_5_poly_div_onto_v1.delta, ite_smul, one_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_poly_div_onto_v1 (hLO : T_5_poly_lap_onto) (hPD : T_5_poly_pderiv_hom) :
    T_5_poly_div_onto := by
  intro n α hα
  choose ξ hξ hΔ using fun b => hLO n (α b) (hα b)
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : D5Poly, ψ = ∑ c, ∑ e, metricInverse c e • pderiv e (ξ c) :=
    ⟨_, rfl⟩
  have hψ : ψ ∈ d5Hom (n + 1) := by
    rw [hψdef]
    refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun e _ =>
      Submodule.smul_mem _ _ ?_
    have h := (hPD (n + 2) e (ξ c) (hξ c)).1
    rwa [show n + 2 - 1 = n + 1 by omega] at h
  obtain ⟨f, hf, hΔf⟩ := hLO (n + 1) ((-(2 / 3) : ℂ) • ψ) (Submodule.smul_mem _ _ hψ)
  let G : D5Tensor := fun a b => pderiv a (ξ b) + pderiv b (ξ a)
  let Y : D5Tensor := G + d5Hess f
  have hYhom : ∀ a b, Y a b ∈ d5Hom (n + 1) := by
    intro a b
    have h1 := (hPD (n + 2) a (ξ b) (hξ b)).1
    have h2 := (hPD (n + 2) b (ξ a) (hξ a)).1
    have h3 := (hPD (n + 3 - 1) a _ (hPD (n + 3) b f hf).1).1
    rw [show n + 2 - 1 = n + 1 by omega] at h1 h2
    rw [show n + 3 - 1 - 1 = n + 1 by omega] at h3
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
  have hYsym : ∀ a b, Y a b = Y b a := by
    intro a b
    show pderiv a (ξ b) + pderiv b (ξ a) + pderiv a (pderiv b f) =
      pderiv b (ξ a) + pderiv a (ξ b) + pderiv b (pderiv a f)
    rw [add_comm (pderiv a (ξ b)), pderiv_comm a b]
  have hYtr : d5Trace Y = (2 : ℂ) • ψ + d5Lap f := by
    rw [map_add]
    have e1 : d5Trace G = (2 : ℂ) • ψ := by
      rw [S_5_poly_div_onto_v1.trace_apply, two_smul]
      show ∑ a, ∑ b, metricInverse a b • (pderiv a (ξ b) + pderiv b (ξ a)) = ψ + ψ
      simp only [smul_add, Finset.sum_add_distrib]
      rw [hψdef]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by
        rw [S_5_poly_div_onto_v1.invsym e c]
    rw [e1]
    rfl
  have hYdiv : ∀ b, d5Div Y b = α b + pderiv b ψ + pderiv b (d5Lap f) := by
    intro b
    rw [← hΔ b, S_5_poly_div_onto_v1.div_apply, S_5_poly_div_onto_v1.lap_apply,
      S_5_poly_div_onto_v1.lap_apply, hψdef]
    show ∑ a, ∑ c, metricInverse a c •
        pderiv c (pderiv a (ξ b) + pderiv b (ξ a) + pderiv a (pderiv b f)) = _
    simp only [map_add, map_sum, Derivation.map_smul, smul_add, Finset.sum_add_distrib]
    have h1 : ∀ a c, pderiv c (pderiv a (ξ b)) = pderiv a (pderiv c (ξ b)) := fun a c =>
      pderiv_comm c a _
    have h2 : ∀ a c, pderiv c (pderiv b (ξ a)) = pderiv b (pderiv c (ξ a)) := fun a c =>
      pderiv_comm c b _
    have h3 : ∀ a c, pderiv c (pderiv a (pderiv b f)) = pderiv b (pderiv a (pderiv c f)) :=
      fun a c => by rw [pderiv_comm a b, pderiv_comm c b, pderiv_comm c a]
    simp only [h1, h2, h3]
  refine ⟨d5TF Y, ?_, ?_⟩
  · refine (S_5_poly_div_onto_v1.mem_symTF _ _).mpr ⟨fun a b => ?_, fun a b => ?_, ?_⟩
    · show Y a b - (1 / 4 : ℂ) • (metric a b • d5Trace Y) ∈ d5Hom (n + 1)
      refine Submodule.sub_mem _ (hYhom a b) (Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ ?_))
      rw [S_5_poly_div_onto_v1.trace_apply]
      exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (hYhom a b)
    · show Y a b - (1 / 4 : ℂ) • (metric a b • d5Trace Y) =
        Y b a - (1 / 4 : ℂ) • (metric b a • d5Trace Y)
      rw [hYsym a b, metric_symmetric a b]
    · show d5Trace (Y - (1 / 4 : ℂ) • d5EtaMul (d5Trace Y)) = 0
      rw [map_sub, map_smul, S_5_poly_div_onto_v1.trace_eta, smul_smul]
      norm_num
  · funext b
    show d5Div (Y - (1 / 4 : ℂ) • d5EtaMul (d5Trace Y)) b = α b
    rw [map_sub, map_smul]
    show d5Div Y b - (1 / 4 : ℂ) • d5Div (d5EtaMul (d5Trace Y)) b = α b
    rw [hYdiv, S_5_poly_div_onto_v1.div_eta, hYtr, hΔf, map_add, Derivation.map_smul,
      Derivation.map_smul]
    module

end ProjectiveTwistorEinsteinGerms.Cards
