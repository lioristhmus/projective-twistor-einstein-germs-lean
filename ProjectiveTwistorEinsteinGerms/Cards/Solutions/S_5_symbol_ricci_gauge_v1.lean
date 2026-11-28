module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_ricci_gauge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_contracted_bianchi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_schouten_eta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_euler
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom

/-!
`𝖯(h)° = Hess₀ f`. With `h₁ = h + (2f) η`, `𝖯(h₁)° = 0` (`𝖯(gη)° = −½ Hess₀ g`), i.e.
`𝖱(h₁) = ¼ T η` with `T = tr 𝖱(h₁)`. Contracted Bianchi gives `¼ dT = ½ dT`, so `dT = 0`.
For `m ≥ 3` Euler gives `T = 0`; for `m = 2`, `T = t` is constant and `𝖱(q η) = −6 η`
(`q = η_ab x^a x^b`), so `g = 2f + (t/24) q`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_ricci_gauge_v1.trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

theorem S_5_symbol_ricci_gauge_v1.ricci_apply (h : D5Tensor) (b c : Index) :
    d5LinRicci h b c = ∑ a, ∑ d, metricInverse a d • d5LinRiemann h a b c d := by
  simp [d5LinRicci, d5Ev4, d5Ev2, d5Ev1]

theorem S_5_symbol_ricci_gauge_v1.div_apply (X : D5Tensor) (b : Index) :
    d5Div X b = ∑ a, ∑ c, metricInverse a c • pderiv c (X a b) := by
  simp [d5Div, d5Ev2, d5Ev1, d5PD]

theorem S_5_symbol_ricci_gauge_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c f) := by
  show d5Trace (d5Hess f) = _
  rw [S_5_symbol_ricci_gauge_v1.trace_apply]
  rfl

theorem S_5_symbol_ricci_gauge_v1.delta (c b : Index) :
    ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a c]

theorem S_5_symbol_ricci_gauge_v1.deltaR (a b : Index) :
    ∑ d, metricInverse a d * metric b d = if a = b then 1 else 0 := by
  rw [← S_5_symbol_ricci_gauge_v1.delta a b]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [metricInverse_eq_metric, metric_symmetric a d, metric_symmetric b d]

theorem S_5_symbol_ricci_gauge_v1.contract1 (F : Index → D5Poly) (b : Index) :
    ∑ a, ∑ d, metricInverse a d • (metric b d • F a) = F b := by
  simp_rw [smul_smul, ← Finset.sum_smul, S_5_symbol_ricci_gauge_v1.deltaR]
  simp

theorem S_5_symbol_ricci_gauge_v1.contract2 (F : Index → D5Poly) (c : Index) :
    ∑ a, ∑ d, metricInverse a d • (metric a c • F d) = F c := by
  simp_rw [smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, S_5_symbol_ricci_gauge_v1.delta]
  simp

theorem S_5_symbol_ricci_gauge_v1.contract3 (x : D5Poly) :
    ∑ a, ∑ d, metricInverse a d • (metric a d • x) = (4 : ℂ) • x := by
  simp_rw [smul_smul, ← Finset.sum_smul, S_5_symbol_ricci_gauge_v1.deltaR]
  norm_num

theorem S_5_symbol_ricci_gauge_v1.trace_eta (p : D5Poly) :
    d5Trace (d5EtaMul p) = (4 : ℂ) • p := by
  rw [S_5_symbol_ricci_gauge_v1.trace_apply]
  exact S_5_symbol_ricci_gauge_v1.contract3 p

theorem S_5_symbol_ricci_gauge_v1.ricci_eta (g : D5Poly) :
    d5LinRicci (d5EtaMul g) = -(d5Hess g) - (1 / 2 : ℂ) • d5EtaMul (d5Lap g) := by
  funext b c
  rw [S_5_symbol_ricci_gauge_v1.ricci_apply]
  show _ = -(MvPolynomial.pderiv b (MvPolynomial.pderiv c g)) -
    (1 / 2 : ℂ) • (metric b c • d5Lap g)
  have hR : ∀ a d, metricInverse a d • d5LinRiemann (d5EtaMul g) a b c d =
      (1 / 2 : ℂ) •
        (metricInverse a d • (metric b d • MvPolynomial.pderiv a (MvPolynomial.pderiv c g)) +
          metricInverse a d • (metric a c • MvPolynomial.pderiv b (MvPolynomial.pderiv d g)) -
          metricInverse a d • (metric b c • MvPolynomial.pderiv a (MvPolynomial.pderiv d g)) -
          metricInverse a d • (metric a d • MvPolynomial.pderiv b (MvPolynomial.pderiv c g))) := by
    intro a d
    show metricInverse a d • ((1 / 2 : ℂ) •
      (MvPolynomial.pderiv a (MvPolynomial.pderiv c (metric b d • g)) +
        MvPolynomial.pderiv b (MvPolynomial.pderiv d (metric a c • g)) -
        MvPolynomial.pderiv a (MvPolynomial.pderiv d (metric b c • g)) -
        MvPolynomial.pderiv b (MvPolynomial.pderiv c (metric a d • g)))) = _
    simp only [Derivation.map_smul]
    rw [smul_comm (metricInverse a d) (1 / 2 : ℂ)]
    simp only [smul_add, smul_sub]
  have e3 : ∑ a, ∑ d, metricInverse a d •
      (metric b c • MvPolynomial.pderiv a (MvPolynomial.pderiv d g)) =
        metric b c • d5Lap g := by
    rw [S_5_symbol_ricci_gauge_v1.lap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => smul_comm _ _ _
  simp_rw [hR, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ d, metricInverse a d •
      (metric b d • MvPolynomial.pderiv a (MvPolynomial.pderiv c g)) =
        MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    S_5_symbol_ricci_gauge_v1.contract1 (fun a => MvPolynomial.pderiv a
      (MvPolynomial.pderiv c g)) b
  have e2 : ∑ a, ∑ d, metricInverse a d •
      (metric a c • MvPolynomial.pderiv b (MvPolynomial.pderiv d g)) =
        MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    S_5_symbol_ricci_gauge_v1.contract2 (fun d => MvPolynomial.pderiv b
      (MvPolynomial.pderiv d g)) c
  have e4 : ∑ a, ∑ d, metricInverse a d •
      (metric a d • MvPolynomial.pderiv b (MvPolynomial.pderiv c g)) =
        (4 : ℂ) • MvPolynomial.pderiv b (MvPolynomial.pderiv c g) :=
    S_5_symbol_ricci_gauge_v1.contract3 _
  rw [e1, e2, e3, e4]
  module

theorem S_5_symbol_ricci_gauge_v1.div_eta (T : D5Poly) (b : Index) :
    d5Div (d5EtaMul T) b = d5PD b T := by
  rw [S_5_symbol_ricci_gauge_v1.div_apply]
  have e : ∀ a c, metricInverse a c • pderiv c (d5EtaMul T a b) =
      metricInverse a c • (metric a b • pderiv c T) := by
    intro a c
    show metricInverse a c • pderiv c (metric a b • T) = _
    rw [Derivation.map_smul]
  simp_rw [e]
  exact S_5_symbol_ricci_gauge_v1.contract2 (fun d => pderiv d T) b

/-- `q = η_ab x^a x^b`. -/
def S_5_symbol_ricci_gauge_v1.q : D5Poly :=
  ∑ a, (X a : D5Poly) * ∑ b, metric a b • (X b : D5Poly)

theorem S_5_symbol_ricci_gauge_v1.pd_lin (a : Index) (H : Index → D5Poly) :
    pderiv a (∑ q, (X q : D5Poly) * H q) = H a + ∑ q, (X q : D5Poly) * pderiv a (H q) := by
  simp only [map_sum, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_symbol_ricci_gauge_v1.pd_y (c a : Index) :
    pderiv c (∑ b, metric a b • (X b : D5Poly)) = metric a c • (1 : D5Poly) := by
  simp only [map_sum, Derivation.map_smul, pderiv_X, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_symbol_ricci_gauge_v1.pd_q (c : Index) :
    pderiv c S_5_symbol_ricci_gauge_v1.q = (2 : ℂ) • ∑ b, metric c b • (X b : D5Poly) := by
  unfold S_5_symbol_ricci_gauge_v1.q
  rw [S_5_symbol_ricci_gauge_v1.pd_lin]
  simp only [S_5_symbol_ricci_gauge_v1.pd_y, mul_smul_comm, mul_one]
  rw [two_smul]
  exact congrArg (fun z => ∑ b, metric c b • (X b : D5Poly) + z)
    (Finset.sum_congr rfl fun a _ => by rw [metric_symmetric a c])

theorem S_5_symbol_ricci_gauge_v1.hess_q :
    d5Hess S_5_symbol_ricci_gauge_v1.q = (2 : ℂ) • d5EtaMul (1 : D5Poly) := by
  funext d c
  show pderiv d (pderiv c S_5_symbol_ricci_gauge_v1.q) = (2 : ℂ) • (metric d c • (1 : D5Poly))
  rw [S_5_symbol_ricci_gauge_v1.pd_q, Derivation.map_smul, S_5_symbol_ricci_gauge_v1.pd_y,
    metric_symmetric c d]

theorem S_5_symbol_ricci_gauge_v1.ricci_q :
    d5LinRicci (d5EtaMul S_5_symbol_ricci_gauge_v1.q) = (-6 : ℂ) • d5EtaMul (1 : D5Poly) := by
  have hL : d5Lap S_5_symbol_ricci_gauge_v1.q = (8 : ℂ) • (1 : D5Poly) := by
    show d5Trace (d5Hess S_5_symbol_ricci_gauge_v1.q) = _
    rw [S_5_symbol_ricci_gauge_v1.hess_q, map_smul, S_5_symbol_ricci_gauge_v1.trace_eta,
      smul_smul]
    norm_num
  rw [S_5_symbol_ricci_gauge_v1.ricci_eta, S_5_symbol_ricci_gauge_v1.hess_q, hL, map_smul]
  module

theorem S_5_symbol_ricci_gauge_v1.q_hom : S_5_symbol_ricci_gauge_v1.q ∈ d5Hom 2 := by
  unfold S_5_symbol_ricci_gauge_v1.q
  refine Submodule.sum_mem _ fun a _ => ?_
  have hy : (∑ b, metric a b • (X b : D5Poly)).IsHomogeneous 1 :=
    Submodule.sum_mem (d5Hom 1) fun b _ => Submodule.smul_mem _ _ (isHomogeneous_X ℂ b)
  exact (isHomogeneous_X ℂ a).mul hy

theorem S_5_symbol_ricci_gauge_v1.pd2 (hPD : T_5_poly_pderiv_hom) (m : ℕ) (p : D5Poly)
    (hp : p ∈ d5Hom m) (a c : Index) : d5PD a (d5PD c p) ∈ d5Hom (m - 2) := by
  have h := (hPD (m - 1) a _ (hPD m c p hp).1).1
  rw [show m - 1 - 1 = m - 2 by omega] at h
  exact h

theorem S_5_symbol_ricci_gauge_v1.riem_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ) (X : D5Tensor)
    (hX : ∀ a b, X a b ∈ d5Hom m) (a b c d : Index) :
    d5LinRiemann X a b c d ∈ d5Hom (m - 2) := by
  show (1 / 2 : ℂ) • (d5PD a (d5PD c (X b d)) + d5PD b (d5PD d (X a c)) -
    d5PD a (d5PD d (X b c)) - d5PD b (d5PD c (X a d))) ∈ d5Hom (m - 2)
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_)
  · exact S_5_symbol_ricci_gauge_v1.pd2 hPD m _ (hX b d) a c
  · exact S_5_symbol_ricci_gauge_v1.pd2 hPD m _ (hX a c) b d
  · exact S_5_symbol_ricci_gauge_v1.pd2 hPD m _ (hX b c) a d
  · exact S_5_symbol_ricci_gauge_v1.pd2 hPD m _ (hX a d) b c

theorem S_5_symbol_ricci_gauge_v1.trace_ricci_hom (hPD : T_5_poly_pderiv_hom) (m : ℕ)
    (X : D5Tensor) (hX : ∀ a b, X a b ∈ d5Hom m) :
    d5Trace (d5LinRicci X) ∈ d5Hom (m - 2) := by
  rw [S_5_symbol_ricci_gauge_v1.trace_apply]
  refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ =>
    Submodule.smul_mem _ _ ?_
  rw [S_5_symbol_ricci_gauge_v1.ricci_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun d _ =>
    Submodule.smul_mem _ _ (S_5_symbol_ricci_gauge_v1.riem_hom hPD m X hX a b c d)

/-- `𝖯(X)° = 0` forces `𝖱(X) = ¼ (tr 𝖱(X)) η`. -/
theorem S_5_symbol_ricci_gauge_v1.ricci_pure (X : D5Tensor) (hTF : d5SchoutenTF X = 0) :
    d5LinRicci X = (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5LinRicci X)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = d5LinRicci X := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = d5Trace R := ⟨_, rfl⟩
  rw [← hR, ← hT]
  have h0 : (1 / 2 : ℂ) • (R - (1 / 6 : ℂ) • d5EtaMul T) - (1 / 4 : ℂ) •
      d5EtaMul (d5Trace ((1 / 2 : ℂ) • (R - (1 / 6 : ℂ) • d5EtaMul T))) = 0 := by
    rw [hT, hR]
    exact hTF
  simp only [map_smul, map_sub, S_5_symbol_ricci_gauge_v1.trace_eta, ← hT] at h0
  linear_combination (norm := module) (2 : ℂ) • h0

theorem S_5_symbol_ricci_gauge_v1 (hCB : T_5_poly_contracted_bianchi)
    (hSE : T_5_poly_schouten_eta) (hEul : T_5_poly_euler) (hPD : T_5_poly_pderiv_hom) :
    T_5_symbol_ricci_gauge := by
  intro m hm h hh hs hP
  obtain ⟨f, hf, hfe⟩ := Submodule.mem_map.mp hP
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : D5Tensor, h₁ = h + d5EtaMul ((2 : ℂ) • f) := ⟨_, rfl⟩
  have hsym₁ : ∀ a b, h₁ a b = h₁ b a := by
    intro a b
    rw [hh₁]
    show h a b + metric a b • ((2 : ℂ) • f) = h b a + metric b a • ((2 : ℂ) • f)
    rw [hs a b, metric_symmetric a b]
  have hhom₁ : ∀ a b, h₁ a b ∈ d5Hom m := by
    intro a b
    rw [hh₁]
    show h a b + metric a b • ((2 : ℂ) • f) ∈ d5Hom m
    exact Submodule.add_mem _ (hh a b) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hf))
  have hTF : d5SchoutenTF h₁ = 0 := by
    rw [hh₁, map_add, hSE ((2 : ℂ) • f), ← hfe, map_smul]
    module
  obtain ⟨T, hT⟩ : ∃ T, T = d5Trace (d5LinRicci h₁) := ⟨_, rfl⟩
  have hRic : d5LinRicci h₁ = (1 / 4 : ℂ) • d5EtaMul T := by
    rw [hT]
    exact S_5_symbol_ricci_gauge_v1.ricci_pure h₁ hTF
  have hdT : ∀ b, d5PD b T = 0 := by
    intro b
    have h1 := hCB h₁ hsym₁ b
    rw [← hT, hRic, map_smul, Pi.smul_apply, S_5_symbol_ricci_gauge_v1.div_eta] at h1
    linear_combination (norm := module) (-4 : ℂ) • h1
  have hThom : T ∈ d5Hom (m - 2) := by
    rw [hT]
    exact S_5_symbol_ricci_gauge_v1.trace_ricci_hom hPD m h₁ hhom₁
  rcases Nat.lt_or_ge 2 m with hm3 | hm2
  · have hE := hEul (m - 2) T hThom
    simp only [hdT, mul_zero, Finset.sum_const_zero] at hE
    have hne : ((m - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hT0 : T = 0 := by
      calc T = (((m - 2 : ℕ) : ℂ))⁻¹ • (((m - 2 : ℕ) : ℂ) • T) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = 0 := by rw [← hE, smul_zero]
    refine ⟨(2 : ℂ) • f, Submodule.smul_mem _ _ hf, ?_⟩
    rw [← hh₁, hRic, hT0, map_zero, smul_zero]
  · have hm2' : m = 2 := by omega
    rw [hm2', Nat.sub_self] at hThom
    have hT' : T.IsHomogeneous 0 := hThom
    have hTc : T = C (T.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous Index).mpr hT')
    obtain ⟨t, ht⟩ : ∃ t : ℂ, T = t • (1 : D5Poly) := ⟨T.coeff 0, by
      rw [← C_eq_smul_one]
      exact hTc⟩
    refine ⟨(2 : ℂ) • f + (t / 24) • S_5_symbol_ricci_gauge_v1.q, ?_, ?_⟩
    · refine Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ ?_)
      rw [hm2']
      exact S_5_symbol_ricci_gauge_v1.q_hom
    · have e : h + d5EtaMul ((2 : ℂ) • f + (t / 24) • S_5_symbol_ricci_gauge_v1.q) =
          h₁ + (t / 24) • d5EtaMul S_5_symbol_ricci_gauge_v1.q := by
        rw [hh₁]
        simp only [map_add, map_smul]
        abel
      rw [e, map_add, map_smul, hRic, S_5_symbol_ricci_gauge_v1.ricci_q, ht, map_smul]
      module

end ProjectiveTwistorEinsteinGerms.Cards
