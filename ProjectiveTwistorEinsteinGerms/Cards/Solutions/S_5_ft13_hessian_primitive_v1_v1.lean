module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_hessian_primitive_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Topology BigOperators

private class FT13HessPrimCtx : Prop where
  u1 : T_5_poly_pderiv_hom
  u2 : T_6_jet_amp_coeff_circle
  u3 : T_holo_osgood
  u4 : T_holo_series_differentiable
  u5 : T_holo_series_fderiv

private abbrev C_5_poly_pderiv_hom [h : FT13HessPrimCtx] : T_5_poly_pderiv_hom := h.u1
private abbrev C_6_jet_amp_coeff_circle [h : FT13HessPrimCtx] : T_6_jet_amp_coeff_circle := h.u2
private abbrev C_holo_osgood [h : FT13HessPrimCtx] : T_holo_osgood := h.u3
private abbrev C_holo_series_differentiable [h : FT13HessPrimCtx] : T_holo_series_differentiable := h.u4
private abbrev C_holo_series_fderiv [h : FT13HessPrimCtx] : T_holo_series_fderiv := h.u5



/-! ### Part 1: Polynomial divergence identity, Euler's theorem, and explicit `Hess₀` primitive -/

private theorem hp_pderiv_X (c a : Index) :
    MvPolynomial.pderiv c (MvPolynomial.X a : D5Poly) = if a = c then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.pderiv_monomial, Finsupp.single_apply]
  by_cases h : a = c
  · subst h
    simp
  · simp [h]

/-- Partial derivatives on `D5Poly` commute. -/
private theorem ft13_pderiv_comm (a b : Index) (p : D5Poly) :
    d5PD a (d5PD b p) = d5PD b (d5PD a p) := by
  change MvPolynomial.pderiv a (MvPolynomial.pderiv b p) =
    MvPolynomial.pderiv b (MvPolynomial.pderiv a p)
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hab : a = b
  · subst hab
    rfl
  · rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
      MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
    have hsub : d - Finsupp.single b 1 - Finsupp.single a 1 =
        d - Finsupp.single a 1 - Finsupp.single b 1 := by
      ext k
      simp only [Finsupp.tsub_apply]
      exact Nat.sub_right_comm _ _ _
    have hda : (d - Finsupp.single b 1 : Index →₀ ℕ) a = d a := by
      simp [Finsupp.tsub_apply, Ne.symm hab]
    have hdb : (d - Finsupp.single a 1 : Index →₀ ℕ) b = d b := by
      simp [Finsupp.tsub_apply, hab]
    rw [hsub, hda, hdb]
    congr 1
    ring

/-- Euler's homogeneous function theorem on `d5Hom k`. -/
private theorem ft13_euler_poly {k : ℕ} {p : D5Poly} (hp : p ∈ d5Hom k) :
    ∑ b : Index, MvPolynomial.X b * d5PD b p = (k : ℂ) • p := by
  have hp' : p.IsHomogeneous k := hp
  rw [p.as_sum, Finset.smul_sum]
  have hswap : (∑ b : Index,
        MvPolynomial.X b * d5PD b (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d))) =
      ∑ d ∈ p.support, ∑ b : Index,
        MvPolynomial.X b * d5PD b (MvPolynomial.monomial d (p.coeff d)) := by
    simp only [map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d.degree = k := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hd) (hp'.coeff_eq_zero hne)
  have hterm : ∀ b : Index,
      MvPolynomial.X b * d5PD b (MvPolynomial.monomial d (p.coeff d)) =
        (d b : ℂ) • MvPolynomial.monomial d (p.coeff d) := fun b => by
    change MvPolynomial.X b * MvPolynomial.pderiv b (MvPolynomial.monomial d (p.coeff d)) = _
    rw [MvPolynomial.X, MvPolynomial.pderiv_monomial, MvPolynomial.monomial_mul_monomial]
    rcases Nat.eq_zero_or_pos (d b) with h0 | hpos
    · simp [h0]
    · have hle : Finsupp.single b 1 ≤ d := Finsupp.single_le_iff.mpr hpos
      rw [add_tsub_cancel_of_le hle, one_mul, Algebra.smul_def]
      change MvPolynomial.monomial d (p.coeff d * (d b : ℂ)) =
        MvPolynomial.monomial 0 (d b : ℂ) * MvPolynomial.monomial d (p.coeff d)
      rw [MvPolynomial.monomial_mul_monomial, zero_add, mul_comm]
  simp only [hterm, ← Finset.sum_smul]
  have hsum_deg : (∑ b : Index, (d b : ℂ)) = (k : ℂ) := by
    have hd_sum : d.degree = ∑ b : Index, d b :=
      Finsupp.sum_fintype d (fun _ n => n) (fun _ => rfl)
    rw [← hdeg, hd_sum, Nat.cast_sum]
  rw [hsum_deg]

/-- Second-order Euler identity on `d5Hom (k + 2)`. -/
private theorem ft13_euler_poly_second [FT13HessPrimCtx] {k : ℕ} {p : D5Poly} (hp : p ∈ d5Hom (k + 2)) :
    ∑ a : Index, ∑ b : Index, MvPolynomial.X a * MvPolynomial.X b * d5Hess p a b =
      ((k + 1 : ℂ) * (k + 2 : ℂ)) • p := by
  have hinner : ∀ a : Index,
      (∑ b : Index, MvPolynomial.X a * MvPolynomial.X b * d5Hess p a b) =
        (k + 1 : ℂ) • (MvPolynomial.X a * d5PD a p) := fun a => by
    have hpa : d5PD a p ∈ d5Hom (k + 1) := (C_5_poly_pderiv_hom (k + 2) a p hp).1
    have heul := ft13_euler_poly hpa
    have hrew : (∑ b : Index, MvPolynomial.X a * MvPolynomial.X b * d5Hess p a b) =
        MvPolynomial.X a * ∑ b : Index, MvPolynomial.X b * d5PD b (d5PD a p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change MvPolynomial.X a * MvPolynomial.X b * d5PD a (d5PD b p) = _
      rw [ft13_pderiv_comm a b p, mul_assoc]
    rw [hrew, heul, mul_smul_comm]
    push_cast
    rfl
  simp only [hinner, ← Finset.smul_sum, ft13_euler_poly hp, smul_smul]
  push_cast
  rfl

/-- `div (Hess f) = ∂ (Δ f)`. -/
private theorem ft13_div_hess (f : D5Poly) (b : Index) :
    d5Div (d5Hess f) b = d5PD b (d5Lap f) := by
  change (∑ a : Index, ∑ c : Index, FixedTangent.metricInverse a c • d5PD c (d5PD a (d5PD b f))) =
    d5PD b (∑ a : Index, ∑ c : Index, FixedTangent.metricInverse a c • d5PD a (d5PD c f))
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, ft13_pderiv_comm a b f, ft13_pderiv_comm c b (d5PD a f), ft13_pderiv_comm c a f]

/-- `div (g η) = ∂ g`. -/
private theorem ft13_div_etaMul (g : D5Poly) (b : Index) :
    d5Div (d5EtaMul g) b = d5PD b g := by
  change (∑ a : Index, ∑ c : Index,
    FixedTangent.metricInverse a c • d5PD c (FixedTangent.metric a b • g)) = d5PD b g
  simp only [map_smul, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ c : Index,
      (∑ a : Index, (FixedTangent.metricInverse a c * FixedTangent.metric a b) • d5PD c g) =
        if c = b then d5PD c g else 0 := fun c => by
    rw [← Finset.sum_smul]
    have hprod : (∑ a : Index, FixedTangent.metricInverse a c * FixedTangent.metric a b) =
        if c = b then 1 else 0 := by
      have hmul := congrFun (congrFun FixedTangent.metric_mul_self c) b
      have hrew : (∑ a : Index, FixedTangent.metricInverse a c * FixedTangent.metric a b) =
          (FixedTangent.metric * FixedTangent.metric) c b := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_symmetric a c]
      rw [hrew, hmul, Matrix.one_apply]
    rw [hprod]
    split_ifs <;> simp
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Core identity: `div (Hess₀ f) = (3/4) • ∂ (Δ f)`. -/
private theorem ft13_div_hess0 (f : D5Poly) (b : Index) :
    d5Div (d5Hess0 f) b = (3 / 4 : ℂ) • d5PD b (d5Lap f) := by
  have hdef : d5Hess0 f = d5Hess f - (1 / 4 : ℂ) • d5EtaMul (d5Lap f) := rfl
  rw [hdef, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, ft13_div_hess, ft13_div_etaMul]
  have h1 : d5PD b (d5Lap f) - (1 / 4 : ℂ) • d5PD b (d5Lap f) =
      ((1 : ℂ) - 1 / 4) • d5PD b (d5Lap f) := by
    rw [sub_smul, one_smul]
  rw [h1]
  norm_num

private theorem hp_lap_hom [FT13HessPrimCtx] {r : ℕ} {f : D5Poly} (hf : f ∈ d5Hom (r + 2)) :
    d5Lap f ∈ d5Hom r := by
  change (∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b • d5PD a (d5PD b f)) ∈ d5Hom r
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
  have hb : d5PD b f ∈ d5Hom (r + 1) := (C_5_poly_pderiv_hom (r + 2) b f hf).1
  exact (C_5_poly_pderiv_hom (r + 1) a (d5PD b f) hb).1

/-- Explicit reconstruction of `Δ f` from `d5Hess0 f` for homogeneous `f ∈ d5Hom (r + 2)` (`r ≠ 0`). -/
private theorem ft13_lap_of_hess0 [FT13HessPrimCtx] {r : ℕ} (hr : r ≠ 0) {f : D5Poly} (hf : f ∈ d5Hom (r + 2)) :
    d5Lap f = ((4 : ℂ) / (3 * (r : ℂ))) • ∑ b : Index, MvPolynomial.X b * d5Div (d5Hess0 f) b := by
  have hsum : (∑ b : Index, MvPolynomial.X b * d5Div (d5Hess0 f) b) =
      ((3 / 4 : ℂ) * (r : ℂ)) • d5Lap f := by
    have hrew : (∑ b : Index, MvPolynomial.X b * d5Div (d5Hess0 f) b) =
        (3 / 4 : ℂ) • ∑ b : Index, MvPolynomial.X b * d5PD b (d5Lap f) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ft13_div_hess0, mul_smul_comm]
    rw [hrew, ft13_euler_poly (hp_lap_hom hf), smul_smul]
  rw [hsum, smul_smul]
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hcoeff : (4 : ℂ) / (3 * (r : ℂ)) * ((3 / 4 : ℂ) * (r : ℂ)) = 1 := by
    field_simp [hrC]
  rw [hcoeff, one_smul]

private def hpEtaQuad : D5Poly :=
  ∑ a : Index, ∑ b : Index,
    MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a * MvPolynomial.X b

private theorem hp_etaQuad_hom : hpEtaQuad ∈ d5Hom 2 := by
  refine Submodule.sum_mem (d5Hom 2) fun a _ => Submodule.sum_mem (d5Hom 2) fun b _ => ?_
  change (MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a * MvPolynomial.X b : D5Poly).IsHomogeneous 2
  simpa using ((MvPolynomial.isHomogeneous_C Index (FixedTangent.metric a b)).mul
    (MvPolynomial.isHomogeneous_X ℂ a)).mul (MvPolynomial.isHomogeneous_X ℂ b)

private theorem hp_hess_etaQuad : d5Hess hpEtaQuad = d5EtaMul 2 := by
  have hp1 : ∀ c : Index,
      d5PD c hpEtaQuad =
        (2 : ℂ) • ∑ b : Index, MvPolynomial.C (FixedTangent.metric c b) * MvPolynomial.X b := by
    intro c
    change MvPolynomial.pderiv c hpEtaQuad = _
    unfold hpEtaQuad
    rw [map_sum]
    have hterm : ∀ a b : Index,
        MvPolynomial.pderiv c
            (MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a * MvPolynomial.X b) =
          (if b = c then MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a else 0) +
          (if a = c then MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X b else 0) := by
      intro a b
      rw [Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_C, hp_pderiv_X, hp_pderiv_X]
      simp only [smul_eq_mul, mul_zero, add_zero]
      split_ifs <;> ring
    simp only [map_sum, hterm, Finset.sum_add_distrib]
    have h1 : (∑ a : Index, ∑ b : Index,
          if b = c then MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X a else 0) =
        ∑ b : Index, MvPolynomial.C (FixedTangent.metric c b) * MvPolynomial.X b := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => by rw [FixedTangent.metric_symmetric b c]
    have h2 : (∑ a : Index, ∑ b : Index,
          if a = c then MvPolynomial.C (FixedTangent.metric a b) * MvPolynomial.X b else 0) =
        ∑ b : Index, MvPolynomial.C (FixedTangent.metric c b) * MvPolynomial.X b := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  funext a b
  show d5PD a (d5PD b hpEtaQuad) = FixedTangent.metric a b • (2 : D5Poly)
  rw [hp1 b, map_smul, map_sum]
  have hterm : ∀ k : Index,
      d5PD a (MvPolynomial.C (FixedTangent.metric b k) * MvPolynomial.X k) =
        if k = a then MvPolynomial.C (FixedTangent.metric b k) else 0 := by
    intro k
    change MvPolynomial.pderiv a (MvPolynomial.C (FixedTangent.metric b k) * MvPolynomial.X k) = _
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, hp_pderiv_X]
    simp only [smul_eq_mul, mul_zero, add_zero]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    FixedTangent.metric_symmetric b a]
  rw [Algebra.smul_def, Algebra.smul_def]
  change MvPolynomial.C (2 : ℂ) * MvPolynomial.C (FixedTangent.metric a b) =
    MvPolynomial.C (FixedTangent.metric a b) * (2 : D5Poly)
  have h2 : (2 : D5Poly) = MvPolynomial.C (2 : ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    ring
  rw [h2, mul_comm]

private theorem hp_trace_metric :
    ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * FixedTangent.metric a b = (4 : ℂ) := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metricInverse,
    FixedTangent.metric, FixedTangent.epsilonUpper, FixedTangent.epsilonLower]

private theorem hp_hess0_etaQuad : d5Hess0 hpEtaQuad = 0 := by
  show d5TF (d5Hess hpEtaQuad) = 0
  rw [hp_hess_etaQuad]
  have hev : ∀ a b, d5Ev2 a b (d5EtaMul (2 : D5Poly)) = FixedTangent.metric a b • (2 : D5Poly) :=
    fun _ _ => rfl
  have htr : d5Trace (d5EtaMul (2 : D5Poly)) = (4 : ℂ) • (2 : D5Poly) := by
    simp only [d5Trace, LinearMap.sum_apply, LinearMap.smul_apply, hev, smul_smul,
      ← Finset.sum_smul, hp_trace_metric]
  show d5EtaMul (2 : D5Poly) - (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5EtaMul 2)) = 0
  rw [htr, map_smul, smul_smul]
  norm_num

private theorem hp_lap_etaQuad : d5Lap hpEtaQuad = 8 := by
  show d5Trace (d5Hess hpEtaQuad) = 8
  rw [hp_hess_etaQuad]
  have hev : ∀ a b, d5Ev2 a b (d5EtaMul (2 : D5Poly)) = FixedTangent.metric a b • (2 : D5Poly) :=
    fun _ _ => rfl
  simp only [d5Trace, LinearMap.sum_apply, LinearMap.smul_apply, hev, smul_smul,
    ← Finset.sum_smul, hp_trace_metric]
  rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
  simp only [add_smul, one_smul]
  ring


/-- Explicit linear polynomial primitive of degree `r + 2` for `d5Hess0`. -/

private theorem hp_lapPoly_hom [FT13HessPrimCtx] {r : ℕ} {A : D5Tensor} (hA : ∀ a b, A a b ∈ d5Hom r) :
    ft13Hess0LapPoly r A ∈ d5Hom r := by
  unfold ft13Hess0LapPoly
  split_ifs with hr
  · exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => ?_)
    have hdiv : d5Div A b ∈ d5Hom (r - 1) := by
      change (∑ a : Index, ∑ c : Index, FixedTangent.metricInverse a c • d5PD c (A a b)) ∈ d5Hom (r - 1)
      exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ =>
        Submodule.smul_mem _ _ (C_5_poly_pderiv_hom r c (A a b) (hA a b)).1
    have hmul : (MvPolynomial.X b * d5Div A b : D5Poly).IsHomogeneous (1 + (r - 1)) :=
      (MvPolynomial.isHomogeneous_X ℂ b).mul hdiv
    have heq : 1 + (r - 1) = r := by omega
    rwa [heq] at hmul

/-- `ft13Hess0PrimitivePoly r A` is homogeneous of degree `r + 2` whenever `A` has degree `r`. -/
private theorem ft13_hess0PrimitivePoly_hom [FT13HessPrimCtx] {r : ℕ} {A : D5Tensor} (hA : ∀ a b, A a b ∈ d5Hom r) :
    ft13Hess0PrimitivePoly r A ∈ d5Hom (r + 2) := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
  have hterm : A a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r A) ∈ d5Hom r :=
    Submodule.add_mem _ (hA a b)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hp_lapPoly_hom hA)))
  have hmul : (MvPolynomial.X a * MvPolynomial.X b *
      (A a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r A)) : D5Poly).IsHomogeneous
        (1 + 1 + r) :=
    ((MvPolynomial.isHomogeneous_X ℂ a).mul (MvPolynomial.isHomogeneous_X ℂ b)).mul hterm
  have heq : 1 + 1 + r = r + 2 := by omega
  rwa [heq] at hmul

/-- Exact right inverse on every class-zero `A ∈ d5SymTF r`: `d5Hess0 (ft13Hess0PrimitivePoly r A.1) = A.1`. -/
private theorem ft13_hess0_primitivePoly [FT13HessPrimCtx] {r : ℕ} (A : d5SymTF r)
    (h0 : (Submodule.Quotient.mk A : D5Q (r + 2)) = 0) :
    d5Hess0 (ft13Hess0PrimitivePoly r A.1) = A.1 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, d5HessImage, Submodule.mem_map] at h0
  obtain ⟨f0, hf0_hom, hf0_eq⟩ := h0
  have hex : ∃ f ∈ d5Hom (r + 2), d5Hess0 f = A.1 ∧ d5Lap f = ft13Hess0LapPoly r A.1 := by
    by_cases hr : r = 0
    · subst hr
      have hlap0 : d5Lap f0 ∈ d5Hom 0 := hp_lap_hom hf0_hom
      have hC : d5Lap f0 = MvPolynomial.C ((d5Lap f0).coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          ((MvPolynomial.totalDegree_zero_iff_isHomogeneous Index).mpr hlap0)
      let c : ℂ := (d5Lap f0).coeff 0
      let f : D5Poly := f0 - ((1 / 8 : ℂ) * c) • hpEtaQuad
      refine ⟨f, Submodule.sub_mem _ hf0_hom (Submodule.smul_mem _ _ hp_etaQuad_hom), ?_, ?_⟩
      · simp only [f, map_sub, map_smul, hf0_eq, hp_hess0_etaQuad, smul_zero, sub_zero]
        rfl
      · simp only [f, ft13Hess0LapPoly, ↓reduceIte, map_sub, map_smul, hp_lap_etaQuad]
        rw [hC, Algebra.smul_def]
        change MvPolynomial.C c - MvPolynomial.C ((1 / 8 : ℂ) * c) * (8 : D5Poly) = 0
        have h8 : (8 : D5Poly) = MvPolynomial.C (8 : ℂ) := by
          rw [show (8 : ℂ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
          simp only [map_add, map_one]
          ring
        rw [h8, ← map_mul, ← map_sub]
        have hz : c - 1 / 8 * c * 8 = 0 := by ring
        rw [hz, map_zero]
    · refine ⟨f0, hf0_hom, hf0_eq, ?_⟩
      rw [ft13_lap_of_hess0 hr hf0_hom, hf0_eq]
      simp [ft13Hess0LapPoly, hr]
  obtain ⟨f, hf_hom, hf_hess0, hf_lap⟩ := hex
  have hfull : ∀ a b : Index,
      d5Hess f a b = A.1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r A.1) := by
    intro a b
    have hsub : d5Hess0 f a b =
        d5Hess f a b - (1 / 4 : ℂ) • (FixedTangent.metric a b • d5Lap f) := rfl
    rw [hf_hess0, hf_lap] at hsub
    exact eq_add_of_sub_eq hsub.symm
  have hfp : ft13Hess0PrimitivePoly r A.1 = f := by
    unfold ft13Hess0PrimitivePoly
    have hsum : (∑ a : Index, ∑ b : Index,
        MvPolynomial.X a * MvPolynomial.X b *
          (A.1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r A.1))) =
        ((r + 1 : ℂ) * (r + 2 : ℂ)) • f := by
      rw [← ft13_euler_poly_second hf_hom]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hfull a b]
    rw [hsum, smul_smul]
    have hnz : ((r + 1 : ℂ) * (r + 2 : ℂ)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero r)
        (by exact_mod_cast Nat.succ_ne_zero (r + 1))
    rw [inv_mul_cancel₀ hnz, one_smul]
  rw [hfp, hf_hess0]

/-! ### Part 2: Evaluation derivatives of polynomials on `HPt` -/

/-- Exact Fréchet derivative of polynomial evaluation `y ↦ eval y p` on `ℂ⁴`. -/
private theorem ft13_eval_hasFDerivAt (p : D5Poly) (x : HPt) :
    HasFDerivAt (fun y : HPt => MvPolynomial.eval y p)
      (∑ c : Index, MvPolynomial.eval x (d5PD c p) •
        (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ)) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ c : Index, MvPolynomial.eval x (d5PD c (MvPolynomial.C a)) •
        (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      ext v
      change MvPolynomial.eval x (MvPolynomial.pderiv c (MvPolynomial.C a)) * v c = 0
      rw [MvPolynomial.pderiv_C, map_zero, zero_mul]
    rw [h0]
    simpa only [MvPolynomial.eval_C] using hasFDerivAt_const a x
  | add p q hp hq =>
    have hsum : (∑ c : Index, MvPolynomial.eval x (d5PD c (p + q)) •
          (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ)) =
        (∑ c : Index, MvPolynomial.eval x (d5PD c p) •
          (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ)) +
        (∑ c : Index, MvPolynomial.eval x (d5PD c q) •
          (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ext v
      change MvPolynomial.eval x (d5PD c (p + q)) * v c =
        MvPolynomial.eval x (d5PD c p) * v c + MvPolynomial.eval x (d5PD c q) * v c
      rw [map_add, map_add, add_mul]
    rw [hsum]
    refine (hp.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, MvPolynomial.eval_add]
  | mul_X p a hp =>
    have hXa : HasFDerivAt (fun y : HPt => y a)
        (ContinuousLinearMap.proj a : HPt →L[ℂ] ℂ) x :=
      (ContinuousLinearMap.proj a : HPt →L[ℂ] ℂ).hasFDerivAt
    have hmul := hp.mul hXa
    have hL : (MvPolynomial.eval x p • (ContinuousLinearMap.proj a : HPt →L[ℂ] ℂ) +
        x a • ∑ c : Index, MvPolynomial.eval x (d5PD c p) •
          (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ)) =
        ∑ c : Index, MvPolynomial.eval x (d5PD c (p * MvPolynomial.X a)) •
          (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ) := by
      rw [Finset.smul_sum]
      have hterm : ∀ c : Index,
          MvPolynomial.eval x (d5PD c (p * MvPolynomial.X a)) •
            (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ) =
          (if a = c then MvPolynomial.eval x p •
            (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ) else 0) +
          (x a • (MvPolynomial.eval x (d5PD c p) •
            (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ))) := fun c => by
        ext v
        change MvPolynomial.eval x (MvPolynomial.pderiv c (p * MvPolynomial.X a)) * v c =
          ((if a = c then MvPolynomial.eval x p • (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ) else 0) +
            x a • (MvPolynomial.eval x (d5PD c p) • (ContinuousLinearMap.proj c : HPt →L[ℂ] ℂ))) v
        rw [Derivation.leibniz, hp_pderiv_X, smul_eq_mul, smul_eq_mul]
        split_ifs
        · change MvPolynomial.eval x (p * 1 + MvPolynomial.X a * MvPolynomial.pderiv c p) * v c =
            MvPolynomial.eval x p * v c + x a * (MvPolynomial.eval x (MvPolynomial.pderiv c p) * v c)
          rw [map_add, map_mul, map_mul, map_one, MvPolynomial.eval_X]
          ring
        · change MvPolynomial.eval x (p * 0 + MvPolynomial.X a * MvPolynomial.pderiv c p) * v c =
            0 + x a * (MvPolynomial.eval x (MvPolynomial.pderiv c p) * v c)
          rw [map_add, map_mul, map_mul, map_zero, MvPolynomial.eval_X]
          ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hL]
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.mul_apply, MvPolynomial.eval_mul, MvPolynomial.eval_X]

private theorem ft13_eval_differentiable (p : D5Poly) :
    Differentiable ℂ (fun y : HPt => MvPolynomial.eval y p) :=
  fun x => (ft13_eval_hasFDerivAt p x).differentiableAt

private theorem ft13_fderiv_eval_single (p : D5Poly) (x : HPt) (c : Index) :
    fderiv ℂ (fun y : HPt => MvPolynomial.eval y p) x (Pi.single c 1) =
      MvPolynomial.eval x (d5PD c p) := by
  rw [(ft13_eval_hasFDerivAt p x).fderiv, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ k : Index,
      (MvPolynomial.eval x (d5PD k p) •
        (ContinuousLinearMap.proj k : HPt →L[ℂ] ℂ)) (Pi.single c 1) =
      if k = c then MvPolynomial.eval x (d5PD k p) else 0 := fun k => by
    change MvPolynomial.eval x (d5PD k p) * (Pi.single c (1 : ℂ) : HPt) k = _
    rw [Pi.single_apply]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem hp_eval_hom_zero {m : ℕ} {p : D5Poly} (hp : p ∈ d5Hom (m + 1)) :
    MvPolynomial.eval (0 : HPt) p = 0 := by
  have hp' : p.IsHomogeneous (m + 1) := hp
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdeg : d.degree = m + 1 := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hd) (hp'.coeff_eq_zero hne)
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hd_ne
  rw [MvPolynomial.eval_monomial]
  have hprod : (∏ i ∈ d.support, (0 : HPt) i ^ d i) = 0 :=
    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ha) (zero_pow ha)
  change p.coeff d * (∏ i ∈ d.support, (0 : HPt) i ^ d i) = 0
  rw [hprod, mul_zero]

private theorem hp_fderiv_eval_hom_zero [FT13HessPrimCtx] {m : ℕ} {p : D5Poly} (hp : p ∈ d5Hom (m + 2)) (v : HPt) :
    fderiv ℂ (fun y : HPt => MvPolynomial.eval y p) 0 v = 0 := by
  rw [(ft13_eval_hasFDerivAt p 0).fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hpc : d5PD c p ∈ d5Hom (m + 1) := (C_5_poly_pderiv_hom (m + 2) c p hp).1
  change MvPolynomial.eval (0 : HPt) (d5PD c p) * v c = 0
  rw [hp_eval_hom_zero hpc, zero_mul]

/-! ### Part 3: Analytic Hessian definitions and S5-b analytic `Hess₀` primitive -/



/-- Analytic trace-free Hessian `Hess₀ f(x)`. -/

private theorem hp_circleIntegral_cauchy_norm_le {ρ M : ℝ} (hρ : 0 < ρ) (k : ℕ) {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ = ρ → ‖g w‖ ≤ M) :
    ‖circleIntegral (fun w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w) 0 ρ‖ ≤
      (ρ⁻¹) ^ k * M := by
  have hnorm_pi : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I,
      Complex.norm_of_nonneg Real.pi_pos.le, mul_one]
  have hint : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w‖ ≤
        ((2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹) * M := by
    intro w hw
    have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
    rw [norm_mul, norm_mul, hnorm_pi, norm_inv, norm_pow, hwn]
    exact mul_le_mul_of_nonneg_left (hg w hwn) (by positivity)
  have hci := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hint
  have hpi : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hρ_cancel : ρ * (ρ ^ (k + 1))⁻¹ = (ρ⁻¹) ^ k := by
    rw [pow_succ, mul_inv, inv_pow, ← mul_assoc, mul_comm ρ _, mul_assoc,
      mul_inv_cancel₀ hρ.ne', mul_one]
  calc ‖circleIntegral (fun w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w) 0 ρ‖
      ≤ 2 * Real.pi * ρ * (((2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹) * M) := hci
    _ = (2 * Real.pi * (2 * Real.pi)⁻¹) * (ρ * (ρ ^ (k + 1))⁻¹) * M := by ring
    _ = (ρ⁻¹) ^ k * M := by rw [hpi, hρ_cancel, one_mul]

private theorem hp_radial_taylor_bound [FT13HessPrimCtx] {ρ : ℝ} (hρ : 0 < ρ) {g : HPt → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ))
    {gPoly : ℕ → D5Poly} (hg_eq : ∀ r y, MvPolynomial.eval y (gPoly r) = ampTaylorCoeff (fun t : ℂ => g (t • y)) r) :
    (∀ x ∈ Metric.ball (0 : HPt) ρ, HasSum (fun r => MvPolynomial.eval x (gPoly r)) (g x)) ∧
    (∀ x ∈ Metric.ball (0 : HPt) ρ, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ Metric.ball (0 : HPt) ρ ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ r, ∀ y ∈ Metric.ball x ε, ‖MvPolynomial.eval y (gPoly r)‖ ≤ u r) := by
  have hline_diff : ∀ {s s' : ℝ} (hs : 0 < s) (hss' : s < s') (hs'ρ : s' < ρ)
      {y : HPt} (hy : ‖y‖ < s),
      DifferentiableOn ℂ (fun t : ℂ => g (t • y)) (Metric.ball 0 (s' / s)) := by
    intro s s' hs _ hs'ρ y hy
    have hsm : Differentiable ℂ (fun t : ℂ => t • y) :=
      differentiable_pi.mpr fun a =>
        (differentiable_id : Differentiable ℂ (fun t : ℂ => t)).mul (differentiable_const (y a))
    refine hg.differentiableOn.comp hsm.differentiableOn fun t ht => ?_
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_smul]
    have h1 : ‖t‖ * ‖y‖ ≤ (s' / s) * s :=
      mul_le_mul ht.le hy.le (norm_nonneg y) (div_pos (hs.trans ‹s < s'›) hs).le
    have h2 : (s' / s) * s = s' := div_mul_cancel₀ s' hs.ne'
    exact (h1.trans_eq h2).trans_lt hs'ρ
  have hhasSum : ∀ x ∈ Metric.ball (0 : HPt) ρ, HasSum (fun r => MvPolynomial.eval x (gPoly r)) (g x) := by
    intro x hx
    have hxn : ‖x‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    let s : ℝ := (‖x‖ + ρ) / 2
    let s' : ℝ := (s + ρ) / 2
    have hxs : ‖x‖ < s := by dsimp [s]; linarith
    have hs : 0 < s := (norm_nonneg x).trans_lt hxs
    have hss' : s < s' := by dsimp [s, s']; linarith
    have hs'ρ : s' < ρ := by dsimp [s, s']; linarith
    have h1lt : 1 < s' / s := (one_lt_div hs).mpr hss'
    have hT := Complex.hasSum_taylorSeries_on_ball (hline_diff hs hss' hs'ρ hxs)
      (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact h1lt)
    have h1x : (1 : ℂ) • x = x := one_smul ℂ x
    rw [h1x] at hT
    refine hT.congr_fun fun r => ?_
    rw [hg_eq r x]
    simp only [sub_zero, one_pow, ampTaylorCoeff, smul_eq_mul, one_mul]
  refine ⟨hhasSum, ?_⟩
  intro x hx
  have hxn : ‖x‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  let s : ℝ := (‖x‖ + ρ) / 2
  let s' : ℝ := (s + ρ) / 2
  have hxs : ‖x‖ < s := by dsimp [s]; linarith
  have hs : 0 < s := (norm_nonneg x).trans_lt hxs
  have hss' : s < s' := by dsimp [s, s']; linarith
  have hs'ρ : s' < ρ := by dsimp [s, s']; linarith
  have hε : 0 < s - ‖x‖ := sub_pos.mpr hxs
  have hball_sub_s : Metric.ball x (s - ‖x‖) ⊆ Metric.ball (0 : HPt) s := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hdy : ‖y - x‖ < s - ‖x‖ := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ < (s - ‖x‖) + ‖x‖ := by linarith
      _ = s := sub_add_cancel s ‖x‖
  have hball_sub_ρ : Metric.ball x (s - ‖x‖) ⊆ Metric.ball (0 : HPt) ρ :=
    hball_sub_s.trans (Metric.ball_subset_ball (hss'.trans hs'ρ).le)
  have hcb_sub : Metric.closedBall (0 : HPt) s' ⊆ Metric.ball (0 : HPt) ρ :=
    Metric.closedBall_subset_ball hs'ρ
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : HPt) s').exists_bound_of_continuousOn
    (hg.continuousOn.mono hcb_sub)
  let M : ℝ := max 0 M₀
  have hM0 : 0 ≤ M := le_max_left 0 M₀
  let rc : ℝ := (1 + s' / s) / 2
  have h1lt : 1 < s' / s := (one_lt_div hs).mpr hss'
  have hrc1 : 1 < rc := by dsimp [rc]; linarith
  have hrc_pos : 0 < rc := zero_lt_one.trans hrc1
  have hrc_lt : rc < s' / s := by dsimp [rc]; linarith
  have hinv_lt : rc⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrc1
  refine ⟨s - ‖x‖, hε, hball_sub_ρ, fun r => (rc⁻¹) ^ r * M,
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_right M, ?_⟩
  intro r y hy
  have hys : ‖y‖ < s := by simpa only [Metric.mem_ball, dist_zero_right] using hball_sub_s hy
  have hdiff_cb : DifferentiableOn ℂ (fun t : ℂ => g (t • y)) (Metric.closedBall 0 rc) :=
    (hline_diff hs hss' hs'ρ hys).mono (Metric.closedBall_subset_ball hrc_lt)
  rw [hg_eq r y, C_6_jet_amp_coeff_circle (fun t : ℂ => g (t • y)) rc hrc_pos hdiff_cb r]
  refine hp_circleIntegral_cauchy_norm_le hrc_pos r fun w hw => ?_
  have hwy : w • y ∈ Metric.closedBall (0 : HPt) s' := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hw]
    have h1 : rc * ‖y‖ ≤ (s' / s) * s := mul_le_mul hrc_lt.le hys.le (norm_nonneg y) (by positivity)
    rwa [div_mul_cancel₀ s' hs.ne'] at h1
  exact (hM₀ (w • y) hwy).trans (le_max_right 0 M₀)

private theorem hp_metric_norm_le_one (a b : Index) : ‖FixedTangent.metric a b‖ ≤ 1 := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    norm_num [FixedTangent.metric, FixedTangent.epsilonLower]

private theorem hp_metricInverse_norm_le_one (a b : Index) :
    ‖FixedTangent.metricInverse a b‖ ≤ 1 := by
  rw [FixedTangent.metricInverse_eq_metric]
  exact hp_metric_norm_le_one a b

/-- **S5-b (analytic `Hess₀` primitive with zero value and zero gradient at the mark).**
Given an analytic symmetric trace-free tensor field `A` on `Metric.ball (0 : HPt) ρ` (`0 < ρ`)
whose degree-`r` homogeneous Taylor polynomials `A_poly r` all have vanishing class in
`D5Q (r + 2) = d5SymTF r ⧸ Hess₀ P_{r+2}`, constructs `f : HPt → ℂ` analytic on the same ball
`Metric.ball (0 : HPt) ρ` such that `f 0 = 0`, `fderiv ℂ f 0 = 0`, and
`ft13AnalyticHess0 f x a b = A x a b` for all `x ∈ Metric.ball (0 : HPt) ρ` and `a b : Index`. -/
private theorem ft13_analytic_hess0_primitive [FT13HessPrimCtx] {ρ : ℝ} (hρ : 0 < ρ)
    (A : HPt → Index → Index → ℂ)
    (hA_ana : ∀ a b : Index, AnalyticOnNhd ℂ (fun x => A x a b) (Metric.ball 0 ρ))
    (A_poly : (r : ℕ) → d5SymTF r)
    (hA_eq : ∀ (r : ℕ) (a b : Index) (x : HPt),
      MvPolynomial.eval x ((A_poly r).1 a b) = ampTaylorCoeff (fun t : ℂ => A (t • x) a b) r)
    (hA_cls : ∀ r : ℕ, (Submodule.Quotient.mk (A_poly r) : D5Q (r + 2)) = 0) :
    ∃ f : HPt → ℂ,
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ) ∧
      f 0 = 0 ∧
      fderiv ℂ f 0 = 0 ∧
      ∀ x ∈ Metric.ball (0 : HPt) ρ, ∀ a b : Index,
        ft13AnalyticHess0 f x a b = A x a b := by
  let U : Set HPt := Metric.ball 0 ρ
  have hUo : IsOpen U := Metric.isOpen_ball
  let fPoly : ℕ → D5Poly := fun r => ft13Hess0PrimitivePoly r (A_poly r).1
  have hA_hom : ∀ (r : ℕ) (a b : Index), (A_poly r).1 a b ∈ d5Hom r := by
    intro r a b
    have hm : (A_poly r).1 ∈ ⨅ a, ⨅ b, Submodule.comap (d5Ev2 a b) (d5Hom r) := (A_poly r).2.1.1
    exact Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hm a) b)
  have hf_hom : ∀ r : ℕ, fPoly r ∈ d5Hom (r + 2) := fun r =>
    ft13_hess0PrimitivePoly_hom (hA_hom r)
  have hf_hess0 : ∀ r : ℕ, d5Hess0 (fPoly r) = (A_poly r).1 := fun r =>
    ft13_hess0_primitivePoly (A_poly r) (hA_cls r)
  have hA_rad : ∀ a b : Index,
      (∀ x ∈ U, HasSum (fun r => MvPolynomial.eval x ((A_poly r).1 a b)) (A x a b)) ∧
      (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ r, ∀ y ∈ Metric.ball x ε,
          ‖MvPolynomial.eval y ((A_poly r).1 a b)‖ ≤ u r) := fun a b =>
    hp_radial_taylor_bound hρ (hA_ana a b) (fun r y => hA_eq r a b y)
  have hAd_rad : ∀ a b c : Index,
      ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ r, ∀ y ∈ Metric.ball x ε,
          ‖MvPolynomial.eval y (d5PD c ((A_poly r).1 a b))‖ ≤ u r := by
    intro a b c x hx
    have hfd := (C_holo_series_fderiv HPt ℕ U (fun r y => MvPolynomial.eval y ((A_poly r).1 a b))
      hUo (fun r => (ft13_eval_differentiable _).differentiableOn) (hA_rad a b).2).2
      (Pi.single c 1) x hx
    obtain ⟨ε, hε, hsub, u, hu, hbd⟩ := hfd
    refine ⟨ε, hε, hsub, u, hu, fun r y hy => ?_⟩
    rw [← ft13_fderiv_eval_single ((A_poly r).1 a b) y c]
    exact hbd r y hy
  have hf_loc : ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ r, ∀ y ∈ Metric.ball x ε, ‖MvPolynomial.eval y (fPoly r)‖ ≤ u r := by
    intro x hx
    let I2 := Index × Index
    let I3 := Index × Index × Index
    have h2 : ∀ p : I2, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ r, ∀ y ∈ Metric.ball x ε,
          ‖MvPolynomial.eval y ((A_poly r).1 p.1 p.2)‖ ≤ u r := fun p => (hA_rad p.1 p.2).2 x hx
    have h3 : ∀ p : I3, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ r, ∀ y ∈ Metric.ball x ε,
          ‖MvPolynomial.eval y (d5PD p.2.2 ((A_poly r).1 p.1 p.2.1))‖ ≤ u r :=
      fun p => hAd_rad p.1 p.2.1 p.2.2 x hx
    choose ε2 hε2_pos hε2_sub u2 hu2_sum hu2_bd using h2
    choose ε3 hε3_pos hε3_sub u3 hu3_sum hu3_bd using h3
    let ε_a : ℝ := Finset.univ.inf' Finset.univ_nonempty ε2
    let ε_d : ℝ := Finset.univ.inf' Finset.univ_nonempty ε3
    let ε : ℝ := min ε_a ε_d
    have hε_a_pos : 0 < ε_a := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => hε2_pos p
    have hε_d_pos : 0 < ε_d := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => hε3_pos p
    have hε_pos : 0 < ε := lt_min hε_a_pos hε_d_pos
    have hε_le2 : ∀ p : I2, ε ≤ ε2 p := fun p =>
      (min_le_left _ _).trans (Finset.inf'_le ε2 (Finset.mem_univ p))
    have hε_le3 : ∀ p : I3, ε ≤ ε3 p := fun p =>
      (min_le_right _ _).trans (Finset.inf'_le ε3 (Finset.mem_univ p))
    have hε_sub : Metric.ball x ε ⊆ U :=
      (Metric.ball_subset_ball (hε_le2 ((0, 0), (0, 0)))).trans (hε2_sub ((0, 0), (0, 0)))
    let uA : ℕ → ℝ := fun r => ∑ p : I2, max 0 (u2 p r)
    let uD : ℕ → ℝ := fun r => ∑ p : I3, max 0 (u3 p r)
    have huA_nonneg : ∀ r, 0 ≤ uA r := fun r => Finset.sum_nonneg fun _ _ => le_max_left 0 _
    have huD_nonneg : ∀ r, 0 ≤ uD r := fun r => Finset.sum_nonneg fun _ _ => le_max_left 0 _
    have huA_sum : Summable uA := summable_sum fun p _ => by
      have hnn : ∀ r, 0 ≤ u2 p r := fun r =>
        (norm_nonneg _).trans (hu2_bd p r x (Metric.mem_ball_self (hε2_pos p)))
      exact (hu2_sum p).congr fun r => (max_eq_right (hnn r)).symm
    have huD_sum : Summable uD := summable_sum fun p _ => by
      have hnn : ∀ r, 0 ≤ u3 p r := fun r =>
        (norm_nonneg _).trans (hu3_bd p r x (Metric.mem_ball_self (hε3_pos p)))
      exact (hu3_sum p).congr fun r => (max_eq_right (hnn r)).symm
    have hu2_le : ∀ (p : I2) (r : ℕ) (y : HPt), y ∈ Metric.ball x ε →
        ‖MvPolynomial.eval y ((A_poly r).1 p.1 p.2)‖ ≤ uA r := by
      intro p r y hy
      have h1 := hu2_bd p r y (Metric.ball_subset_ball (hε_le2 p) hy)
      have h2 := h1.trans (le_max_right 0 (u2 p r))
      exact h2.trans (Finset.single_le_sum (f := fun q : I2 => max 0 (u2 q r))
        (fun _ _ => le_max_left 0 _) (Finset.mem_univ p))
    have hu3_le : ∀ (p : I3) (r : ℕ) (y : HPt), y ∈ Metric.ball x ε →
        ‖MvPolynomial.eval y (d5PD p.2.2 ((A_poly r).1 p.1 p.2.1))‖ ≤ uD r := by
      intro p r y hy
      have h1 := hu3_bd p r y (Metric.ball_subset_ball (hε_le3 p) hy)
      have h2 := h1.trans (le_max_right 0 (u3 p r))
      exact h2.trans (Finset.single_le_sum (f := fun q : I3 => max 0 (u3 q r))
        (fun _ _ => le_max_left 0 _) (Finset.mem_univ p))
    let C : ℝ := 16 * ρ ^ 2 + 512 * ρ ^ 3
    refine ⟨ε, hε_pos, hε_sub, fun r => C * (uA r + uD r),
      (huA_sum.add huD_sum).mul_left C, ?_⟩
    intro r y hy
    have hyn : ‖y‖ ≤ ρ := by
      have hyU := hε_sub hy
      exact (by simpa only [U, Metric.mem_ball, dist_zero_right] using hyU : ‖y‖ < ρ).le
    have hyc : ∀ a : Index, ‖y a‖ ≤ ρ := fun a => (norm_le_pi_norm y a).trans hyn
    have hcard_idx : (Fintype.card Index : ℝ) = 4 := by norm_num
    have hlap_bd : ‖MvPolynomial.eval y (ft13Hess0LapPoly r (A_poly r).1)‖ ≤ 128 * ρ * uD r := by
      unfold ft13Hess0LapPoly
      split_ifs with hr
      · rw [map_zero, norm_zero]
        exact mul_nonneg (by positivity) (huD_nonneg r)
      · rw [MvPolynomial.smul_eval, norm_mul, map_sum]
        have hfac : ‖(4 : ℂ) / (3 * (r : ℂ))‖ ≤ 2 := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
          rw [norm_div, norm_mul, Complex.norm_natCast]
          have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
          have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
          rw [h4, h3, div_le_iff₀ (by positivity)]
          linarith
        have hsum_bd : ‖∑ b : Index, MvPolynomial.eval y (MvPolynomial.X b * d5Div (A_poly r).1 b)‖ ≤
            64 * ρ * uD r := by
          calc ‖∑ b : Index, MvPolynomial.eval y (MvPolynomial.X b * d5Div (A_poly r).1 b)‖
              ≤ ∑ b : Index, ‖MvPolynomial.eval y (MvPolynomial.X b * d5Div (A_poly r).1 b)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _b : Index, (ρ * (16 * uD r)) := by
                refine Finset.sum_le_sum fun b _ => ?_
                rw [map_mul, MvPolynomial.eval_X, norm_mul]
                have hdiv_bd : ‖MvPolynomial.eval y (d5Div (A_poly r).1 b)‖ ≤ 16 * uD r := by
                  change ‖MvPolynomial.eval y (∑ a : Index, ∑ c : Index,
                    FixedTangent.metricInverse a c • d5PD c ((A_poly r).1 a b))‖ ≤ 16 * uD r
                  simp only [map_sum, MvPolynomial.smul_eval]
                  calc ‖∑ a : Index, ∑ c : Index,
                        FixedTangent.metricInverse a c * MvPolynomial.eval y (d5PD c ((A_poly r).1 a b))‖
                      ≤ ∑ a : Index, ∑ c : Index,
                        ‖FixedTangent.metricInverse a c * MvPolynomial.eval y (d5PD c ((A_poly r).1 a b))‖ :=
                        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
                    _ ≤ ∑ _a : Index, ∑ _c : Index, uD r := by
                        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
                        rw [norm_mul]
                        calc ‖FixedTangent.metricInverse a c‖ *
                              ‖MvPolynomial.eval y (d5PD c ((A_poly r).1 a b))‖
                            ≤ 1 * uD r := mul_le_mul (hp_metricInverse_norm_le_one a c)
                              (hu3_le (a, b, c) r y hy) (norm_nonneg _) zero_le_one
                          _ = uD r := one_mul _
                    _ = 16 * uD r := by
                        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_idx]
                        ring
                exact mul_le_mul (hyc b) hdiv_bd (norm_nonneg _) hρ.le
            _ = 64 * ρ * uD r := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_idx]
                ring
        calc ‖(4 : ℂ) / (3 * (r : ℂ))‖ *
              ‖∑ b : Index, MvPolynomial.eval y (MvPolynomial.X b * d5Div (A_poly r).1 b)‖
            ≤ 2 * (64 * ρ * uD r) := mul_le_mul hfac hsum_bd (norm_nonneg _) (by positivity)
          _ = 128 * ρ * uD r := by ring
    have hfac_p : ‖((r + 1 : ℂ) * (r + 2 : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul]
      have h1 : (1 : ℝ) ≤ ‖(r + 1 : ℂ)‖ := by
        have heq : ((r + 1 : ℕ) : ℂ) = (r : ℂ) + 1 := by push_cast; rfl
        rw [← heq, Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos r
      have h2 : (1 : ℝ) ≤ ‖(r + 2 : ℂ)‖ := by
        have heq : ((r + 2 : ℕ) : ℂ) = (r : ℂ) + 2 := by push_cast; rfl
        rw [← heq, Complex.norm_natCast]
        exact_mod_cast (show 1 ≤ r + 2 by omega)
      exact inv_le_one_of_one_le₀ (by nlinarith)
    change ‖MvPolynomial.eval y (ft13Hess0PrimitivePoly r (A_poly r).1)‖ ≤ _
    unfold ft13Hess0PrimitivePoly
    rw [MvPolynomial.smul_eval, norm_mul, map_sum]
    have hterm_bd : ∀ a b : Index,
        ‖MvPolynomial.eval y (MvPolynomial.X a * MvPolynomial.X b *
          ((A_poly r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly r).1)))‖ ≤
          ρ ^ 2 * (uA r + 32 * ρ * uD r) := by
      intro a b
      simp only [map_mul, map_add, MvPolynomial.smul_eval, MvPolynomial.eval_X, norm_mul]
      have hxy : ‖y a‖ * ‖y b‖ ≤ ρ ^ 2 := by
        calc ‖y a‖ * ‖y b‖ ≤ ρ * ρ := mul_le_mul (hyc a) (hyc b) (norm_nonneg _) hρ.le
          _ = ρ ^ 2 := by ring
      have hin : ‖MvPolynomial.eval y ((A_poly r).1 a b) +
            (1 / 4 : ℂ) * (FixedTangent.metric a b * MvPolynomial.eval y (ft13Hess0LapPoly r (A_poly r).1))‖ ≤
          uA r + 32 * ρ * uD r := by
        have hq : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
        have h2 : ‖(1 / 4 : ℂ) * (FixedTangent.metric a b *
              MvPolynomial.eval y (ft13Hess0LapPoly r (A_poly r).1))‖ ≤ 32 * ρ * uD r := by
          rw [norm_mul, norm_mul, hq]
          have hm1 : ‖FixedTangent.metric a b‖ * ‖MvPolynomial.eval y (ft13Hess0LapPoly r (A_poly r).1)‖ ≤
              1 * (128 * ρ * uD r) :=
            mul_le_mul (hp_metric_norm_le_one a b) hlap_bd (norm_nonneg _) zero_le_one
          nlinarith
        exact (norm_add_le _ _).trans (add_le_add (hu2_le (a, b) r y hy) h2)
      exact mul_le_mul hxy hin (norm_nonneg _) (by positivity)
    have hbig : ‖∑ a : Index, MvPolynomial.eval y (∑ b : Index,
          MvPolynomial.X a * MvPolynomial.X b *
            ((A_poly r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly r).1)))‖ ≤
        C * (uA r + uD r) := by
      simp only [map_sum]
      calc ‖∑ a : Index, ∑ b : Index, MvPolynomial.eval y (MvPolynomial.X a * MvPolynomial.X b *
              ((A_poly r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly r).1)))‖
          ≤ ∑ a : Index, ∑ b : Index, ‖MvPolynomial.eval y (MvPolynomial.X a * MvPolynomial.X b *
              ((A_poly r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly r).1)))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _a : Index, ∑ _b : Index, (ρ ^ 2 * (uA r + 32 * ρ * uD r)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm_bd a b
        _ = 16 * ρ ^ 2 * uA r + 512 * ρ ^ 3 * uD r := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_idx]
            ring
        _ ≤ C * (uA r + uD r) := by
            dsimp only [C]
            have hnnA := huA_nonneg r
            have hnnD := huD_nonneg r
            nlinarith [sq_nonneg ρ, pow_nonneg hρ.le 3]
    calc ‖((r + 1 : ℂ) * (r + 2 : ℂ))⁻¹‖ *
          ‖∑ a : Index, MvPolynomial.eval y (∑ b : Index,
            MvPolynomial.X a * MvPolynomial.X b *
              ((A_poly r).1 a b + (1 / 4 : ℂ) • (FixedTangent.metric a b • ft13Hess0LapPoly r (A_poly r).1)))‖
        ≤ 1 * (C * (uA r + uD r)) :=
          mul_le_mul hfac_p hbig (norm_nonneg _) zero_le_one
      _ = C * (uA r + uD r) := one_mul _
  let f : HPt → ℂ := fun y => ∑' r : ℕ, MvPolynomial.eval y (fPoly r)
  have hf_ser := C_holo_series_differentiable HPt ℕ U (fun r y => MvPolynomial.eval y (fPoly r))
    hUo (fun r => (ft13_eval_differentiable (fPoly r)).differentiableOn) hf_loc
  have hf_ana : AnalyticOnNhd ℂ f U := C_holo_osgood HPt U f hUo hf_ser.1
  have hf_fd1 := C_holo_series_fderiv HPt ℕ U (fun r y => MvPolynomial.eval y (fPoly r))
    hUo (fun r => (ft13_eval_differentiable (fPoly r)).differentiableOn) hf_loc
  have hf_zero : f 0 = 0 := by
    change (∑' r : ℕ, MvPolynomial.eval (0 : HPt) (fPoly r)) = 0
    simp only [hp_eval_hom_zero (hf_hom _), tsum_zero]
  have hf_fderiv0 : fderiv ℂ f 0 = 0 := by
    ext v
    rw [hf_fd1.1 0 (Metric.mem_ball_self hρ) v]
    simp only [hp_fderiv_eval_hom_zero (hf_hom _) v, tsum_zero]
    rfl
  have hf_hess_hasSum : ∀ x ∈ U, ∀ a b : Index,
      HasSum (fun r : ℕ => MvPolynomial.eval x (d5Hess (fPoly r) a b))
        (ft13AnalyticHess f x a b) := by
    intro x hx a b
    let g1 : ℕ → HPt → ℂ := fun r y => MvPolynomial.eval y (d5PD b (fPoly r))
    have hg1_eq : ∀ r y, g1 r y = fderiv ℂ (fun z => MvPolynomial.eval z (fPoly r)) y (Pi.single b 1) :=
      fun r y => (ft13_fderiv_eval_single (fPoly r) y b).symm
    have hg1_loc : ∀ x' ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x' ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ r, ∀ y ∈ Metric.ball x' ε, ‖g1 r y‖ ≤ u r := by
      intro x' hx'
      obtain ⟨ε, hε, hsub, u, hu, hbd⟩ := hf_fd1.2 (Pi.single b 1) x' hx'
      exact ⟨ε, hε, hsub, u, hu, fun r y hy => by rw [hg1_eq]; exact hbd r y hy⟩
    have hg1_fd := C_holo_series_fderiv HPt ℕ U g1 hUo
      (fun r => (ft13_eval_differentiable _).differentiableOn) hg1_loc
    have hev_g1 : (fun y => fderiv ℂ f y (Pi.single b 1)) =ᶠ[𝓝 x] (fun y => ∑' r, g1 r y) := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      rw [hf_fd1.1 y hy (Pi.single b 1)]
      exact tsum_congr fun r => (hg1_eq r y).symm
    have hhess_tsum : ft13AnalyticHess f x a b =
        ∑' r : ℕ, MvPolynomial.eval x (d5Hess (fPoly r) a b) := by
      change fderiv ℂ (fun y => fderiv ℂ f y (Pi.single b 1)) x (Pi.single a 1) = _
      rw [hev_g1.fderiv_eq, hg1_fd.1 x hx (Pi.single a 1)]
      refine tsum_congr fun r => ?_
      exact ft13_fderiv_eval_single (d5PD b (fPoly r)) x a
    let g2 : ℕ → HPt → ℂ := fun r y => MvPolynomial.eval y (d5Hess (fPoly r) a b)
    have hg2_eq : ∀ r y, g2 r y = fderiv ℂ (g1 r) y (Pi.single a 1) :=
      fun r y => (ft13_fderiv_eval_single (d5PD b (fPoly r)) y a).symm
    have hg2_loc : ∀ x' ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x' ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ r, ∀ y ∈ Metric.ball x' ε, ‖g2 r y‖ ≤ u r := by
      intro x' hx'
      obtain ⟨ε, hε, hsub, u, hu, hbd⟩ := hg1_fd.2 (Pi.single a 1) x' hx'
      exact ⟨ε, hε, hsub, u, hu, fun r y hy => by rw [hg2_eq]; exact hbd r y hy⟩
    have hg2_ser := C_holo_series_differentiable HPt ℕ U g2 hUo
      (fun r => (ft13_eval_differentiable _).differentiableOn) hg2_loc
    rw [hhess_tsum]
    exact hg2_ser.2 x hx
  refine ⟨f, hf_ana, hf_zero, hf_fderiv0, ?_⟩
  intro x hx a b
  have hlap_hasSum : HasSum (fun r : ℕ => MvPolynomial.eval x (d5Lap (fPoly r)))
      (ft13AnalyticLap f x) := by
    have h1 : HasSum (fun r : ℕ => ∑ i : Index, ∑ j : Index,
          FixedTangent.metricInverse i j * MvPolynomial.eval x (d5Hess (fPoly r) i j))
        (∑ i : Index, ∑ j : Index, FixedTangent.metricInverse i j * ft13AnalyticHess f x i j) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ =>
        (hf_hess_hasSum x hx i j).mul_left (FixedTangent.metricInverse i j)
    refine h1.congr_fun fun r => ?_
    change MvPolynomial.eval x (∑ i : Index, ∑ j : Index,
      FixedTangent.metricInverse i j • d5Hess (fPoly r) i j) = _
    simp only [map_sum, MvPolynomial.smul_eval]
  have hhess0_hasSum : HasSum (fun r : ℕ => MvPolynomial.eval x (d5Hess0 (fPoly r) a b))
      (ft13AnalyticHess0 f x a b) := by
    have hsub := (hf_hess_hasSum x hx a b).sub
      ((hlap_hasSum.mul_left (1 / 4 : ℂ)).mul_right (FixedTangent.metric a b))
    refine hsub.congr_fun fun r => ?_
    change MvPolynomial.eval x
      (d5Hess (fPoly r) a b - (1 / 4 : ℂ) • (FixedTangent.metric a b • d5Lap (fPoly r))) = _
    simp only [map_sub, MvPolynomial.smul_eval]
    ring
  have hA_hasSum : HasSum (fun r : ℕ => MvPolynomial.eval x ((A_poly r).1 a b))
      (ft13AnalyticHess0 f x a b) :=
    hhess0_hasSum.congr_fun fun r => by rw [hf_hess0 r]
  exact hA_hasSum.unique ((hA_rad a b).1 x hx)

/-! ### Part 4: Second derivative along a flat null ray sees only `ft13AnalyticHess0` -/

private theorem hp_line_hasDerivAt (x₀ k : HPt) (t : ℂ) :
    HasDerivAt (fun s : ℂ => x₀ + s • k) k t := by
  have hcoord : ∀ a : Index, HasFDerivAt (fun s : ℂ => (x₀ + s • k) a)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (k a)) t := fun a => by
    have hd : HasDerivAt (fun s : ℂ => x₀ a + s * k a) (k a) t := by
      simpa using ((hasDerivAt_id' t).mul_const (k a)).const_add (x₀ a)
    exact hd.hasFDerivAt
  have hd := (hasFDerivAt_pi.mpr hcoord).hasDerivAt
  convert hd using 1
  ext a
  simp

private theorem hp_comp_line_hasDerivAt {g : HPt → ℂ} {x₀ k : HPt} {t : ℂ}
    (hg : DifferentiableAt ℂ g (x₀ + t • k)) :
    HasDerivAt (fun s : ℂ => g (x₀ + s • k))
      (∑ a : Index, k a * fderiv ℂ g (x₀ + t • k) (Pi.single a 1)) t := by
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t (hp_line_hasDerivAt x₀ k t)
  have hk : k = ∑ a : Index, k a • Pi.single a (1 : ℂ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  have heq : fderiv ℂ g (x₀ + t • k) k =
      ∑ a : Index, k a * fderiv ℂ g (x₀ + t • k) (Pi.single a 1) := by
    conv_lhs => arg 2; rw [hk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul]
  simpa only [Function.comp_def, heq] using hcomp

/-- Along any flat null ray `s ↦ x₀ + s • k` (`η(k, k) = 0`), the second derivative of an
analytic scalar function `f` depends only on its trace-free Hessian `ft13AnalyticHess0 f`. -/
private theorem ft13_analytic_hess0_along_null_ray {U : Set HPt} (hU : IsOpen U) {f : HPt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {x₀ k : HPt}
    (hk : ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * k a * k b = 0)
    {t : ℂ} (ht : x₀ + t • k ∈ U) :
    iteratedDeriv 2 (fun s : ℂ => f (x₀ + s • k)) t =
      ∑ a : Index, ∑ b : Index, k a * k b * ft13AnalyticHess0 f (x₀ + t • k) a b := by
  have hline_cont : Continuous (fun s : ℂ => x₀ + s • k) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem_nhds : ∀ᶠ s in 𝓝 t, x₀ + s • k ∈ U :=
    hline_cont.continuousAt.eventually (hU.mem_nhds ht)
  have hder1 : deriv (fun s : ℂ => f (x₀ + s • k)) =ᶠ[𝓝 t]
      fun s : ℂ => ∑ b : Index, k b * fderiv ℂ f (x₀ + s • k) (Pi.single b 1) := by
    filter_upwards [hmem_nhds] with s hs
    exact (hp_comp_line_hasDerivAt (hf _ hs).differentiableAt).deriv
  have hder2 : HasDerivAt (fun s : ℂ => ∑ b : Index, k b * fderiv ℂ f (x₀ + s • k) (Pi.single b 1))
      (∑ b : Index, k b * ∑ a : Index, k a * ft13AnalyticHess f (x₀ + t • k) a b) t := by
    refine HasDerivAt.fun_sum fun b _ => ?_
    have hgb_diff : DifferentiableAt ℂ (fun y : HPt => fderiv ℂ f y (Pi.single b 1)) (x₀ + t • k) :=
      (hf _ ht).fderiv.differentiableAt.clm_apply (differentiableAt_const _)
    exact (hp_comp_line_hasDerivAt hgb_diff).const_mul (k b)
  have h2_eq : iteratedDeriv 2 (fun s : ℂ => f (x₀ + s • k)) t =
      ∑ a : Index, ∑ b : Index, k a * k b * ft13AnalyticHess f (x₀ + t • k) a b := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hder2.congr_of_eventuallyEq hder1).deriv]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h2_eq]
  have hsplit : ∀ a b : Index,
      k a * k b * ft13AnalyticHess f (x₀ + t • k) a b =
        k a * k b * ft13AnalyticHess0 f (x₀ + t • k) a b +
        ((1 / 4 : ℂ) * ft13AnalyticLap f (x₀ + t • k)) *
          (FixedTangent.metric a b * k a * k b) := fun a b => by
    unfold ft13AnalyticHess0
    ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hk, mul_zero, add_zero]


@[expose] public section

theorem S_5_ft13_hessian_primitive_v1_v1
    (h1 : T_5_poly_pderiv_hom)
    (h2 : T_6_jet_amp_coeff_circle)
    (h3 : T_holo_osgood)
    (h4 : T_holo_series_differentiable)
    (h5 : T_holo_series_fderiv) :
    T_5_ft13_hessian_primitive_v1 := by
  have : FT13HessPrimCtx := ⟨h1, h2, h3, h4, h5⟩
  exact ⟨
    ft13_pderiv_comm,
    ft13_euler_poly,
    ft13_euler_poly_second,
    ft13_div_hess,
    ft13_div_etaMul,
    ft13_div_hess0,
    ft13_lap_of_hess0,
    ft13_hess0PrimitivePoly_hom,
    ft13_hess0_primitivePoly,
    ft13_eval_hasFDerivAt,
    ft13_eval_differentiable,
    ft13_fderiv_eval_single,
    ft13_analytic_hess0_primitive,
    ft13_analytic_hess0_along_null_ray⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
