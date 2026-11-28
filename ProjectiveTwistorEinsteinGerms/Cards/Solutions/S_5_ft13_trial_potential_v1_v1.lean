module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_trial_potential_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_schouten_eta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_exact_sequence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_explicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_radial_eval
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_flat_linear
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets ActualSpinTaylor
  ActualMetricCovariantSlotCommutator ActualFullRiemannJets MultiParameterNativeJets
  Filter Matrix Metric Set
open scoped Topology Matrix

private class FT13TrialPotHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_poly_schouten_eta [FT13TrialPotHyp T_5_poly_schouten_eta] : T_5_poly_schouten_eta := FT13TrialPotHyp.out (P := T_5_poly_schouten_eta)
private abbrev C_5_symbol_exact_sequence [FT13TrialPotHyp T_5_symbol_exact_sequence] : T_5_symbol_exact_sequence := FT13TrialPotHyp.out (P := T_5_symbol_exact_sequence)
private abbrev C_6_amp_coeff_spatial_deriv [FT13TrialPotHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := FT13TrialPotHyp.out (P := T_6_amp_coeff_spatial_deriv)
private abbrev C_c_1_potential_explicit [FT13TrialPotHyp T_c_1_potential_explicit] : T_c_1_potential_explicit := FT13TrialPotHyp.out (P := T_c_1_potential_explicit)
private abbrev C_holo_interval_integral_fderiv [FT13TrialPotHyp T_holo_interval_integral_fderiv] : T_holo_interval_integral_fderiv := FT13TrialPotHyp.out (P := T_holo_interval_integral_fderiv)
private abbrev C_holo_osgood [FT13TrialPotHyp T_holo_osgood] : T_holo_osgood := FT13TrialPotHyp.out (P := T_holo_osgood)
private abbrev appendixCSpatialRadialEval [FT13TrialPotHyp T_c_1_spatial_radial_eval] : T_c_1_spatial_radial_eval := FT13TrialPotHyp.out (P := T_c_1_spatial_radial_eval)

private def FiniteSpatialTaylor (m : ℕ) {f : Point → ℂ} (hf : AnalyticAt ℂ f 0) (p : D5Poly) : Prop :=
  ∀ d : Index →₀ ℕ, d.degree = m → MvPowerSeries.coeff d (taylor f hf) = p.coeff d

private theorem appendixCSpatialHomogeneousCoeff (m : ℕ) (F : MvPowerSeries Index ℂ) (d : Index →₀ ℕ) :
    (appendixCSpatialHomogeneous m F).coeff d = if d.degree = m then MvPowerSeries.coeff d F else 0 := by
  rw [appendixCSpatialHomogeneous, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  rcases lt_trichotomy d.degree m with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self _), ne_of_lt h]
  · simp [h]
  · simp [not_lt.mpr (Nat.succ_le_of_lt h), not_lt.mpr h.le, ne_of_gt h]

private theorem appendixCSpatialHomogeneousMem (m : ℕ) (F : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous m F ∈ d5Hom m := by
  change MvPolynomial.IsHomogeneous (appendixCSpatialHomogeneous m F) m
  intro d hd
  change Finsupp.weight (fun _ : Index => (1 : ℕ)) d = m
  rw [← Finsupp.degree_eq_weight_one]
  by_contra neq
  exact hd (by rw [appendixCSpatialHomogeneousCoeff, ite_eq_right neq])

private theorem appendixCSpatialHomogeneousTaylor (m : ℕ) {f : Point → ℂ} (hf : AnalyticAt ℂ f 0) :
    FiniteSpatialTaylor m hf (appendixCSpatialHomogeneous m (taylor f hf)) := by
  intro d hd
  rw [appendixCSpatialHomogeneousCoeff, ite_eq_left hd]

private def markedD (a : Index) (f : (Index → ℂ) → ℂ) : (Index → ℂ) → ℂ :=
  fun x => fderiv ℂ f x (Pi.single a 1)

private def markedLinRicci (F : (Index → ℂ) → Index → Index → ℂ) (x : Index → ℂ) (b c : Index) : ℂ :=
  ∑ a, ∑ d, metricInverse a d * ((1 / 2 : ℂ) *
    (markedD a (markedD c (fun y => F y b d)) x + markedD b (markedD d (fun y => F y a c)) x -
      markedD a (markedD d (fun y => F y b c)) x - markedD b (markedD c (fun y => F y a d)) x))

private def seriesLinRicci (T : Index → Index → MvPowerSeries Index ℂ) (b c : Index) :
    MvPowerSeries Index ℂ :=
  ∑ a, ∑ d, metricInverse a d • ((1 / 2 : ℂ) •
    (MvPowerSeries.pderiv a (MvPowerSeries.pderiv c (T b d)) +
      MvPowerSeries.pderiv b (MvPowerSeries.pderiv d (T a c)) -
      MvPowerSeries.pderiv a (MvPowerSeries.pderiv d (T b c)) -
      MvPowerSeries.pderiv b (MvPowerSeries.pderiv c (T a d))))

private def markedTraceFree (F : (Index → ℂ) → Index → Index → ℂ) : (Index → ℂ) → Index → Index → ℂ :=
  fun x a b => F x a b - (1 / 4 : ℂ) * metric a b * ∑ c, ∑ d, metricInverse c d * F x c d

private def pushTensor (Ψ : Matrix (Fin 4) Index ℂ) (H : C1Field) : (Index → ℂ) → Index → Index → ℂ :=
  fun x a b => ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 a * Ψ kl.2 b) * H (Ψ *ᵥ x) kl.1 kl.2

private def markedToDiagonal : Matrix (Fin 4) Index ℂ := fun k a =>
  if k = 0 then (if a = (0, 0) ∨ a = (1, 1) then 1 / 2 else 0)
  else if k = 1 then (if a = (0, 0) then -(Complex.I / 2) else if a = (1, 1) then Complex.I / 2 else 0)
  else if k = 2 then (if a = (0, 1) ∨ a = (1, 0) then -(Complex.I / 2) else 0)
  else (if a = (0, 1) then 1 / 2 else if a = (1, 0) then -(1 / 2) else 0)

private def diagonalToMarked : Matrix Index (Fin 4) ℂ := fun a k =>
  if a = (0, 0) then ![1, Complex.I, 0, 0] k
  else if a = (0, 1) then ![0, 0, Complex.I, 1] k
  else if a = (1, 0) then ![0, 0, Complex.I, -1] k
  else ![1, -Complex.I, 0, 0] k

private def pullTensor (Φ : Matrix Index (Fin 4) ℂ) (S : (Index → ℂ) → Index → Index → ℂ) : C1Field :=
  fun y k l => ∑ ad : Index × Index, (Φ ad.1 k * Φ ad.2 l) * S (Φ *ᵥ y) ad.1 ad.2

private def markedDiv (S : (Index → ℂ) → Index → Index → ℂ) (x : Index → ℂ) (b : Index) : ℂ :=
  ∑ a, ∑ c, metricInverse a c * markedD c (fun y => S y a b) x

private def markedTrace (S : (Index → ℂ) → Index → Index → ℂ) (x : Index → ℂ) : ℂ :=
  ∑ a, ∑ b, metricInverse a b * S x a b

private def radialPrimitive (ω : Index → (Index → ℂ) → ℂ) (x : Index → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∑ b, x b * ω b ((s : ℂ) • x)

private def potentialSource (A : (Index → ℂ) → Index → Index → ℂ) (p : (Index → ℂ) → ℂ) :
    (Index → ℂ) → Index → Index → ℂ :=
  fun x a b => 4 * A x a b + 4 * (p x * metric a b)

private def trialSchoutenField (g : ℂ → MetricField) (N : ℕ) : (Index → ℂ) → Index → Index → ℂ :=
  fun x a b => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g ε) x a b) (N + 1)

private theorem d5Ev2_apply (a b : Index) (X : D5Tensor) : d5Ev2 a b X = X a b := rfl

private theorem d5Trace_apply (X : D5Tensor) : d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by
  simp [d5Trace, d5Ev2, d5Ev1]

private theorem eta_trace_sum : ∑ a : Index, ∑ b : Index, metricInverse a b * metric a b = 4 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, metric, epsilonUpper, epsilonLower]

private theorem d5EtaMul_apply (g : D5Poly) (a b : Index) : d5EtaMul g a b = metric a b • g := rfl

private theorem d5TF_eq (X : D5Tensor) : d5TF X = X - (1 / 4 : ℂ) • d5EtaMul (d5Trace X) := rfl

private theorem d5TF_entry (X : D5Tensor) (a b : Index) :
    d5TF X a b = X a b - (1 / 4 : ℂ) • (metric a b • d5Trace X) := by
  rw [d5TF_eq, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, d5EtaMul_apply]

private theorem trace_etaMul (g : D5Poly) : d5Trace (d5EtaMul g) = (4 : ℂ) • g := by
  rw [d5Trace_apply]
  simp only [d5EtaMul_apply, smul_smul, ← Finset.sum_smul, eta_trace_sum]

private theorem tf_etaMul (g : D5Poly) : d5TF (d5EtaMul g) = 0 := by
  rw [d5TF_eq, trace_etaMul, map_smul, smul_smul]
  norm_num

private theorem tf_of_trace_zero (X : D5Tensor) (h : d5Trace X = 0) : d5TF X = X := by
  rw [d5TF_eq, h, map_zero, smul_zero, sub_zero]

private theorem trace_tf (X : D5Tensor) : d5Trace (d5TF X) = 0 := by
  rw [d5TF_eq, map_sub, map_smul, trace_etaMul, smul_smul]
  norm_num

private theorem schoutenTF_eq (h : D5Tensor) : d5SchoutenTF h = (1 / 2 : ℂ) • d5TF (d5LinRicci h) := by
  change d5TF ((1 / 2 : ℂ) • (d5LinRicci h - (1 / 6 : ℂ) • d5EtaMul (d5Trace (d5LinRicci h)))) = _
  rw [map_smul, map_sub, map_smul, tf_etaMul, smul_zero, sub_zero]

private theorem symTF_trace {k : ℕ} {A : D5Tensor} (h : A ∈ d5SymTF k) : d5Trace A = 0 := by
  unfold d5SymTF at h
  exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2

private theorem trace_mem_hom {k : ℕ} (H : D5Tensor) (hom : ∀ a b, H a b ∈ d5Hom k) : d5Trace H ∈ d5Hom k := by
  rw [d5Trace_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hom a b)

private theorem tf_mem_symTF {k : ℕ} (H : D5Tensor) (hom : ∀ a b, H a b ∈ d5Hom k)
    (sym : ∀ a b, H a b = H b a) : d5TF H ∈ d5SymTF k := by
  unfold d5SymTF
  refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [Submodule.mem_iInf, Submodule.mem_comap]
    intro a b
    rw [d5Ev2_apply, d5TF_entry]
    exact Submodule.sub_mem _ (hom a b)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (trace_mem_hom H hom)))
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro a b
    rw [LinearMap.sub_apply, d5Ev2_apply, d5Ev2_apply, d5TF_entry, d5TF_entry, sym a b,
      metric_symmetric a b, sub_self]
  · exact LinearMap.mem_ker.mpr (trace_tf H)

private theorem schoutenTF_tf_of_ricci [FT13TrialPotHyp T_5_poly_schouten_eta] (H A : D5Tensor) (σ : D5Poly) (hAtr : d5Trace A = 0)
    (ric : d5LinRicci H = (2 : ℂ) • A + d5EtaMul σ) :
    d5SchoutenTF (d5TF H) - A = (1 / 8 : ℂ) • d5Hess0 (d5Trace H) := by
  have s1 : d5SchoutenTF H = A := by
    rw [schoutenTF_eq, ric, map_add, map_smul, tf_etaMul, add_zero, tf_of_trace_zero _ hAtr, smul_smul]
    norm_num
  rw [d5TF_eq (X := H), map_sub, map_smul, s1, C_5_poly_schouten_eta (d5Trace H), smul_smul]
  module

private theorem obstruction_mk_of_hess [FT13TrialPotHyp T_5_symbol_exact_sequence] {m : ℕ} (hm : 2 ≤ m) (x : D5Tensor) (hx : x ∈ d5SymTF m)
    (A : d5SymTF (m - 2)) (diff : d5SchoutenTF x - (A : D5Tensor) ∈ d5HessImage m) :
    d5Obstruction m (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk A := by
  obtain ⟨_, eq⟩ := (C_5_symbol_exact_sequence m hm).1 ⟨x, hx⟩
  rw [eq, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
  dsimp only
  exact diff

private theorem obstruction_of_ricci_potential [FT13TrialPotHyp T_5_poly_schouten_eta] [FT13TrialPotHyp T_5_symbol_exact_sequence] (r : ℕ) (H : D5Tensor)
    (hom : ∀ a b, H a b ∈ d5Hom (r + 2)) (sym : ∀ a b, H a b = H b a)
    (A : d5SymTF (r + 2 - 2)) (σ : D5Poly)
    (ric : d5LinRicci H = (2 : ℂ) • (A : D5Tensor) + d5EtaMul σ) :
    ∃ mem : d5TF H ∈ d5SymTF (r + 2),
      d5Obstruction (r + 2) (Submodule.Quotient.mk ⟨d5TF H, mem⟩) = Submodule.Quotient.mk A := by
  have mem : d5TF H ∈ d5SymTF (r + 2) := tf_mem_symTF H hom sym
  have trA : d5Trace (A : D5Tensor) = 0 := symTF_trace A.2
  have diff : d5SchoutenTF (d5TF H) - (A : D5Tensor) ∈ d5HessImage (r + 2) := by
    rw [schoutenTF_tf_of_ricci H A σ trA ric]
    exact Submodule.mem_map.mpr ⟨(1 / 8 : ℂ) • d5Trace H, Submodule.smul_mem _ _ (trace_mem_hom H hom),
      map_smul d5Hess0 (1 / 8 : ℂ) (d5Trace H)⟩
  exact ⟨mem, obstruction_mk_of_hess (m := r + 2) (by omega) (d5TF H) mem A diff⟩

private theorem hom_pderiv (m : ℕ) (i : Index) (T : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous m (MvPowerSeries.pderiv i T) =
      d5PD i (appendixCSpatialHomogeneous (m + 1) T) := by
  change _ = MvPolynomial.pderiv i _
  ext d
  have hs : (d + Finsupp.single i 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [MvPolynomial.coeff_pderiv, appendixCSpatialHomogeneousCoeff, appendixCSpatialHomogeneousCoeff,
    MvPowerSeries.coeff_pderiv, hs]
  by_cases h : d.degree = m <;> simp [h]

private theorem hom_pderiv2 (r : ℕ) (a c : Index) (T : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous r (MvPowerSeries.pderiv a (MvPowerSeries.pderiv c T)) =
      d5PD a (d5PD c (appendixCSpatialHomogeneous (r + 2) T)) :=
  (hom_pderiv r a _).trans (congrArg (d5PD a) (hom_pderiv (r + 1) c T))

private theorem d5LinRicci_apply (H : D5Tensor) (b c : Index) :
    d5LinRicci H b c = ∑ a, ∑ d, metricInverse a d • ((1 / 2 : ℂ) •
      (d5PD a (d5PD c (H b d)) + d5PD b (d5PD d (H a c)) -
        d5PD a (d5PD d (H b c)) - d5PD b (d5PD c (H a d)))) := by
  simp only [d5LinRicci, d5LinRiemann, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, d5Ev4, d5Ev2, d5Ev1,
    LinearMap.proj_apply]

private theorem hom_seriesRicci (r : ℕ) (T : Index → Index → MvPowerSeries Index ℂ) (b c : Index) :
    appendixCSpatialHomogeneous r (seriesLinRicci T b c) =
      d5LinRicci (fun a b => appendixCSpatialHomogeneous (r + 2) (T a b)) b c := by
  rw [d5LinRicci_apply]
  simp only [seriesLinRicci, map_sum, map_smul, map_add, map_sub, hom_pderiv2]

private theorem taylor_const_mul (c : ℂ) (g : Point → ℂ) (hg : AnalyticAt ℂ g 0)
    (h : AnalyticAt ℂ (fun x => c * g x) 0) :
    taylor (fun x => c * g x) h = c • taylor g hg := by
  rw [taylor_germ_eq (fun x => c * g x) ((fun _ => c) * g) h (analyticAt_const.mul hg)
      (Eventually.of_forall fun _ => rfl),
    taylor_mul _ _ analyticAt_const hg, taylor_constant, MvPowerSeries.smul_eq_C_mul]

private theorem optical_potential_of_series_ricci [FT13TrialPotHyp T_5_poly_schouten_eta] [FT13TrialPotHyp T_5_symbol_exact_sequence] [FT13TrialPotHyp T_c_1_spatial_radial_eval]
    (F : Point → Index → Index → ℂ) (hF : ∀ a b, AnalyticAt ℂ (fun x => F x a b) 0)
    (sym : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, F x a b = F x b a)
    (Aq : ∀ r, d5SymTF (r + 2 - 2))
    (s : ℕ → D5Poly)
    (ric : ∀ r b c, appendixCSpatialHomogeneous r
        (seriesLinRicci (fun a b => taylor (fun x => F x a b) (hF a b)) b c) =
      (2 : ℂ) • (Aq r : D5Tensor) b c + metric b c • s r) :
    AnalyticAt ℂ (markedTraceFree F) 0 ∧
    ∀ r, ∃ h : d5SymTF (r + 2),
      d5Obstruction (r + 2) (Submodule.Quotient.mk h) = (Submodule.Quotient.mk (Aq r) : D5Q (r + 2)) ∧
      ∀ x : Index → ℂ, ∀ i j,
        MvPolynomial.eval x (h.1 i j) = ampTaylorCoeff (fun t : ℂ => markedTraceFree F (t • x) i j) (r + 2) := by
  obtain ⟨T, hT⟩ : ∃ T : Index → Index → MvPowerSeries Index ℂ,
      ∀ a b, T a b = taylor (fun x => F x a b) (hF a b) :=
    ⟨fun a b => taylor (fun x => F x a b) (hF a b), fun _ _ => rfl⟩
  have htrc (c d : Index) : AnalyticAt ℂ (fun x => metricInverse c d * F x c d) 0 :=
    (analyticAt_const (v := metricInverse c d)).mul (hF c d)
  have htrIn (c : Index) : AnalyticAt ℂ (fun x => ∑ d, metricInverse c d * F x c d) 0 :=
    Finset.univ.analyticAt_fun_sum (fun d _ => htrc c d)
  have htr : AnalyticAt ℂ (fun x => ∑ c, ∑ d, metricInverse c d * F x c d) 0 :=
    Finset.univ.analyticAt_fun_sum (fun c _ => htrIn c)
  have hf (i j : Index) : AnalyticAt ℂ (fun x => markedTraceFree F x i j) 0 :=
    (hF i j).sub ((analyticAt_const (v := (1 / 4 : ℂ) * metric i j)).mul htr)
  have hfa : AnalyticAt ℂ (markedTraceFree F) 0 :=
    AnalyticAt.pi (f := fun i x => fun j => markedTraceFree F x i j)
      (fun i => AnalyticAt.pi (f := fun j x => markedTraceFree F x i j) (fun j => hf i j))
  have Tsym (a b : Index) : T a b = T b a := by
    rw [hT, hT]
    exact taylor_germ_eq _ _ _ _ (sym.mono fun x hx => hx a b)
  have Ttr : taylor (fun x => ∑ c, ∑ d, metricInverse c d * F x c d) htr =
      ∑ c, ∑ d, metricInverse c d • T c d := by
    rw [taylor_finset_sum Finset.univ (fun c x => ∑ d, metricInverse c d * F x c d) htrIn]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [taylor_finset_sum Finset.univ (fun d x => metricInverse c d * F x c d) (htrc c)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hT]
    exact taylor_const_mul _ _ (hF c d) _
  have Tf (i j : Index) : taylor (fun x => markedTraceFree F x i j) (hf i j) =
      T i j - ((1 / 4 : ℂ) * metric i j) • ∑ c, ∑ d, metricInverse c d • T c d := by
    rw [taylor_germ_eq (fun x => markedTraceFree F x i j)
        ((fun x => F x i j) - ((fun _ => (1 / 4 : ℂ) * metric i j) *
          fun x => ∑ c, ∑ d, metricInverse c d * F x c d))
        (hf i j) ((hF i j).sub (analyticAt_const.mul htr)) (Eventually.of_forall fun _ => rfl),
      taylor_sub _ _ (hF i j) (analyticAt_const.mul htr),
      taylor_mul _ _ analyticAt_const htr, taylor_constant, Ttr, ← hT i j,
      ← MvPowerSeries.smul_eq_C_mul]
  have Tric (r : ℕ) (b c : Index) : appendixCSpatialHomogeneous r (seriesLinRicci T b c) =
      (2 : ℂ) • (Aq r : D5Tensor) b c + metric b c • s r := by
    have eT : (fun a b => taylor (fun x => F x a b) (hF a b)) = T :=
      funext fun a => funext fun b => (hT a b).symm
    rw [← eT]
    exact ric r b c
  refine ⟨hfa, fun r => ?_⟩
  have Hhom (a b : Index) : appendixCSpatialHomogeneous (r + 2) (T a b) ∈ d5Hom (r + 2) :=
    appendixCSpatialHomogeneousMem _ _
  have Hsym (a b : Index) : appendixCSpatialHomogeneous (r + 2) (T a b) =
      appendixCSpatialHomogeneous (r + 2) (T b a) := by rw [Tsym a b]
  have Hric : d5LinRicci (fun a b => appendixCSpatialHomogeneous (r + 2) (T a b)) =
      (2 : ℂ) • (Aq r : D5Tensor) + d5EtaMul (s r) := by
    funext b c
    rw [← hom_seriesRicci r T b c, Tric r b c]
    simp only [Pi.add_apply, Pi.smul_apply, d5EtaMul_apply]
  obtain ⟨mem, ob⟩ := obstruction_of_ricci_potential r _ Hhom Hsym (Aq r) (s r) Hric
  refine ⟨⟨_, mem⟩, ob, fun x i j => ?_⟩
  rw [show ampTaylorCoeff (fun t : ℂ => markedTraceFree F (t • x) i j) (r + 2) = _ from
    (appendixCSpatialRadialEval (fun y => markedTraceFree F y i j) (hf i j) (r + 2) x).symm, Tf i j]
  refine congrArg (MvPolynomial.eval x) ?_
  dsimp only
  rw [d5TF_entry, d5Trace_apply]
  simp only [map_sub, map_smul, map_sum, smul_smul]

private def TaylorRep (f : Point → ℂ) (s : MvPowerSeries Index ℂ) : Prop :=
  ∃ hf : AnalyticAt ℂ f 0, taylor f hf = s

private theorem TaylorRep.of (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) : TaylorRep f (taylor f hf) := ⟨hf, rfl⟩

private theorem TaylorRep.unique {f : Point → ℂ} {s t : MvPowerSeries Index ℂ}
    (h : TaylorRep f s) (k : TaylorRep f t) : s = t := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := k
  rfl

private theorem TaylorRep.germ {f g : Point → ℂ} {s : MvPowerSeries Index ℂ}
    (h : TaylorRep f s) (e : f =ᶠ[𝓝 0] g) : TaylorRep g s := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨hf.congr e, (taylor_germ_eq f g hf (hf.congr e) e).symm⟩

private theorem TaylorRep.add {f g : Point → ℂ} {s t : MvPowerSeries Index ℂ}
    (h : TaylorRep f s) (k : TaylorRep g t) : TaylorRep (fun x => f x + g x) (s + t) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := k
  exact ⟨hf.add hg, taylor_add f g hf hg⟩

private theorem TaylorRep.sub {f g : Point → ℂ} {s t : MvPowerSeries Index ℂ}
    (h : TaylorRep f s) (k : TaylorRep g t) : TaylorRep (fun x => f x - g x) (s - t) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := k
  exact ⟨hf.sub hg, taylor_sub f g hf hg⟩

private theorem TaylorRep.smul {f : Point → ℂ} {s : MvPowerSeries Index ℂ} (c : ℂ)
    (h : TaylorRep f s) : TaylorRep (fun x => c * f x) (c • s) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨(analyticAt_const (v := c)).mul hf, taylor_const_mul c f hf _⟩

private theorem TaylorRep.sum {ι : Type*} (u : Finset ι) {f : ι → Point → ℂ} {S : ι → MvPowerSeries Index ℂ}
    (h : ∀ i, TaylorRep (f i) (S i)) : TaylorRep (fun x => ∑ i ∈ u, f i x) (∑ i ∈ u, S i) := by
  choose hf e using h
  exact ⟨u.analyticAt_fun_sum (fun i _ => hf i),
    (taylor_finset_sum u f hf).trans (Finset.sum_congr rfl (fun i _ => e i))⟩

private theorem TaylorRep.deriv {f : Point → ℂ} {s : MvPowerSeries Index ℂ} (a : Index)
    (h : TaylorRep f s) : TaylorRep (markedD a f) (MvPowerSeries.pderiv a s) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨analytic_direction f hf (Pi.single a 1), taylor_direction f hf a⟩

private theorem hom_of_finiteTaylor {m : ℕ} {f : Point → ℂ} {hf : AnalyticAt ℂ f 0} {p : D5Poly}
    (hp : p ∈ d5Hom m) (h : FiniteSpatialTaylor m hf p) :
    appendixCSpatialHomogeneous m (taylor f hf) = p := by
  ext d
  rw [appendixCSpatialHomogeneousCoeff]
  by_cases hd : d.degree = m
  · rw [ite_eq_left hd]
    exact h d hd
  · rw [ite_eq_right hd]
    symm
    by_contra ne
    have hw := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp) ne
    change Finsupp.weight (fun _ : Index => (1 : ℕ)) d = m at hw
    rw [← Finsupp.degree_eq_weight_one] at hw
    exact hd hw

private theorem symTF_entry_hom {k : ℕ} {A : D5Tensor} (h : A ∈ d5SymTF k) (a b : Index) : A a b ∈ d5Hom k := by
  unfold d5SymTF at h
  have hh := (Submodule.mem_inf.mp (Submodule.mem_inf.mp h).1).1
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hh
  exact hh a b

private theorem optical_potential_of_ricci_field [FT13TrialPotHyp T_5_poly_schouten_eta] [FT13TrialPotHyp T_5_symbol_exact_sequence] [FT13TrialPotHyp T_c_1_spatial_radial_eval]
    (F : Point → Index → Index → ℂ) (hF : ∀ a b, AnalyticAt ℂ (fun x => F x a b) 0)
    (sym : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, F x a b = F x b a)
    (A : Point → Index → Index → ℂ) (hA : ∀ a b, AnalyticAt ℂ (fun x => A x a b) 0)
    (σ : Point → ℂ) (hσ : AnalyticAt ℂ σ 0)
    (ric : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      markedLinRicci F x b c = 2 * A x b c + metric b c * σ x)
    (Aq : ∀ r, d5SymTF (r + 2 - 2))
    (taylorA : ∀ r b c, FiniteSpatialTaylor r (hA b c) ((Aq r : D5Tensor) b c)) :
    AnalyticAt ℂ (markedTraceFree F) 0 ∧
    ∀ r, ∃ h : d5SymTF (r + 2),
      d5Obstruction (r + 2) (Submodule.Quotient.mk h) = (Submodule.Quotient.mk (Aq r) : D5Q (r + 2)) ∧
      ∀ x : Index → ℂ, ∀ i j,
        MvPolynomial.eval x (h.1 i j) = ampTaylorCoeff (fun t : ℂ => markedTraceFree F (t • x) i j) (r + 2) := by
  let T : Index → Index → MvPowerSeries Index ℂ := fun a b => taylor (fun x => F x a b) (hF a b)
  have base (a b : Index) : TaylorRep (fun x => F x a b) (T a b) := TaylorRep.of _ (hF a b)
  have left (b c : Index) : TaylorRep (fun x => markedLinRicci F x b c) (seriesLinRicci T b c) := by
    unfold markedLinRicci seriesLinRicci
    refine TaylorRep.sum _ (fun a => TaylorRep.sum _ (fun d => ?_))
    refine TaylorRep.smul _ (TaylorRep.smul _ ?_)
    exact (((((base b d).deriv c).deriv a).add (((base a c).deriv d).deriv b)).sub
      (((base b c).deriv d).deriv a)).sub (((base a d).deriv c).deriv b)
  have right (b c : Index) : TaylorRep (fun x => 2 * A x b c + metric b c * σ x)
      ((2 : ℂ) • taylor (fun x => A x b c) (hA b c) + metric b c • taylor σ hσ) :=
    ((TaylorRep.of _ (hA b c)).smul 2).add ((TaylorRep.of _ hσ).smul (metric b c))
  have series (b c : Index) : seriesLinRicci T b c =
      (2 : ℂ) • taylor (fun x => A x b c) (hA b c) + metric b c • taylor σ hσ :=
    ((left b c).germ (ric.mono fun x hx => hx b c)).unique (right b c)
  refine optical_potential_of_series_ricci F hF sym Aq
    (fun r => appendixCSpatialHomogeneous r (taylor σ hσ)) (fun r b c => ?_)
  change appendixCSpatialHomogeneous r (seriesLinRicci T b c) = _
  rw [series b c, map_add, map_smul, map_smul,
    hom_of_finiteTaylor (m := r) (symTF_entry_hom (Aq r).2 b c) (taylorA r b c)]

private theorem sum_rot3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (g : α → β → γ → ℂ) :
    ∑ q, ∑ k, ∑ l, g q k l = ∑ l, ∑ q, ∑ k, g q k l := by
  calc _ = ∑ q, ∑ l, ∑ k, g q k l := Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum_rot3' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (g : α → β → γ → ℂ) :
    ∑ q, ∑ k, ∑ l, g q k l = ∑ k, ∑ l, ∑ q, g q k l :=
  (sum_rot3 g).trans (sum_rot3 fun l q k => g q k l)

private theorem sum_swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (g : α → β → γ → δ → ℂ) :
    ∑ a, ∑ d, ∑ p, ∑ l, g a d p l = ∑ p, ∑ l, ∑ a, ∑ d, g a d p l :=
  (Finset.sum_congr rfl fun a _ => sum_rot3' (g a)).trans (sum_rot3' fun a p l => ∑ d, g a d p l)

private theorem contract_metric (Ψ : Matrix (Fin 4) Index ℂ) (κ : ℂ)
    (hΨ : ∀ p l, ∑ a, ∑ d, metricInverse a d * (Ψ p a * Ψ l d) = if p = l then κ else 0)
    (f : Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ d, metricInverse a d * ∑ p, ∑ l, Ψ p a * Ψ l d * f p l = κ * ∑ p, f p p := by
  calc ∑ a, ∑ d, metricInverse a d * ∑ p, ∑ l, Ψ p a * Ψ l d * f p l
      = ∑ a, ∑ d, ∑ p, ∑ l, f p l * (metricInverse a d * (Ψ p a * Ψ l d)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ p, ∑ l, ∑ a, ∑ d, f p l * (metricInverse a d * (Ψ p a * Ψ l d)) := sum_swap4 _
    _ = ∑ p, ∑ l, f p l * (if p = l then κ else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← hΨ p l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = κ * ∑ p, f p p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring

private def pushSecond (Ψ : Matrix (Fin 4) Index ℂ) (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ)
    (α β γ δ : Index) : ℂ :=
  ∑ p, Ψ p α * ∑ q, Ψ q β * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 γ * Ψ kl.2 δ) * D p q kl.1 kl.2

private theorem ricci_algebra (Ψ : Matrix (Fin 4) Index ℂ) (κ : ℂ)
    (hΨ : ∀ p l, ∑ a, ∑ d, metricInverse a d * (Ψ p a * Ψ l d) = if p = l then κ else 0)
    (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) (b c : Index) :
    ∑ a, ∑ d, metricInverse a d * ((1 / 2 : ℂ) *
      (pushSecond Ψ D a c b d + pushSecond Ψ D b d a c -
        pushSecond Ψ D a d b c - pushSecond Ψ D b c a d)) =
    κ * ∑ k, ∑ q, Ψ k b * Ψ q c *
      ∑ a, (1 / 2 : ℂ) * (D a q k a + D k a a q - D a a k q - D k q a a) := by
  have t1 : ∑ a, ∑ d, metricInverse a d * pushSecond Ψ D a c b d =
      κ * ∑ p, ∑ q, ∑ k, Ψ q c * Ψ k b * D p q k p := by
    rw [← contract_metric Ψ κ hΨ (fun p l => ∑ q, ∑ k, Ψ q c * Ψ k b * D p q k l)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
    simp only [pushSecond, Fintype.sum_prod_type, Fin.sum_univ_four]
    ring
  have t2 : ∑ a, ∑ d, metricInverse a d * pushSecond Ψ D b d a c =
      κ * ∑ k, ∑ p, ∑ l, Ψ p b * Ψ l c * D p k k l := by
    rw [← contract_metric Ψ κ hΨ (fun k q => ∑ p, ∑ l, Ψ p b * Ψ l c * D p q k l)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
    simp only [pushSecond, Fintype.sum_prod_type, Fin.sum_univ_four]
    ring
  have t3 : ∑ a, ∑ d, metricInverse a d * pushSecond Ψ D a d b c =
      κ * ∑ p, ∑ k, ∑ l, Ψ k b * Ψ l c * D p p k l := by
    rw [← contract_metric Ψ κ hΨ (fun p q => ∑ k, ∑ l, Ψ k b * Ψ l c * D p q k l)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
    simp only [pushSecond, Fintype.sum_prod_type, Fin.sum_univ_four]
    ring
  have t4 : ∑ a, ∑ d, metricInverse a d * pushSecond Ψ D b c a d =
      κ * ∑ k, ∑ p, ∑ q, Ψ p b * Ψ q c * D p q k k := by
    rw [← contract_metric Ψ κ hΨ (fun k l => ∑ p, ∑ q, Ψ p b * Ψ q c * D p q k l)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
    simp only [pushSecond, Fintype.sum_prod_type, Fin.sum_univ_four]
    ring
  have e : ∀ a d, metricInverse a d * ((1 / 2 : ℂ) *
      (pushSecond Ψ D a c b d + pushSecond Ψ D b d a c -
        pushSecond Ψ D a d b c - pushSecond Ψ D b c a d)) =
      (1 / 2 : ℂ) * (metricInverse a d * pushSecond Ψ D a c b d) +
      (1 / 2 : ℂ) * (metricInverse a d * pushSecond Ψ D b d a c) -
      (1 / 2 : ℂ) * (metricInverse a d * pushSecond Ψ D a d b c) -
      (1 / 2 : ℂ) * (metricInverse a d * pushSecond Ψ D b c a d) := fun a d => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, t1, t2, t3, t4]
  simp only [Fin.sum_univ_four]
  ring

private theorem hasFDerivAt_lincomb {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : Finset ι) (c : ι → ℂ) (g : ι → E → ℂ) (x : E)
    (hg : ∀ i ∈ u, DifferentiableAt ℂ (g i) x) :
    HasFDerivAt (fun y => ∑ i ∈ u, c i * g i y) (∑ i ∈ u, c i • fderiv ℂ (g i) x) x :=
  HasFDerivAt.fun_sum (fun i hi => (hg i hi).hasFDerivAt.const_mul (c i))

private theorem fderiv_lincomb {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : Finset ι) (c : ι → ℂ) (g : ι → E → ℂ) (x : E)
    (hg : ∀ i ∈ u, DifferentiableAt ℂ (g i) x) (v : E) :
    fderiv ℂ (fun y => ∑ i ∈ u, c i * g i y) x v = ∑ i ∈ u, c i * fderiv ℂ (g i) x v := by
  rw [(hasFDerivAt_lincomb u c g x hg).fderiv]
  simp

private theorem c1D_differentiableAt {f : C1Pt → ℂ} {z : C1Pt} (hf : AnalyticAt ℂ f z) (q : Fin 4) :
    DifferentiableAt ℂ (c1D q f) z :=
  hf.fderiv.differentiableAt.clm_apply (differentiableAt_const _)

private theorem markedD_comp (Ψ : Matrix (Fin 4) Index ℂ) (g : C1Pt → ℂ) (x : Index → ℂ)
    (hg : DifferentiableAt ℂ g (Ψ *ᵥ x)) (a : Index) :
    markedD a (fun y => g (Ψ *ᵥ y)) x = ∑ k, Ψ k a * c1D k g (Ψ *ᵥ x) := by
  let L : (Index → ℂ) →L[ℂ] C1Pt := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Ψ)
  have hd : HasFDerivAt (fun y => g (Ψ *ᵥ y)) ((fderiv ℂ g (Ψ *ᵥ x)).comp L) x :=
    hg.hasFDerivAt.comp x L.hasFDerivAt
  unfold markedD
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have hcol : L (Pi.single a 1) = ∑ k, Ψ k a • (Pi.single k (1 : ℂ) : C1Pt) := by
    ext k
    simp [L, Pi.single_apply]
  rw [hcol, map_sum]
  simp only [map_smul, smul_eq_mul, c1D]

private theorem push_second (Ψ : Matrix (Fin 4) Index ℂ) (H : C1Field) (x : Index → ℂ)
    (hH : ∀ k l, AnalyticAt ℂ (c1Comp H k l) (Ψ *ᵥ x)) (a c b d : Index) :
    markedD a (markedD c (fun y => pushTensor Ψ H y b d)) x =
      pushSecond Ψ (fun p q k l => c1D p (c1D q (c1Comp H k l)) (Ψ *ᵥ x)) a c b d := by
  let coef : Fin 4 × Fin 4 → ℂ := fun kl => Ψ kl.1 b * Ψ kl.2 d
  let G : C1Pt → ℂ := fun z => ∑ kl : Fin 4 × Fin 4, coef kl * c1Comp H kl.1 kl.2 z
  let g : Fin 4 → C1Pt → ℂ := fun q z => ∑ kl : Fin 4 × Fin 4, coef kl * c1D q (c1Comp H kl.1 kl.2) z
  let Φ : C1Pt → ℂ := fun z => ∑ q, Ψ q c * g q z
  have near : ∀ᶠ z in 𝓝 (Ψ *ᵥ x), ∀ kl : Fin 4 × Fin 4, AnalyticAt ℂ (c1Comp H kl.1 kl.2) z :=
    eventually_all.mpr fun kl => (hH kl.1 kl.2).eventually_analyticAt
  have cont : Tendsto (fun y : Index → ℂ => Ψ *ᵥ y) (𝓝 x) (𝓝 (Ψ *ᵥ x)) :=
    ((Matrix.mulVecLin Ψ).continuous_of_finiteDimensional).tendsto x
  have first : markedD c (fun y => pushTensor Ψ H y b d) =ᶠ[𝓝 x] fun y => Φ (Ψ *ᵥ y) := by
    filter_upwards [cont.eventually near] with y hy
    have hGd : DifferentiableAt ℂ G (Ψ *ᵥ y) :=
      (hasFDerivAt_lincomb Finset.univ coef (fun kl => c1Comp H kl.1 kl.2) _
        (fun kl _ => (hy kl).differentiableAt)).differentiableAt
    change markedD c (fun y => G (Ψ *ᵥ y)) y = _
    rw [markedD_comp Ψ G y hGd c]
    refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
    exact fderiv_lincomb Finset.univ coef (fun kl => c1Comp H kl.1 kl.2) _
      (fun kl _ => (hy kl).differentiableAt) _
  have hg (q : Fin 4) : DifferentiableAt ℂ (g q) (Ψ *ᵥ x) :=
    (hasFDerivAt_lincomb Finset.univ coef (fun kl => c1D q (c1Comp H kl.1 kl.2)) _
      (fun kl _ => c1D_differentiableAt (hH kl.1 kl.2) q)).differentiableAt
  have hΦ : DifferentiableAt ℂ Φ (Ψ *ᵥ x) :=
    (hasFDerivAt_lincomb Finset.univ (fun q => Ψ q c) g _ (fun q _ => hg q)).differentiableAt
  have step : markedD a (markedD c (fun y => pushTensor Ψ H y b d)) x =
      markedD a (fun y => Φ (Ψ *ᵥ y)) x := by
    show fderiv ℂ (markedD c (fun y => pushTensor Ψ H y b d)) x (Pi.single a 1) =
      fderiv ℂ (fun y => Φ (Ψ *ᵥ y)) x (Pi.single a 1)
    rw [first.fderiv_eq]
  rw [step, markedD_comp Ψ Φ x hΦ a]
  unfold pushSecond
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  change fderiv ℂ Φ (Ψ *ᵥ x) (Pi.single p 1) = _
  rw [fderiv_lincomb Finset.univ (fun q => Ψ q c) g _ (fun q _ => hg q)]
  refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
  exact fderiv_lincomb Finset.univ coef (fun kl => c1D q (c1Comp H kl.1 kl.2)) _
    (fun kl _ => c1D_differentiableAt (hH kl.1 kl.2) q) _

private theorem c1EtaInv_one (a : Fin 4) : c1EtaInv 1 a = 1 := by
  fin_cases a <;> simp [c1EtaInv]

private theorem markedLinRicci_push (Ψ : Matrix (Fin 4) Index ℂ) (κ : ℂ)
    (hΨ : ∀ p l, ∑ a, ∑ d, metricInverse a d * (Ψ p a * Ψ l d) = if p = l then κ else 0)
    (H : C1Field) (x : Index → ℂ) (hH : ∀ k l, AnalyticAt ℂ (c1Comp H k l) (Ψ *ᵥ x))
    (b c : Index) :
    markedLinRicci (pushTensor Ψ H) x b c =
      κ * ∑ k, ∑ q, Ψ k b * Ψ q c * c1LinRicci 1 H (Ψ *ᵥ x) k q := by
  unfold markedLinRicci
  simp only [push_second Ψ H x hH]
  rw [ricci_algebra Ψ κ hΨ]
  simp only [c1LinRicci, c1LinRiemann, c1EtaInv_one, one_mul]

private theorem markedToDiagonal_contract (p l : Fin 4) :
    ∑ a, ∑ d, metricInverse a d * (markedToDiagonal p a * markedToDiagonal l d) =
      if p = l then (1 / 2 : ℂ) else 0 := by
  fin_cases p <;> fin_cases l <;>
    norm_num [markedToDiagonal, Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, epsilonUpper, epsilonLower,
      Complex.ext_iff]

private theorem markedLinRicci_diagonal (H : C1Field) (x : Index → ℂ)
    (hH : ∀ k l, AnalyticAt ℂ (c1Comp H k l) (markedToDiagonal *ᵥ x)) (b c : Index) :
    markedLinRicci (pushTensor markedToDiagonal H) x b c =
      (1 / 2 : ℂ) * ∑ k, ∑ q, markedToDiagonal k b * markedToDiagonal q c *
        c1LinRicci 1 H (markedToDiagonal *ᵥ x) k q :=
  markedLinRicci_push markedToDiagonal (1 / 2) markedToDiagonal_contract H x hH b c

private theorem diag_marked_mul : diagonalToMarked * markedToDiagonal = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, diagonalToMarked, markedToDiagonal, Matrix.one_apply,
      Complex.ext_iff]

private theorem mulVec_round (x : Index → ℂ) : diagonalToMarked *ᵥ (markedToDiagonal *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, diag_marked_mul, Matrix.one_mulVec]

private theorem diag_gram (e c : Index) :
    ∑ a, diagonalToMarked e a * diagonalToMarked c a = 2 * metricInverse e c := by
  rcases e with ⟨e1, e2⟩
  rcases c with ⟨c1, c2⟩
  fin_cases e1 <;> fin_cases e2 <;> fin_cases c1 <;> fin_cases c2 <;>
    norm_num [Fin.sum_univ_four, diagonalToMarked, metricInverse, epsilonUpper, epsilonLower, Complex.ext_iff]

private theorem push_pull_gen (Φ : Matrix Index (Fin 4) ℂ) (Ψ : Matrix (Fin 4) Index ℂ) (h : Φ * Ψ = 1)
    (T : Index → Index → ℂ) (b c : Index) :
    ∑ k, ∑ q, Ψ k b * Ψ q c * ∑ ad : Index × Index, (Φ ad.1 k * Φ ad.2 q) * T ad.1 ad.2 = T b c := by
  have h1 (a b : Index) : ∑ k, Φ a k * Ψ k b = if a = b then 1 else 0 := by
    rw [← Matrix.mul_apply, h, Matrix.one_apply]
  calc _ = ∑ ad : Index × Index, (∑ k, Φ ad.1 k * Ψ k b) * (∑ q, Φ ad.2 q * Ψ q c) * T ad.1 ad.2 := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
        ring
    _ = T b c := by
        simp only [h1]
        rw [Finset.sum_eq_single (b, c) (fun ad _ hne => ?_) (fun hn => absurd (Finset.mem_univ _) hn)]
        · simp
        · rcases ad with ⟨a, d⟩
          by_cases ha : a = b
          · by_cases hd : d = c
            · exact absurd (by rw [ha, hd]) hne
            · simp [hd]
          · simp [ha]

private theorem c1D_comp (Φ : Matrix Index (Fin 4) ℂ) (g : (Index → ℂ) → ℂ) (y : C1Pt)
    (hg : DifferentiableAt ℂ g (Φ *ᵥ y)) (k : Fin 4) :
    c1D k (fun z => g (Φ *ᵥ z)) y = ∑ e, Φ e k * markedD e g (Φ *ᵥ y) := by
  let L : C1Pt →L[ℂ] (Index → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Φ)
  have hd : HasFDerivAt (fun z => g (Φ *ᵥ z)) ((fderiv ℂ g (Φ *ᵥ y)).comp L) y :=
    hg.hasFDerivAt.comp y L.hasFDerivAt
  unfold c1D
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have hcol : L (Pi.single k 1) = ∑ e, Φ e k • (Pi.single e (1 : ℂ) : Index → ℂ) := by
    ext e
    simp [L, Pi.single_apply]
  rw [hcol, map_sum]
  simp only [map_smul, smul_eq_mul, markedD]

private theorem fderiv_finsum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : Finset ι) (g : ι → E → ℂ) (x : E) (hg : ∀ i ∈ u, DifferentiableAt ℂ (g i) x) (v : E) :
    fderiv ℂ (fun y => ∑ i ∈ u, g i y) x v = ∑ i ∈ u, fderiv ℂ (g i) x v := by
  rw [(HasFDerivAt.fun_sum (fun i hi => (hg i hi).hasFDerivAt)).fderiv]
  simp

private theorem markedLinRicci_pushpull (H : C1Field) (S : (Index → ℂ) → Index → Index → ℂ) (x : Index → ℂ)
    (hH : ∀ k l, AnalyticAt ℂ (c1Comp H k l) (markedToDiagonal *ᵥ x))
    (hric : ∀ k q, c1LinRicci 1 H (markedToDiagonal *ᵥ x) k q =
      pullTensor diagonalToMarked S (markedToDiagonal *ᵥ x) k q) (b c : Index) :
    markedLinRicci (pushTensor markedToDiagonal H) x b c = (1 / 2 : ℂ) * S x b c := by
  rw [markedLinRicci_diagonal H x hH]
  simp only [hric, pullTensor, mulVec_round]
  rw [push_pull_gen diagonalToMarked markedToDiagonal diag_marked_mul (S x) b c]

private theorem cons_algebra (Φ : Matrix Index (Fin 4) ℂ)
    (gram : ∀ e c, ∑ a, Φ e a * Φ c a = 2 * metricInverse e c)
    (D : Index → Index → Index → ℂ)
    (cons : ∀ d, ∑ a, ∑ c, metricInverse a c * D c a d =
      (1 / 2 : ℂ) * ∑ a, ∑ b, metricInverse a b * D d a b) (b : Fin 4) :
    ∑ a, ∑ e, Φ e a * ∑ cd : Index × Index, (Φ cd.1 a * Φ cd.2 b) * D e cd.1 cd.2 =
      (1 / 2 : ℂ) * ∑ e, Φ e b * ∑ a, ∑ cd : Index × Index, (Φ cd.1 a * Φ cd.2 a) * D e cd.1 cd.2 := by
  have key : ∑ a, ∑ e, Φ e a * ∑ cd : Index × Index, (Φ cd.1 a * Φ cd.2 b) * D e cd.1 cd.2 =
      ∑ cd : Index × Index, Φ cd.2 b * ∑ e, (∑ a, Φ e a * Φ cd.1 a) * D e cd.1 cd.2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
    ring
  have key2 : ∑ e, Φ e b * ∑ a, ∑ cd : Index × Index, (Φ cd.1 a * Φ cd.2 a) * D e cd.1 cd.2 =
      ∑ e, Φ e b * ∑ cd : Index × Index, (∑ a, Φ cd.1 a * Φ cd.2 a) * D e cd.1 cd.2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
    ring
  rw [key, key2]
  simp only [gram]
  have c0 := cons (0, 0)
  have c1 := cons (0, 1)
  have c2 := cons (1, 0)
  have c3 := cons (1, 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, epsilonUpper, epsilonLower]
    at c0 c1 c2 c3 ⊢
  norm_num at c0 c1 c2 c3 ⊢
  linear_combination (2 * Φ (0, 0) b) * c0 + (2 * Φ (0, 1) b) * c1 +
    (2 * Φ (1, 0) b) * c2 + (2 * Φ (1, 1) b) * c3

private theorem pull_conserved (S : (Index → ℂ) → Index → Index → ℂ) (y : C1Pt)
    (hS : ∀ a b, AnalyticAt ℂ (fun z => S z a b) (diagonalToMarked *ᵥ y))
    (cons : ∀ b, markedDiv S (diagonalToMarked *ᵥ y) b =
      (1 / 2 : ℂ) * markedD b (markedTrace S) (diagonalToMarked *ᵥ y)) (b : Fin 4) :
    c1Div 1 (pullTensor diagonalToMarked S) b y =
      (1 / 2 : ℂ) * c1D b (fun z => c1Trace 1 (pullTensor diagonalToMarked S z)) y := by
  have hd (c d : Index) : DifferentiableAt ℂ (fun z => S z c d) (diagonalToMarked *ᵥ y) :=
    (hS c d).differentiableAt
  have hsum (coef : Index × Index → ℂ) : DifferentiableAt ℂ
      (fun x => ∑ cd : Index × Index, coef cd * S x cd.1 cd.2) (diagonalToMarked *ᵥ y) :=
    (hasFDerivAt_lincomb Finset.univ coef (fun cd x => S x cd.1 cd.2) _
      (fun cd _ => hd cd.1 cd.2)).differentiableAt
  have L1 (a : Fin 4) : c1D a (c1Comp (pullTensor diagonalToMarked S) a b) y =
      ∑ e, diagonalToMarked e a * ∑ cd : Index × Index,
        (diagonalToMarked cd.1 a * diagonalToMarked cd.2 b) *
          markedD e (fun z => S z cd.1 cd.2) (diagonalToMarked *ᵥ y) := by
    change c1D a (fun z => (fun x => ∑ cd : Index × Index,
      (diagonalToMarked cd.1 a * diagonalToMarked cd.2 b) * S x cd.1 cd.2) (diagonalToMarked *ᵥ z)) y = _
    rw [c1D_comp diagonalToMarked _ y (hsum _) a]
    refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
    exact fderiv_lincomb (ι := Index × Index) Finset.univ _ (fun cd x => S x cd.1 cd.2) _
      (fun cd _ => hd cd.1 cd.2) _
  have L2 : c1D b (fun z => c1Trace 1 (pullTensor diagonalToMarked S z)) y =
      ∑ e, diagonalToMarked e b * ∑ a, ∑ cd : Index × Index,
        (diagonalToMarked cd.1 a * diagonalToMarked cd.2 a) *
          markedD e (fun z => S z cd.1 cd.2) (diagonalToMarked *ᵥ y) := by
    simp only [c1Trace, c1EtaInv_one, one_mul]
    change c1D b (fun z => (fun x => ∑ a, ∑ cd : Index × Index,
      (diagonalToMarked cd.1 a * diagonalToMarked cd.2 a) * S x cd.1 cd.2) (diagonalToMarked *ᵥ z)) y = _
    rw [c1D_comp diagonalToMarked _ y
      ((HasFDerivAt.fun_sum (fun a _ => (hsum fun cd : Index × Index => diagonalToMarked cd.1 a *
        diagonalToMarked cd.2 a).hasFDerivAt)).differentiableAt) b]
    refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
    change fderiv ℂ (fun x => ∑ a, ∑ cd : Index × Index,
      (diagonalToMarked cd.1 a * diagonalToMarked cd.2 a) * S x cd.1 cd.2) _ (Pi.single e 1) = _
    rw [fderiv_finsum Finset.univ _ _ (fun a _ => hsum fun cd : Index × Index => diagonalToMarked cd.1 a *
      diagonalToMarked cd.2 a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact fderiv_lincomb (ι := Index × Index) Finset.univ _ (fun cd x => S x cd.1 cd.2) _
      (fun cd _ => hd cd.1 cd.2) _
  have L4 (d : Index) : markedD d (markedTrace S) (diagonalToMarked *ᵥ y) =
      ∑ a, ∑ b, metricInverse a b * markedD d (fun z => S z a b) (diagonalToMarked *ᵥ y) := by
    change fderiv ℂ (fun x => ∑ a, ∑ b, metricInverse a b * S x a b) _ (Pi.single d 1) = _
    rw [fderiv_finsum Finset.univ _ _ (fun a _ =>
      (hasFDerivAt_lincomb Finset.univ (fun b => metricInverse a b) (fun b x => S x a b) _
        (fun b _ => hd a b)).differentiableAt)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact fderiv_lincomb Finset.univ _ (fun b x => S x a b) _ (fun b _ => hd a b) _
  have cons' (d : Index) : ∑ a, ∑ c, metricInverse a c *
      markedD c (fun z => S z a d) (diagonalToMarked *ᵥ y) =
      (1 / 2 : ℂ) * ∑ a, ∑ b, metricInverse a b *
        markedD d (fun z => S z a b) (diagonalToMarked *ᵥ y) := by
    rw [← L4 d]
    exact cons d
  rw [L2]
  simp only [c1Div, c1EtaInv_one, one_mul, L1]
  exact cons_algebra diagonalToMarked diag_gram
    (fun e c d => markedD e (fun z => S z c d) (diagonalToMarked *ᵥ y)) cons' b

private theorem pullTensor_symm (Φ : Matrix Index (Fin 4) ℂ) (S : (Index → ℂ) → Index → Index → ℂ) (y : C1Pt)
    (h : ∀ a b, S (Φ *ᵥ y) a b = S (Φ *ᵥ y) b a) (k l : Fin 4) :
    pullTensor Φ S y k l = pullTensor Φ S y l k := by
  unfold pullTensor
  refine Fintype.sum_equiv (Equiv.prodComm Index Index) _ _ (fun ad => ?_)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [h]
  ring

private theorem pushTensor_symm (Ψ : Matrix (Fin 4) Index ℂ) (H : C1Field) (x : Index → ℂ)
    (h : ∀ k l, H (Ψ *ᵥ x) k l = H (Ψ *ᵥ x) l k) (a b : Index) :
    pushTensor Ψ H x a b = pushTensor Ψ H x b a := by
  unfold pushTensor
  refine Fintype.sum_equiv (Equiv.prodComm (Fin 4) (Fin 4)) _ _ (fun kl => ?_)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [h]
  ring

private theorem pull_analytic (Φ : Matrix Index (Fin 4) ℂ) (S : (Index → ℂ) → Index → Index → ℂ) (y : C1Pt)
    (hS : ∀ a b, AnalyticAt ℂ (fun z => S z a b) (Φ *ᵥ y)) (k l : Fin 4) :
    AnalyticAt ℂ (fun z => pullTensor Φ S z k l) y := by
  have hL : AnalyticAt ℂ (fun z : C1Pt => Φ *ᵥ z) y :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Φ)).analyticAt y
  exact Finset.univ.analyticAt_fun_sum
    (f := fun (ad : Index × Index) (z : C1Pt) => (Φ ad.1 k * Φ ad.2 l) * S (Φ *ᵥ z) ad.1 ad.2)
    (fun ad _ => analyticAt_const.mul
      (AnalyticAt.comp (g := fun z => S z ad.1 ad.2) (f := fun z : C1Pt => Φ *ᵥ z) (hS ad.1 ad.2) hL))

private theorem push_analytic (Ψ : Matrix (Fin 4) Index ℂ) (H : C1Field) (x : Index → ℂ)
    (hH : ∀ k l, AnalyticAt ℂ (c1Comp H k l) (Ψ *ᵥ x)) (a b : Index) :
    AnalyticAt ℂ (fun z => pushTensor Ψ H z a b) x := by
  have hL : AnalyticAt ℂ (fun z : Index → ℂ => Ψ *ᵥ z) x :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Ψ)).analyticAt x
  exact Finset.univ.analyticAt_fun_sum
    (f := fun (kl : Fin 4 × Fin 4) (z : Index → ℂ) => (Ψ kl.1 a * Ψ kl.2 b) * H (Ψ *ᵥ z) kl.1 kl.2)
    (fun kl _ => analyticAt_const.mul
      (AnalyticAt.comp (g := c1Comp H kl.1 kl.2) (f := fun z : Index → ℂ => Ψ *ᵥ z) (hH kl.1 kl.2) hL))

private theorem marked_ricci_potential [FT13TrialPotHyp T_c_1_potential_explicit] [FT13TrialPotHyp T_holo_osgood] (S : (Index → ℂ) → Index → Index → ℂ)
    (U : Set (Index → ℂ)) (hU : U ∈ 𝓝 0)
    (hS : ∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun z => S z a b) x)
    (sym : ∀ x ∈ U, ∀ a b, S x a b = S x b a)
    (cons : ∀ x ∈ U, ∀ b, markedDiv S x b = (1 / 2 : ℂ) * markedD b (markedTrace S) x) :
    ∃ F : (Index → ℂ) → Index → Index → ℂ, (∀ a b, AnalyticAt ℂ (fun x => F x a b) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Index → ℂ), ∀ a b, F x a b = F x b a) ∧
      ∀ᶠ x in 𝓝 (0 : Index → ℂ), ∀ b c, markedLinRicci F x b c = (1 / 2 : ℂ) * S x b c := by
  let SC : C1Field := pullTensor diagonalToMarked S
  have contΦ : Continuous (fun y : C1Pt => diagonalToMarked *ᵥ y) :=
    (Matrix.mulVecLin diagonalToMarked).continuous_of_finiteDimensional
  have hpre : (fun y : C1Pt => diagonalToMarked *ᵥ y) ⁻¹' U ∈ 𝓝 (0 : C1Pt) :=
    contΦ.continuousAt.preimage_mem_nhds (by rw [Matrix.mulVec_zero]; exact hU)
  have anaSC (y : C1Pt) (hy : diagonalToMarked *ᵥ y ∈ U) (k l : Fin 4) :
      AnalyticAt ℂ (fun z => SC z k l) y :=
    pull_analytic diagonalToMarked S y (hS _ hy) k l
  have zeroU : diagonalToMarked *ᵥ (0 : C1Pt) ∈ U := by
    rw [Matrix.mulVec_zero]
    exact mem_of_mem_nhds hU
  have hcont : ContinuousAt SC 0 :=
    continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun l => (anaSC 0 zeroU k l).continuousAt
  have hbd : {y : C1Pt | ‖SC y‖ ≤ ‖SC 0‖ + 1} ∈ 𝓝 (0 : C1Pt) := by
    filter_upwards [hcont (Metric.ball_mem_nhds (SC 0) one_pos)] with y hy
    have hd : dist (SC y) (SC 0) < 1 := mem_ball.mp hy
    calc ‖SC y‖ = ‖SC 0 + (SC y - SC 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖SC 0‖ + ‖SC y - SC 0‖ := norm_add_le _ _
      _ ≤ ‖SC 0‖ + 1 := by rw [← dist_eq_norm]; linarith
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre hbd)
  have inU (y : C1Pt) (hy : y ∈ c1Polydisc R) : diagonalToMarked *ᵥ y ∈ U := (hball hy).1
  have src : IsC1Source 1 R SC := by
    refine ⟨fun y hy => ?_, fun y hy a b => ?_, fun y hy b => ?_⟩
    · exact (differentiableAt_pi.mpr fun k => differentiableAt_pi.mpr fun l =>
        (anaSC y (inU y hy) k l).differentiableAt).differentiableWithinAt
    · exact pullTensor_symm diagonalToMarked S y (sym _ (inU y hy)) a b
    · exact pull_conserved S y (hS _ (inU y hy)) (cons _ (inU y hy)) b
  obtain ⟨c, C, hc, hC, P⟩ := C_c_1_potential_explicit 1 (Or.inl rfl)
  obtain ⟨hdiff, hsym, hric, -⟩ := P.1 R (‖SC 0‖ + 1) SC hR src (fun y hy => (hball hy).2)
  have hcR : 0 < c * R := mul_pos hc hR
  have anaH (z : C1Pt) (hz : z ∈ c1Polydisc (c * R)) (k l : Fin 4) :
      AnalyticAt ℂ (c1Comp (c1Potential 1 SC) k l) z :=
    C_holo_osgood C1Pt (c1Polydisc (c * R)) (c1Comp (c1Potential 1 SC) k l)
      (by exact Metric.isOpen_ball)
      (differentiableOn_pi.mp (differentiableOn_pi.mp hdiff k) l) z hz
  have contΨ : Continuous (fun x : Index → ℂ => markedToDiagonal *ᵥ x) :=
    (Matrix.mulVecLin markedToDiagonal).continuous_of_finiteDimensional
  have nearΨ : ∀ᶠ x in 𝓝 (0 : Index → ℂ), markedToDiagonal *ᵥ x ∈ c1Polydisc (c * R) :=
    contΨ.continuousAt.preimage_mem_nhds
      (by rw [Matrix.mulVec_zero]; exact Metric.ball_mem_nhds 0 hcR)
  refine ⟨pushTensor markedToDiagonal (c1Potential 1 SC), fun a b => ?_, ?_, ?_⟩
  · have h0 : markedToDiagonal *ᵥ (0 : Index → ℂ) ∈ c1Polydisc (c * R) := by
      rw [Matrix.mulVec_zero]
      exact mem_ball_self hcR
    exact push_analytic markedToDiagonal _ 0 (fun k l => anaH _ h0 k l) a b
  · filter_upwards [nearΨ] with x hx a b
    exact pushTensor_symm markedToDiagonal _ x (fun k l => hsym _ hx k l) a b
  · filter_upwards [nearΨ] with x hx b c'
    exact markedLinRicci_pushpull (c1Potential 1 SC) S x (fun k l => anaH _ hx k l)
      (fun k q => congrFun (congrFun (hric _ hx) k) q) b c'

private theorem smul_mem_ball_of_unit {R : ℝ} {x : Index → ℂ} (hx : x ∈ ball (0 : Index → ℂ) R) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (s : ℂ) • x ∈ ball (0 : Index → ℂ) R := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    _ = ‖x‖ := one_mul _
    _ < R := hx

private theorem clm_basis_sum (L : (Index → ℂ) →L[ℂ] ℂ) (x : Index → ℂ) :
    L x = ∑ b, x b * L (Pi.single b 1) := by
  have e : x = ∑ b, x b • (Pi.single b (1 : ℂ) : Index → ℂ) := by
    ext c
    simp [Pi.single_apply]
  calc L x = L (∑ b, x b • (Pi.single b (1 : ℂ) : Index → ℂ)) := congrArg L e
    _ = ∑ b, x b * L (Pi.single b 1) := by simp only [map_sum, map_smul, smul_eq_mul]

private theorem radial_primitive [FT13TrialPotHyp T_holo_interval_integral_fderiv] [FT13TrialPotHyp T_holo_osgood] (ω : Index → (Index → ℂ) → ℂ) (R : ℝ)
    (ana : ∀ x ∈ ball (0 : Index → ℂ) R, ∀ b, AnalyticAt ℂ (ω b) x)
    (closed : ∀ x ∈ ball (0 : Index → ℂ) R, ∀ a b, markedD a (ω b) x = markedD b (ω a) x) :
    (∀ x ∈ ball (0 : Index → ℂ) R, AnalyticAt ℂ (radialPrimitive ω) x) ∧
    ∀ x ∈ ball (0 : Index → ℂ) R, ∀ a, markedD a (radialPrimitive ω) x = ω a x := by
  have ray : Continuous (fun q : (Index → ℂ) × ℝ => ((q.2 : ℂ) • q.1)) :=
    (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
  have contω (b : Index) : ContinuousOn (ω b) (ball (0 : Index → ℂ) R) :=
    fun y hy => (ana y hy b).continuousAt.continuousWithinAt
  have cont : ContinuousOn (fun q : (Index → ℂ) × ℝ => ∑ b, q.1 b * ω b ((q.2 : ℂ) • q.1))
      (ball (0 : Index → ℂ) R ×ˢ Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum _ (fun b _ => ?_)
    refine ((continuous_apply b).comp continuous_fst).continuousOn.mul ?_
    exact (contω b).comp ray.continuousOn (fun q hq => smul_mem_ball_of_unit hq.1 hq.2)
  have hω (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Index → ℂ) (hx : x ∈ ball (0 : Index → ℂ) R)
      (b : Index) :
      HasFDerivAt (fun y : Index → ℂ => ω b ((s : ℂ) • y))
        ((fderiv ℂ (ω b) ((s : ℂ) • x)).comp ((s : ℂ) • ContinuousLinearMap.id ℂ (Index → ℂ))) x :=
    HasFDerivAt.comp (g := ω b) (f := fun y : Index → ℂ => (s : ℂ) • y) x
      (ana _ (smul_mem_ball_of_unit hx hs) b).differentiableAt.hasFDerivAt
      ((hasFDerivAt_id x).const_smul (s : ℂ))
  have hΦ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Index → ℂ) (hx : x ∈ ball (0 : Index → ℂ) R) :
      HasFDerivAt (fun y : Index → ℂ => ∑ b, y b * ω b ((s : ℂ) • y))
        (∑ b, (x b • (fderiv ℂ (ω b) ((s : ℂ) • x)).comp
            ((s : ℂ) • ContinuousLinearMap.id ℂ (Index → ℂ)) +
          ω b ((s : ℂ) • x) • ContinuousLinearMap.proj b)) x :=
    HasFDerivAt.fun_sum (fun b _ => (hasFDerivAt_apply b x).mul (hω s hs x hx b))
  have diff : ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℂ (fun x => ∑ b, x b * ω b ((s : ℂ) • x)) (ball (0 : Index → ℂ) R) :=
    fun s hs x hx => (hΦ s hs x hx).differentiableAt.differentiableWithinAt
  obtain ⟨diffP, fd⟩ := C_holo_interval_integral_fderiv (Index → ℂ) (ball (0 : Index → ℂ) R)
    (fun x s => ∑ b, x b * ω b ((s : ℂ) • x)) 0 1 isOpen_ball zero_le_one cont diff
  have anaP : AnalyticOnNhd ℂ (radialPrimitive ω) (ball (0 : Index → ℂ) R) :=
    C_holo_osgood (Index → ℂ) (ball (0 : Index → ℂ) R) (radialPrimitive ω) isOpen_ball diffP
  refine ⟨fun x hx => anaP x hx, fun x hx a => ?_⟩
  let I : ℝ → ℂ := fun s => ω a ((s : ℂ) • x) + (s : ℂ) * ∑ b, x b * markedD b (ω a) ((s : ℂ) • x)
  have key : EqOn (fun s : ℝ => fderiv ℂ (fun y => ∑ b, y b * ω b ((s : ℂ) • y)) x (Pi.single a 1))
      I (uIcc 0 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hc : ∀ b, fderiv ℂ (ω b) ((s : ℂ) • x) (Pi.single a 1) = markedD b (ω a) ((s : ℂ) • x) :=
      fun b => closed _ (smul_mem_ball_of_unit hx hs) a b
    simp only [(hΦ s hs x hx).fderiv, _root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul, hc, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, I]
    rw [add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (s : ℂ) * ω a ((s : ℂ) • x)) (I s) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • x) ((1 : ℂ) • x) s := h1.smul_const x
    have h3 : HasDerivAt (fun s : ℝ => ω a ((s : ℂ) • x))
        ((fderiv ℂ (ω a) ((s : ℂ) • x)).restrictScalars ℝ ((1 : ℂ) • x)) s :=
      HasFDerivAt.comp_hasDerivAt_of_eq s
        ((ana _ (smul_mem_ball_of_unit hx hs) a).differentiableAt.hasFDerivAt.restrictScalars ℝ) h2 rfl
    refine (h1.mul h3).congr_deriv ?_
    simp only [one_mul, one_smul, ContinuousLinearMap.coe_restrictScalars', I]
    rw [clm_basis_sum (fderiv ℂ (ω a) ((s : ℂ) • x)) x]
    rfl
  have rayx : Continuous (fun s : ℝ => (s : ℂ) • x) := Complex.continuous_ofReal.smul continuous_const
  have maps : MapsTo (fun s : ℝ => (s : ℂ) • x) (uIcc 0 1) (ball (0 : Index → ℂ) R) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact smul_mem_ball_of_unit hx hs
  have cD (b : Index) : ContinuousOn (markedD b (ω a)) (ball (0 : Index → ℂ) R) := fun y hy =>
    ((ana y hy a).fderiv.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hint : IntervalIntegrable I MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    show ContinuousOn (fun s : ℝ => ω a ((s : ℂ) • x) +
      (s : ℂ) * ∑ b, x b * markedD b (ω a) ((s : ℂ) • x)) (uIcc 0 1)
    refine ((contω a).comp rayx.continuousOn maps).add ?_
    refine Complex.continuous_ofReal.continuousOn.mul ?_
    exact continuousOn_finsetSum _
      (fun b _ => continuousOn_const.mul ((cD b).comp rayx.continuousOn maps))
  calc markedD a (radialPrimitive ω) x
      = ∫ s in (0 : ℝ)..1, fderiv ℂ (fun y => ∑ b, y b * ω b ((s : ℂ) • y)) x (Pi.single a 1) :=
        fd x hx (Pi.single a 1)
    _ = ∫ s in (0 : ℝ)..1, I s := intervalIntegral.integral_congr key
    _ = ((1 : ℝ) : ℂ) * ω a (((1 : ℝ) : ℂ) • x) - ((0 : ℝ) : ℂ) * ω a (((0 : ℝ) : ℂ) • x) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    _ = ω a x := by simp

private theorem eventually_zero_of_hom [FT13TrialPotHyp T_c_1_spatial_radial_eval] (f : Point → ℂ) (hf : AnalyticAt ℂ f 0)
    (h : ∀ n, appendixCSpatialHomogeneous n (taylor f hf) = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0 : Point) (half_pos hR)] with x hx
  have hx' : ‖x‖ < R / 2 := mem_ball_zero_iff.mp hx
  have dif : DifferentiableOn ℂ (fun t : ℂ => f (t • x)) (ball (0 : ℂ) 2) := by
    intro t ht
    have ht' : ‖t‖ < 2 := mem_ball_zero_iff.mp ht
    have hin : t • x ∈ ball (0 : Point) R := by
      rw [mem_ball_zero_iff, norm_smul]
      calc ‖t‖ * ‖x‖ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
        _ < R := by linarith
    have ha : AnalyticAt ℂ f (t • x) := hball hin
    exact (DifferentiableAt.comp (f := fun y : ℂ => y • x) t ha.differentiableAt
      (differentiableAt_id.smul_const x)).differentiableWithinAt
  have one : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_one]
    norm_num
  have hs := Complex.hasSum_taylorSeries_on_ball dif one
  have hs' : HasSum (fun _ : ℕ => (0 : ℂ)) (f ((1 : ℂ) • x)) := by
    convert hs using 1
    funext n
    have e := appendixCSpatialRadialEval f hf n x
    rw [h n, map_zero] at e
    rw [sub_zero, one_pow, one_smul]
    exact e
  have z := hs'.unique hasSum_zero
  rw [one_smul] at z
  rw [z]
  rfl

private theorem TaylorRep.eventually_zero [FT13TrialPotHyp T_c_1_spatial_radial_eval] {f : Point → ℂ} {s : MvPowerSeries Index ℂ} (h : TaylorRep f s)
    (hs : ∀ n, appendixCSpatialHomogeneous n s = 0) : ∀ᶠ x in 𝓝 (0 : Point), f x = 0 := by
  obtain ⟨hf, rfl⟩ := h
  filter_upwards [eventually_zero_of_hom f hf hs] with x hx
  exact hx

private theorem analytic_markedD {f : Point → ℂ} {x : Point} (hf : AnalyticAt ℂ f x) (a : Index) :
    AnalyticAt ℂ (markedD a f) x := by
  obtain ⟨p, r, hp⟩ := hf
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1)).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private theorem symTF_symm {k : ℕ} {A : D5Tensor} (h : A ∈ d5SymTF k) (a b : Index) : A a b = A b a := by
  unfold d5SymTF at h
  have hh := (Submodule.mem_inf.mp (Submodule.mem_inf.mp h).1).2
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply] at hh
  exact sub_eq_zero.mp (hh a b)

private theorem d5Div_apply (A : D5Tensor) (b : Index) :
    d5Div A b = ∑ a, ∑ c, metricInverse a c • d5PD c (A a b) := by
  simp [d5Div, d5Ev2, d5Ev1]

private theorem d5Ext_apply (α : D5Vec) (a b : Index) : d5Ext α a b = d5PD a (α b) - d5PD b (α a) := by
  simp [d5Ext, d5Ev1]

private theorem eta_contract (c b : Index) : ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := by
  have h := congrFun (congrFun metric_mul_self c) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h, metricInverse_eq_metric]
  exact Finset.sum_congr rfl fun a _ => by rw [metric_symmetric a c]

private theorem source_contract (D : Index → ℂ) (b : Index) :
    ∑ a, ∑ c, D c * (metricInverse a c * metric a b) = D b := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, eta_contract, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem markedD_source (c : Index) {f g : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (α β k : ℂ) :
    markedD c (fun z => α * f z + β * (g z * k)) x = α * markedD c f x + β * (markedD c g x * k) := by
  show fderiv ℂ (fun z => α * f z + β * (g z * k)) x (Pi.single c 1) =
    α * fderiv ℂ f x (Pi.single c 1) + β * (fderiv ℂ g x (Pi.single c 1) * k)
  rw [((hf.hasFDerivAt.const_mul α).fun_add ((hg.hasFDerivAt.mul_const k).const_mul β)).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem closed_germ_facts [FT13TrialPotHyp T_c_1_spatial_radial_eval] (A : Point → Index → Index → ℂ)
    (hA : ∀ a b, AnalyticAt ℂ (fun x => A x a b) 0)
    (Aq : ∀ r, d5SymTF (r + 2 - 2))
    (taylorA : ∀ r a b, FiniteSpatialTaylor r (hA a b) ((Aq r : D5Tensor) a b))
    (closed : ∀ r, d5Ext (d5Div (Aq r : D5Tensor)) = 0) :
    ∀ᶠ x in 𝓝 (0 : Point),
      ((∀ a b, AnalyticAt ℂ (fun y => A y a b) x) ∧ (∀ a b, A x a b = A x b a)) ∧
      ((∑ a, ∑ b, metricInverse a b * A x a b = 0) ∧
        ∀ a b, markedD a (fun y => markedDiv A y b) x = markedD b (fun y => markedDiv A y a) x) := by
  let T : Index → Index → MvPowerSeries Index ℂ := fun a b => taylor (fun x => A x a b) (hA a b)
  have base (a b : Index) : TaylorRep (fun x => A x a b) (T a b) := TaylorRep.of _ (hA a b)
  have homT (r : ℕ) (a b : Index) : appendixCSpatialHomogeneous r (T a b) = (Aq r : D5Tensor) a b :=
    hom_of_finiteTaylor (symTF_entry_hom (Aq r).2 a b) (taylorA r a b)
  have anaE : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, AnalyticAt ℂ (fun y => A y a b) x := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    exact (hA a b).eventually_analyticAt
  have symE : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, A x a b = A x b a := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    have hz (n : ℕ) : appendixCSpatialHomogeneous n (T a b - T b a) = 0 := by
      rw [map_sub, homT, homT, symTF_symm (Aq n).2 a b, sub_self]
    filter_upwards [((base a b).sub (base b a)).eventually_zero hz] with x hx
    exact sub_eq_zero.mp hx
  have trE : ∀ᶠ x in 𝓝 (0 : Point), ∑ a, ∑ b, metricInverse a b * A x a b = 0 := by
    have rep : TaylorRep (fun x => ∑ a, ∑ b, metricInverse a b * A x a b)
        (∑ a, ∑ b, metricInverse a b • T a b) :=
      TaylorRep.sum _ (fun a => TaylorRep.sum _ (fun b => (base a b).smul _))
    refine rep.eventually_zero (fun n => ?_)
    simp only [map_sum, map_smul, homT]
    have t := symTF_trace (Aq n).2
    rw [d5Trace_apply] at t
    exact t
  let W : Index → MvPowerSeries Index ℂ :=
    fun b => ∑ a, ∑ c, metricInverse a c • MvPowerSeries.pderiv c (T a b)
  have repω (b : Index) : TaylorRep (fun x => markedDiv A x b) (W b) := by
    have h : TaylorRep (fun x => ∑ a, ∑ c, metricInverse a c * markedD c (fun y => A y a b) x)
        (W b) :=
      TaylorRep.sum _ (fun a => TaylorRep.sum _ (fun c => ((base a b).deriv c).smul _))
    exact h
  have hz (a b : Index) (n : ℕ) : appendixCSpatialHomogeneous n
      (MvPowerSeries.pderiv a (W b) - MvPowerSeries.pderiv b (W a)) = 0 := by
    have h := congrFun (congrFun (closed (n + 2)) a) b
    simp only [d5Ext_apply, d5Div_apply, map_sum, map_smul, Pi.zero_apply] at h
    simp only [W, map_sub, map_sum, map_smul, hom_pderiv, homT]
    exact h
  have closedE : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b,
      markedD a (fun y => markedDiv A y b) x = markedD b (fun y => markedDiv A y a) x := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    filter_upwards [(((repω b).deriv a).sub ((repω a).deriv b)).eventually_zero (hz a b)] with x hx
    exact sub_eq_zero.mp hx
  exact (anaE.and symE).and (trE.and closedE)

private theorem potential_source_conserved (A : Point → Index → Index → ℂ) (p : Point → ℂ) (R : ℝ)
    (pt : ∀ x ∈ ball (0 : Point) R,
      ((∀ a b, AnalyticAt ℂ (fun y => A y a b) x) ∧ (∀ a b, A x a b = A x b a)) ∧
      (∑ a, ∑ b, metricInverse a b * A x a b = 0))
    (anaP : ∀ x ∈ ball (0 : Point) R, AnalyticAt ℂ p x)
    (dP : ∀ x ∈ ball (0 : Point) R, ∀ b, markedD b p x = markedDiv A x b) :
    (∀ x ∈ ball (0 : Point) R, ∀ a b, AnalyticAt ℂ (fun z => potentialSource A p z a b) x) ∧
    (∀ x ∈ ball (0 : Point) R, ∀ a b, potentialSource A p x a b = potentialSource A p x b a) ∧
    ∀ x ∈ ball (0 : Point) R, ∀ b, markedDiv (potentialSource A p) x b =
      (1 / 2 : ℂ) * markedD b (markedTrace (potentialSource A p)) x := by
  have dp (x : Point) (hx : x ∈ ball (0 : Point) R) : DifferentiableAt ℂ p x :=
    (anaP x hx).differentiableAt
  refine ⟨fun x hx a b => ?_, fun x hx a b => ?_, fun x hx b => ?_⟩
  · show AnalyticAt ℂ (fun z => 4 * A z a b + 4 * (p z * metric a b)) x
    exact (analyticAt_const.fun_mul ((pt x hx).1.1 a b)).fun_add
      (analyticAt_const.fun_mul ((anaP x hx).fun_mul analyticAt_const))
  · show 4 * A x a b + 4 * (p x * metric a b) = 4 * A x b a + 4 * (p x * metric b a)
    rw [(pt x hx).1.2 a b, metric_symmetric a b]
  · have e (a c : Index) : metricInverse a c *
        markedD c (fun z => 4 * A z a b + 4 * (p z * metric a b)) x =
        4 * (metricInverse a c * markedD c (fun y => A y a b) x) +
          4 * (markedD c p x * (metricInverse a c * metric a b)) := by
      rw [markedD_source c ((pt x hx).1.1 a b).differentiableAt (dp x hx) 4 4 (metric a b)]
      ring
    have divS : markedDiv (potentialSource A p) x b = 8 * markedD b p x := by
      calc markedDiv (potentialSource A p) x b
          = ∑ a, ∑ c, (4 * (metricInverse a c * markedD c (fun y => A y a b) x) +
              4 * (markedD c p x * (metricInverse a c * metric a b))) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => e a c
        _ = 4 * markedDiv A x b +
              4 * ∑ a, ∑ c, markedD c p x * (metricInverse a c * metric a b) := by
            simp only [markedDiv, Finset.sum_add_distrib, Finset.mul_sum]
        _ = 8 * markedD b p x := by
            simp only [source_contract]
            rw [dP x hx b]
            ring
    have trS (z : Point) (hz : z ∈ ball (0 : Point) R) :
        markedTrace (potentialSource A p) z = 16 * p z := by
      show ∑ a, ∑ b, metricInverse a b * (4 * A z a b + 4 * (p z * metric a b)) = 16 * p z
      have e2 (a b : Index) : metricInverse a b * (4 * A z a b + 4 * (p z * metric a b)) =
          4 * (metricInverse a b * A z a b) + (4 * p z) * (metricInverse a b * metric a b) := by
        ring
      simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum, (pt z hz).2, eta_trace_sum]
      ring
    have dtr : markedD b (markedTrace (potentialSource A p)) x = 16 * markedD b p x := by
      have ev : markedTrace (potentialSource A p) =ᶠ[𝓝 x] fun z => 16 * p z :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) (fun z hz => trS z hz)
      show fderiv ℂ (markedTrace (potentialSource A p)) x (Pi.single b 1) =
        16 * fderiv ℂ p x (Pi.single b 1)
      rw [ev.fderiv_eq, ((dp x hx).hasFDerivAt.const_mul 16).fderiv]
      simp only [_root_.smul_apply, smul_eq_mul]
    rw [divS, dtr]
    ring

private theorem conserved_source_of_closed [FT13TrialPotHyp T_holo_interval_integral_fderiv] [FT13TrialPotHyp T_holo_osgood] [FT13TrialPotHyp T_c_1_spatial_radial_eval] (A : Point → Index → Index → ℂ)
    (hA : ∀ a b, AnalyticAt ℂ (fun x => A x a b) 0)
    (Aq : ∀ r, d5SymTF (r + 2 - 2))
    (taylorA : ∀ r a b, FiniteSpatialTaylor r (hA a b) ((Aq r : D5Tensor) a b))
    (closed : ∀ r, d5Ext (d5Div (Aq r : D5Tensor)) = 0) :
    ∃ p : Point → ℂ, AnalyticAt ℂ p 0 ∧ ∃ U ∈ 𝓝 (0 : Point),
      (∀ x ∈ U, ∀ b, markedDiv A x b = markedD b p x) ∧
      (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun z => potentialSource A p z a b) x) ∧
      (∀ x ∈ U, ∀ a b, potentialSource A p x a b = potentialSource A p x b a) ∧
      ∀ x ∈ U, ∀ b, markedDiv (potentialSource A p) x b =
        (1 / 2 : ℂ) * markedD b (markedTrace (potentialSource A p)) x := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (closed_germ_facts A hA Aq taylorA closed)
  have anaω : ∀ x ∈ ball (0 : Point) R, ∀ b, AnalyticAt ℂ (fun y => markedDiv A y b) x := by
    intro x hx b
    have h : AnalyticAt ℂ
        (fun y => ∑ a, ∑ c, metricInverse a c * markedD c (fun z => A z a b) y) x :=
      Finset.univ.analyticAt_fun_sum (fun a _ => Finset.univ.analyticAt_fun_sum
        (fun c _ => analyticAt_const.fun_mul (analytic_markedD ((hball hx).1.1 a b) c)))
    exact h
  obtain ⟨anaP, dP⟩ := radial_primitive (fun b y => markedDiv A y b) R anaω
    (fun x hx => (hball hx).2.2)
  obtain ⟨p, anaP', dP'⟩ : ∃ p : Point → ℂ, (∀ x ∈ ball (0 : Point) R, AnalyticAt ℂ p x) ∧
      ∀ x ∈ ball (0 : Point) R, ∀ b, markedD b p x = markedDiv A x b := ⟨_, anaP, dP⟩
  obtain ⟨anaS, symS, consS⟩ := potential_source_conserved A p R
    (fun x hx => ⟨(hball hx).1, (hball hx).2.1⟩) anaP' dP'
  exact ⟨p, anaP' 0 (mem_ball_self hR), ball (0 : Point) R, ball_mem_nhds 0 hR,
    fun x hx b => (dP' x hx b).symm, anaS, symS, consS⟩

private theorem trial_raised_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ (fun y : P × Point => raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem trial_joint_riemann {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y : P × Point => riemannJet (g y.1) r y.2 v) u := by
  induction r with
  | zero => exact Finset.analyticAt_fun_sum Finset.univ (fun m _ => (reg _ m).fun_mul (trial_raised_joint g u reg det _ _ _ m))
  | succ r ih =>
    exact MultiParameterNativeJets.analyticAt_step g (fun e => ordinaryMetricInverse (g e))
      (fun e => riemannJet (g e) r) ih (GenericAnalyticGeodesic.analyticAt_connection_joint g reg det) v

private theorem trial_joint_trace {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0) :
    AnalyticAt ℂ (fun y : P × Point => generationEinsteinTrace (g y.1) y.2) u := by
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a b).fun_mul
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
  exact trial_joint_riemann g u reg det 0 (Sum.elim Fin.elim0 ![i, a, b, j])

private theorem trial_joint_ricci {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => generationRicci (g y.1) y.2 a b) u := by
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
  exact trial_joint_riemann g u reg det 0 (Sum.elim Fin.elim0 ![i, a, b, j])

private theorem trial_joint_schouten (g : ℂ → MetricField)
    (reg : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) (det : (g 0 0).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun z : ℂ × Point => generationTraceFreeSchouten (g z.1) z.2 a b) (0, 0) := by
  unfold generationTraceFreeSchouten
  exact ((trial_joint_ricci g (0, 0) reg det a b).fun_sub
    ((trial_joint_trace g (0, 0) reg det).fun_mul (reg a b))).div_const

private theorem amp_const_mul (c : ℂ) (h : ℂ → ℂ) (n : ℕ) :
    ampTaylorCoeff (fun ε => c * h ε) n = c * ampTaylorCoeff h n := by
  unfold ampTaylorCoeff
  rw [iteratedDeriv_const_mul_field]
  simp only [smul_eq_mul]
  ring

private theorem amp_swap [FT13TrialPotHyp T_6_amp_coeff_spatial_deriv] (G : ℂ × ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (U : Set ℂ) (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (hG : AnalyticOnNhd ℂ G (ball (0 : ℂ) ρ ×ˢ U)) (n d : ℕ) :
    ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => G (ε, t)) n) d =
      ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t => G (ε, t)) d) n := by
  have key := (C_6_amp_coeff_spatial_deriv ℂ U ρ G hU hρ hG).2 n d 0 h0 (fun _ => 1)
  have e1 : ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => G (ε, t)) n) d =
      ((d.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ d (fun y => ampTaylorCoeff (fun ε => G (ε, y)) n) 0 (fun _ => 1) := rfl
  have e2 : (fun ε => ampTaylorCoeff (fun t => G (ε, t)) d) =
      fun ε => ((d.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ d (fun y => G (ε, y)) 0 (fun _ => 1) := rfl
  rw [e1, key, e2, amp_const_mul]

private theorem trial_schouten_field [FT13TrialPotHyp T_6_amp_coeff_spatial_deriv] [FT13TrialPotHyp T_c_1_spatial_radial_eval] (g : ℂ → MetricField) (N : ℕ)
    (reg : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) (det : (g 0 0).det ≠ 0) :
    ∃ hA : ∀ a b, AnalyticAt ℂ (fun x => trialSchoutenField g N x a b) 0,
      ∀ d a b (v : Point), MvPolynomial.eval v (appendixCSpatialHomogeneous d (taylor _ (hA a b))) =
        ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t : ℂ =>
          generationTraceFreeSchouten (g ε) (t • v) a b) d) (N + 1) := by
  have near (a b : Index) : ∃ ρ > 0, AnalyticOnNhd ℂ
      (fun z : ℂ × Point => generationTraceFreeSchouten (g z.1) z.2 a b)
      (ball (0 : ℂ) ρ ×ˢ ball (0 : Point) ρ) := by
    obtain ⟨ρ, hρ, hb⟩ :=
      Metric.mem_nhds_iff.mp (trial_joint_schouten g reg det a b).eventually_analyticAt
    refine ⟨ρ, hρ, fun z hz => hb ?_⟩
    rw [ball_prod_same] at hz
    exact hz
  choose ρ hρ hon using near
  have hA (a b : Index) : AnalyticAt ℂ (fun x => trialSchoutenField g N x a b) 0 :=
    (C_6_amp_coeff_spatial_deriv Point (ball (0 : Point) (ρ a b)) (ρ a b) _ isOpen_ball (hρ a b)
      (hon a b)).1 (N + 1) 0 (mem_ball_self (hρ a b))
  refine ⟨hA, fun d a b v => ?_⟩
  let F : ℂ × Point → ℂ := fun z => generationTraceFreeSchouten (g z.1) z.2 a b
  let L : ℂ × ℂ → ℂ × Point := fun w => (w.1, w.2 • v)
  let G : ℂ × ℂ → ℂ := F ∘ L
  have hL (w : ℂ × ℂ) : AnalyticAt ℂ L w :=
    analyticAt_fst.prod (analyticAt_snd.fun_smul analyticAt_const)
  let U : Set ℂ := (fun t : ℂ => t • v) ⁻¹' ball (0 : Point) (ρ a b)
  have hU : IsOpen U := isOpen_ball.preimage (continuous_id.smul continuous_const)
  have h0 : (0 : ℂ) ∈ U := by
    show (0 : ℂ) • v ∈ ball (0 : Point) (ρ a b)
    rw [zero_smul]
    exact mem_ball_self (hρ a b)
  have hG : AnalyticOnNhd ℂ G (ball (0 : ℂ) (ρ a b) ×ˢ U) := fun z hz =>
    (hon a b (L z) ⟨hz.1, hz.2⟩).comp (hL z)
  rw [appendixCSpatialRadialEval _ (hA a b) d v]
  exact amp_swap G (ρ a b) (hρ a b) U hU h0 hG (N + 1) d

private theorem ft13_trial_optical_potential_of_metric [FT13TrialPotHyp T_5_poly_schouten_eta] [FT13TrialPotHyp T_5_symbol_exact_sequence] [FT13TrialPotHyp T_6_amp_coeff_spatial_deriv] [FT13TrialPotHyp T_c_1_potential_explicit] [FT13TrialPotHyp T_holo_interval_integral_fderiv] [FT13TrialPotHyp T_holo_osgood] [FT13TrialPotHyp T_c_1_spatial_radial_eval] (N : ℕ) (g : ℂ → MetricField)
    (reg : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (det : (g 0 0).det ≠ 0)
    (schouten : (m : ℕ) → d5SymTF (m - 2))
    (hSchouten : ∀ r a₁ b₁ v,
      MvPolynomial.eval v ((schouten (r + 2)).1 a₁ b₁) =
        ampTaylorCoeff (fun ε =>
          ampTaylorCoeff (fun t : ℂ =>
            generationTraceFreeSchouten (g ε) (t • v) a₁ b₁) r) (N + 1))
    (hClosed : ∀ m, 2 ≤ m → d5SymbolD m (Submodule.Quotient.mk (schouten m) : D5Q m) = 0) :
    ∃ f : (Index → ℂ) → Index → Index → ℂ, AnalyticAt ℂ f 0 ∧
      ∀ r, ∃ h : d5SymTF (r + 2),
        d5Obstruction (r + 2) (Submodule.Quotient.mk h) =
          (Submodule.Quotient.mk (schouten (r + 2)) : D5Q (r + 2)) ∧
        ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
          MvPolynomial.eval x (h.1 i j) =
            ampTaylorCoeff (fun t : ℂ => f (t • x) i j) (r + 2) := by
  obtain ⟨hA, radial⟩ := trial_schouten_field g N reg det
  have taylorA : ∀ r i j, FiniteSpatialTaylor r (hA i j) ((schouten (r + 2) : D5Tensor) i j) := by
    intro r i j
    have hom : appendixCSpatialHomogeneous r (taylor _ (hA i j)) =
        ((schouten (r + 2) : D5Tensor) i j) := by
      apply MvPolynomial.funext
      intro v
      rw [radial r i j v]
      exact (hSchouten r i j v).symm
    rw [← hom]
    exact appendixCSpatialHomogeneousTaylor r (hA i j)
  have closed : ∀ r, d5Ext (d5Div (schouten (r + 2)).1) = 0 := by
    intro r
    have key := (C_5_symbol_exact_sequence (r + 2) (by omega)).2.1 (schouten (r + 2))
    rw [hClosed (r + 2) (by omega)] at key
    rw [← key]
    rfl
  obtain ⟨q, hq, U, hU, -, anaS, symS, consS⟩ :=
    conserved_source_of_closed (trialSchoutenField g N) hA
      (fun r => schouten (r + 2)) taylorA closed
  obtain ⟨F, hF, symF, ricF⟩ := marked_ricci_potential
    (potentialSource (trialSchoutenField g N) q) U hU anaS symS consS
  have ric : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c, markedLinRicci F x b c =
      2 * trialSchoutenField g N x b c + metric b c * (2 * q x) := by
    filter_upwards [ricF] with x hx b c
    rw [hx b c]
    show (1 / 2 : ℂ) * (4 * trialSchoutenField g N x b c + 4 * (q x * metric b c)) = _
    ring
  obtain ⟨anaF, cl⟩ := optical_potential_of_ricci_field F hF symF
    (trialSchoutenField g N) hA (fun x => 2 * q x) (analyticAt_const.fun_mul hq) ric
    (fun r => schouten (r + 2)) taylorA
  refine ⟨markedTraceFree F, anaF, fun r => ?_⟩
  obtain ⟨h, hob, hev⟩ := cl r
  exact ⟨h, hob, fun x _ i j => hev x i j⟩

@[expose] public section

theorem S_5_ft13_trial_potential_v1_v1
    (h_1 : T_5_poly_schouten_eta)
    (h_2 : T_5_symbol_exact_sequence)
    (h_3 : T_6_amp_coeff_spatial_deriv)
    (h_4 : T_c_1_potential_explicit)
    (h_5 : T_holo_interval_integral_fderiv)
    (h_6 : T_holo_osgood)
    (h_7 : T_c_1_spatial_radial_eval) :
    T_5_ft13_trial_potential_v1 := by
  have : FT13TrialPotHyp T_5_poly_schouten_eta := ⟨h_1⟩
  have : FT13TrialPotHyp T_5_symbol_exact_sequence := ⟨h_2⟩
  have : FT13TrialPotHyp T_6_amp_coeff_spatial_deriv := ⟨h_3⟩
  have : FT13TrialPotHyp T_c_1_potential_explicit := ⟨h_4⟩
  have : FT13TrialPotHyp T_holo_interval_integral_fderiv := ⟨h_5⟩
  have : FT13TrialPotHyp T_holo_osgood := ⟨h_6⟩
  have : FT13TrialPotHyp T_c_1_spatial_radial_eval := ⟨h_7⟩
  exact ft13_trial_optical_potential_of_metric

end

end ProjectiveTwistorEinsteinGerms.Cards

end
