module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_weight_closed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_lower_trial_schouten
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_weight_partial

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent Amplitude MvPowerSeries MarkedTrial
open scoped BigOperators

theorem S_5_5_marked_weight_closed_v1.coeff_weight {N : ℕ} (d : ℕ) (F : MarkedTrial.Field N)
    (α : Index →₀ ℕ) :
    (weight d F).coeff α = if α.degree = d then highest N (coeff α F) else 0 := by
  rw [weight, coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
  by_cases h : α.degree = d
  · simp [h, coeff_apply, spatialTop]
  · simp [h]

theorem S_5_5_marked_weight_closed_v1.weight_sum {N : ℕ} {ι : Type*} (d : ℕ) (s : Finset ι)
    (f : ι → MarkedTrial.Field N) :
    weight d (∑ a ∈ s, f a) = ∑ a ∈ s, weight d (f a) := by
  classical
  ext α
  by_cases e : α.degree = d <;> simp [coeff_weight, e]

theorem S_5_5_marked_weight_closed_v1.weight_scale {N : ℕ} (d : ℕ) (c : ℂ) (f : MarkedTrial.Field N) :
    weight d (sc N c * f) = c • weight d f := by
  ext α
  rw [coeff_weight, MvPolynomial.coeff_smul, coeff_weight]
  by_cases e : α.degree = d
  · simp only [e, ↓reduceIte, sc, coeff_C_mul]
    rw [← Algebra.smul_def, map_smul]
  · simp [e]

theorem S_5_5_marked_weight_closed_v1.map_partial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : MvPowerSeries Index R) (i : Index) :
    MvPowerSeries.map f (pderiv i p) = pderiv i (MvPowerSeries.map f p) := by
  apply MvPowerSeries.ext
  intro α
  simp [coeff_map, coeff_pderiv]

theorem S_5_5_marked_weight_closed_v1.res_scalar (N : ℕ) (c : ℂ) : res N (sc N c) = C c := by
  rw [res, sc, MvPowerSeries.map_C]
  exact congrArg C ((residue (N+1)).commutes c)

theorem S_5_5_marked_weight_closed_v1.reduce_product {N : ℕ} {v w : MarkedTrial.Field N} {c : ℂ}
    (hv : res N v = C c) (hw : red N w = 0) : v*w = sc N c * w := by
  apply sub_eq_zero.mp
  rw [← sub_mul]
  have hr : res N (v-sc N c) = 0 := by rw [map_sub, hv, res_scalar, sub_self]
  apply MvPowerSeries.ext
  intro α
  rw [coeff_mul, map_zero]
  apply Finset.sum_eq_zero
  intro ij _
  have h₁ := congrArg (coeff ij.1) hr
  have h₂ := congrArg (coeff ij.2) hw
  simp only [res, red, coeff_map, map_zero] at h₁ h₂
  have hm : coeff ij.2 w ∈ highestIdeal N := by
    rw [← restriction_kernel, RingHom.mem_ker]
    exact h₂
  obtain ⟨a, ha⟩ := (mem_highestIdeal_iff N _).mp hm
  change residue (N+1) (coeff ij.1 (v-sc N c)) = 0 at h₁
  rw [ha, mul_smul_comm, mul_highestGenerator, h₁, zero_smul, smul_zero]

theorem S_5_5_marked_weight_closed_v1.inverse_residue {N : ℕ} (g : MarkedTrial.Metric N)
    (hd : IsUnit g.det) (hg : HasFlatResidue g)
    (a b : Index) : res N (g⁻¹ a b) = C (metricInverse a b) := by
  let f : Matrix Index Index ℂ →+* Matrix Index Index (MvPowerSeries Index ℂ) :=
    (C : ℂ →+* MvPowerSeries Index ℂ).mapMatrix
  have h₁ := congrArg (res N).mapMatrix (Matrix.nonsing_inv_mul g hd)
  rw [map_mul, map_one, hg] at h₁
  have h₂ : f metric * f metricInverse = 1 := by
    rw [← map_mul, metricInverse_eq_metric, metric_mul_self, map_one]
  have h := left_inv_eq_right_inv h₁ h₂
  exact congrArg (fun M : Matrix Index Index (MvPowerSeries Index ℂ) => M a b) h

theorem S_5_5_marked_weight_closed_v1.connection_residue {N : ℕ} (g : MarkedTrial.Metric N)
    (h : HasFlatResidue g)
    (i j k : Index) : res N (FormalNormalMetric.christoffel g i j k) = 0 := by
  have hg a b : res N (g a b) = C (metric a b) :=
    congrArg (fun M : Matrix Index Index (MvPowerSeries Index ℂ) => M a b) h
  have dp a b l : res N (pderiv l (g a b)) = 0 := by
    change MvPowerSeries.map _ _ = _
    rw [map_partial, show MvPowerSeries.map (residue (N+1)).toRingHom (g a b) = _ from hg a b,
      pderiv_C]
  simp [FormalNormalMetric.christoffel, FormalNormalMetric.christoffelLower, dp]

theorem S_5_5_marked_weight_closed_v1.flat_divergence
    (lower_trialP : T_5_5_marked_lower_trial_schouten)
    {N : ℕ} (g : MarkedTrial.Metric N) (hd : IsUnit g.det) (hg : HasFlatResidue g)
    (L : MvPowerSeries Index (JetAlgebra N))
    (hE : ∀ a b, red N (trialRicci g a b) = L * red N (g a b))
    (hB : SchoutenBianchi g) (b : Index) :
    (∑ j, ∑ i, sc N (metricInverse j i) * pderiv i (trialP g j b)) =
      sc N (3/4) * pderiv b (trialJ g) := by
  have hp := lower_trialP g hd L hE
  have hz i j k a c : FormalNormalMetric.christoffel g i j k * trialP g a c = 0 := by
    have hr : res N (FormalNormalMetric.christoffel g i j k) = C 0 := by
      rw [connection_residue g hg, map_zero]
    rw [reduce_product hr (hp a c)]
    simp [sc]
  have hi i j : g⁻¹ i j * pderiv i (trialP g j b) =
      sc N (metricInverse i j) * pderiv i (trialP g j b) := by
    apply reduce_product (inverse_residue g hd hg i j)
    change MvPowerSeries.map _ _ = 0
    rw [map_partial, show MvPowerSeries.map (restriction N).toRingHom (trialP g j b) = 0 from hp j b,
      map_zero]
  have eq := hB b
  simp only [covDiv, hz, add_zero, Finset.sum_const_zero, sub_zero, hi] at eq
  rw [Finset.sum_comm]
  have sym i j : metricInverse j i = metricInverse i j := by
    rw [metricInverse_eq_metric]; exact metric_symmetric _ _
  simpa only [sym] using eq

theorem S_5_5_marked_weight_closed_v1.weight_divergence
    (lower_trialP : T_5_5_marked_lower_trial_schouten)
    (weight_partial : T_5_5_marked_weight_partial)
    {N : ℕ} (g : MarkedTrial.Metric N) (hd : IsUnit g.det) (hg : HasFlatResidue g)
    (L : MvPowerSeries Index (JetAlgebra N))
    (hE : ∀ a b, red N (trialRicci g a b) = L * red N (g a b))
    (hB : SchoutenBianchi g) (d : ℕ) (b : Index) :
    d5Div (trialWeight (d+1) g) b = (3/4 : ℂ) • d5PD b (weight (d+1) (trialJ g)) := by
  unfold T_5_5_marked_weight_partial at weight_partial
  have h := congrArg (weight d) (flat_divergence lower_trialP g hd hg L hE hB b)
  simpa only [weight_sum, weight_scale, weight_partial, d5Div, d5Ev2, d5Ev1, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply] using h

theorem S_5_5_marked_weight_closed_v1.weight_closed
    (lower_trialP : T_5_5_marked_lower_trial_schouten)
    (weight_partial : T_5_5_marked_weight_partial)
    {N : ℕ} (g : MarkedTrial.Metric N) (hd : IsUnit g.det) (hg : HasFlatResidue g)
    (L : MvPowerSeries Index (JetAlgebra N))
    (hE : ∀ a b, red N (trialRicci g a b) = L * red N (g a b))
    (hB : SchoutenBianchi g) (d : ℕ) :
    d5Ext (d5Div (trialWeight (d+1) g)) = 0 := by
  funext a b
  change d5PD a (d5Div _ b) - d5PD b (d5Div _ a) = 0
  rw [weight_divergence lower_trialP weight_partial g hd hg L hE hB,
    weight_divergence lower_trialP weight_partial g hd hg L hE hB, map_smul, map_smul]
  have comm (f : D5Poly) : d5PD a (d5PD b f) = d5PD b (d5PD a f) :=
    MvPolynomial.pderiv_comm _ _ _
  rw [comm, sub_self]

end

/-- Proof: at the highest amplitude coefficient all connection terms meet lower Schouten terms
and vanish, and the inverse metric becomes the flat one; the contracted Bianchi identity makes
each weight's flat divergence a gradient, whose exterior derivative is zero. -/
theorem S_5_5_marked_weight_closed_v1 (h₁ : T_5_5_marked_lower_trial_schouten)
    (h₂ : T_5_5_marked_weight_partial) : T_5_5_marked_weight_closed := by
  unfold T_5_5_marked_weight_closed
  exact S_5_5_marked_weight_closed_v1.weight_closed h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
