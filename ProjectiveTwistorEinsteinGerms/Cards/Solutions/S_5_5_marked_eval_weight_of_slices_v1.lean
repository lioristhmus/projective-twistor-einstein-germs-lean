module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_eval_weight_of_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_radial_eval
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_trunc_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent PlaneWaves ActualSpinTaylor Filter

theorem S_5_5_marked_eval_weight_of_slices_v1.appendixCSpatialHomogeneousCoeff (m : ℕ)
    (F : MvPowerSeries Index ℂ) (d : Index →₀ ℕ) :
    (appendixCSpatialHomogeneous m F).coeff d = if d.degree = m then MvPowerSeries.coeff d F else 0 := by
  rw [appendixCSpatialHomogeneous, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  rcases lt_trichotomy d.degree m with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self _), ne_of_lt h]
  · simp [h]
  · simp [not_lt.mpr (Nat.succ_le_of_lt h), not_lt.mpr h.le, ne_of_gt h]

end

section
open FixedTangent Amplitude MvPowerSeries MarkedTrial
open scoped BigOperators

theorem S_5_5_marked_eval_weight_of_slices_v1.highest_eq_jetCoeff (N : ℕ) (a : JetAlgebra (N+1)) :
    highest N a = jetCoeff (N+1) a (N+1) := rfl

theorem S_5_5_marked_eval_weight_of_slices_v1.coeff_weight {N : ℕ} (d : ℕ) (F : MarkedTrial.Field N)
    (α : Index →₀ ℕ) :
    (weight d F).coeff α = if α.degree = d then highest N (coeff α F) else 0 := by
  rw [weight, coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
  by_cases h : α.degree = d
  · simp [h, coeff_apply, spatialTop]
  · simp [h]

end

section
open FixedTangent PlaneWaves ActualSpinTaylor Amplitude MvPowerSeries Filter Set MarkedTrial
open scoped Topology BigOperators

theorem S_5_5_marked_eval_weight_of_slices_v1.spaceSeries_eq (F : Family) (e : ℂ)
    (h : AnalyticAt ℂ (fun x : Point => F (e,x)) 0) :
    spaceSeries F e = taylor (fun x : Point => F (e,x)) h := by simp [spaceSeries,h]

theorem S_5_5_marked_eval_weight_of_slices_v1.coeff_finiteTaylor (N : ℕ) (F : Family) (α : Index →₀ ℕ) :
    coeff α (finiteTaylor N F) = jetTrunc (N+1) (fun e => coeff α (spaceSeries F e)) := rfl

end

section
open FixedTangent PlaneWaves Amplitude MvPowerSeries Set Filter MarkedTrial
open scoped BigOperators Topology

theorem S_5_5_marked_eval_weight_of_slices_v1.trunc_sum
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (N : ℕ) :
    jetTrunc N (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, jetTrunc N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (C_6_jet_trunc_ring_hom N _ _ (analyticAt_const (v := (0:ℂ)))
      (analyticAt_const (v := (0:ℂ)))).2.2 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [(C_6_jet_trunc_ring_hom N _ _ (h i (Finset.mem_insert_self _ _))
      (Finset.analyticAt_fun_sum _ fun j hj => h j (Finset.mem_insert_of_mem hj))).1,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

end

section
open FixedTangent PlaneWaves ActualSpinTaylor Amplitude MvPowerSeries Filter MarkedTrial
open scoped Topology BigOperators

theorem S_5_5_marked_eval_weight_of_slices_v1.mem_exponents {d : ℕ} {α : Index →₀ ℕ} :
    α ∈ exponents d ↔ α.degree = d := by
  simp [exponents]; omega

theorem S_5_5_marked_eval_weight_of_slices_v1.eval_homogeneous_sum (d : ℕ) (p : D5Poly) (v : Point)
    (hd : ∀ α, α.degree ≠ d → p.coeff α = 0) :
    MvPolynomial.eval v p = ∑ α ∈ exponents d, p.coeff α * monomialAt v α := by
  classical
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_subset_zero_on_sdiff
  · intro α hα
    apply mem_exponents.mpr
    by_contra ne
    exact (MvPolynomial.mem_support_iff.mp hα) (hd _ ne)
  · intro α hα
    have h := (Finset.mem_sdiff.mp hα).2
    rw [MvPolynomial.notMem_support_iff.mp h, zero_mul]
  · intros; rfl

/-- The order of extraction is the one used by the stored trial row:
first differentiate the physical direction t at fixed amplitude, then
take the highest amplitude coefficient. -/
theorem S_5_5_marked_eval_weight_of_slices_v1.eval_weight_of_slices
    (appendixCSpatialRadialEval : T_c_1_spatial_radial_eval)
    (trunc_germ : T_5_5_marked_trunc_germ)
    (C_6_jet_coeff_trunc_formula : T_6_jet_coeff_trunc_formula)
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom)
    (N d : ℕ) (F : Family)
    (hs : ∀ᶠ e : ℂ in 𝓝 0, AnalyticAt ℂ (fun x : Point => F (e,x)) 0)
    (ac : ∀ α, AnalyticAt ℂ (fun e => coeff α (spaceSeries F e)) 0) (v : Point) :
    MvPolynomial.eval v (weight d (finiteTaylor N F)) =
      ampTaylorCoeff (fun e => ampTaylorCoeff (fun t : ℂ => F (e,t • v)) d) (N+1) := by
  classical
  let f := fun α e => coeff α (spaceSeries F e) * monomialAt v α
  have ray : (fun e => ampTaylorCoeff (fun t : ℂ => F (e,t • v)) d) =ᶠ[𝓝 0]
      fun e => ∑ α ∈ exponents d, f α e := by
    filter_upwards [hs] with e he
    rw [← appendixCSpatialRadialEval _ he, ← spaceSeries_eq F e he]
    rw [eval_homogeneous_sum d _ v (fun α ne => by simp [appendixCSpatialHomogeneousCoeff, ne])]
    apply Finset.sum_congr rfl
    intro α hα
    simp [appendixCSpatialHomogeneousCoeff, mem_exponents.mp hα, f]
  have s := trunc_sum C_6_jet_trunc_ring_hom (exponents d) f
    (fun α _ => (ac α).fun_mul analyticAt_const) (N+1)
  have q := congrArg (highest N) ((trunc_germ (n := N+1) ray).trans s)
  have read (h : ℂ → ℂ) : highest N (jetTrunc (N+1) h) = ampTaylorCoeff h (N+1) := by
    rw [highest_eq_jetCoeff, C_6_jet_coeff_trunc_formula]; simp
  rw [read, map_sum] at q
  rw [q, eval_homogeneous_sum d _ v (fun α ne => by simp [coeff_weight, ne])]
  apply Finset.sum_congr rfl
  intro α hα
  rw [coeff_weight, ite_eq_left (mem_exponents.mp hα), coeff_finiteTaylor]
  have scale := (C_6_jet_trunc_ring_hom (N+1) _ _ (ac α)
    (analyticAt_const (v := monomialAt v α))).2
  rw [show jetTrunc (N+1) (f α) = _ from scale.1, scale.2]
  rw [mul_comm (jetTrunc _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end

/-- Proof: on the analytic slices, the radial Taylor coefficient is the evaluation of the
homogeneous spatial polynomial (C.1); truncation in amplitude is a ring homomorphism that
only sees the germ, and the highest coefficient reads `[e^{N+1}]`. -/
theorem S_5_5_marked_eval_weight_of_slices_v1 (h₁ : T_c_1_spatial_radial_eval)
    (h₂ : T_5_5_marked_trunc_germ) (h₃ : T_6_jet_coeff_trunc_formula)
    (h₄ : T_6_jet_trunc_ring_hom) : T_5_5_marked_eval_weight_of_slices := by
  unfold T_5_5_marked_eval_weight_of_slices
  exact S_5_5_marked_eval_weight_of_slices_v1.eval_weight_of_slices h₁ h₂ h₃ h₄

end ProjectiveTwistorEinsteinGerms.Cards
