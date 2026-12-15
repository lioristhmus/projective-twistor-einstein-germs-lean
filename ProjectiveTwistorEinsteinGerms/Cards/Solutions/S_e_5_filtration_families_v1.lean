module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_flat
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_param_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Proof of Theorem E.1 (Stage 4c): §E.5 Filtration Preservation, Holomorphic Parameter Families
# (Including Uniform Left-Inverse Bounds), Finite-Jet Compatibility, and Flat Minkowski Non-Vacuity

Assembles `T_e_5_filtration_families` from:
- `T_e_5_filtration_flat` (Stage 4a: Clause 1 filtration preservation, Clause 4 flat Minkowski
  non-vacuity, analytic ball identity theorem, Cauchy `fderiv` bound on `Point`);
- `T_e_5_param_core` (Stage 4b: Clauses 2a/2b/2c core, generalized uniform §E.4 coboundary core,
  and Clause 3 `JetCongruent N` Taylor reduction compatibility);
- Self-contained shrinking lemma (`e5_path_stays_in_ball`, `e5_shrink_shortLeafData`), uniform
  compact bounds (`e5_param_compact_bound`, `e5_param_compact_shrink_domain`,
  `e5_param_left_inverse_bounds_geom`, `e5_param_bound_tS`, `e5_param_bound_ti`), and uniform
  holomorphic-family left-inverse `K_Z[p](P_Z[p](b p)) - b p = δ_Z v_p` with both `C_d` and `C_b`
  bounds (Clause 2d).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set Metric Filter
open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix Topology

/-! ### Part 1: Basic utilities -/

private theorem e5_frameVec_apply (E : Point → Matrix Index Index ℂ) (x : Point)
    (A A' : SpinIndex) (m : Index) :
    e1FrameVec E x A A' m = E x m (A, A') := by
  unfold e1FrameVec
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (A, A')]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem e5_hasDerivAt_ofReal (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
  have h := Complex.ofRealCLM.hasDerivAt (x := s)
  have heq : (⇑Complex.ofRealCLM : ℝ → ℂ) = fun t : ℝ => (t : ℂ) := funext Complex.ofRealCLM_apply
  rw [heq] at h
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using h

private theorem e5_hasDerivAt_ofReal_one_sub (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
  have heq : (fun s : ℝ => ((1 - s : ℝ) : ℂ)) = fun s : ℝ => (1 : ℂ) - (s : ℂ) := by
    funext s; push_cast; rfl
  rw [heq]
  have h := (hasDerivAt_const t (1 : ℂ)).fun_sub (e5_hasDerivAt_ofReal t)
  rwa [zero_sub] at h

private theorem e5_norm_fin2_le (lam : Fin 2 → ℂ) (i : Fin 2) : ‖lam i‖ ≤ ‖lam‖ :=
  norm_le_pi_norm lam i

private theorem e5_alphaFree_norm_le (a : Bool) (x : Point) : ‖e1AlphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro A
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem e5_smul_mem_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {R : ℝ} (hx : x ∈ ball (0 : E) R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) • x ∈ ball (0 : E) R := by
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
  calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x)
    _ = ‖x‖ := one_mul _
    _ < R := hx'

private theorem e5_contAt_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {x : X} (hg : ContinuousAt g x)
    {f : Y → Z} (hf : ContinuousAt f (g x)) :
    ContinuousAt (fun y => f (g y)) x := by
  have h : ContinuousAt (f ∘ g) x := hf.comp hg
  exact h

private theorem e5_contWithinAt_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {s : Set X} {x : X} (hg : ContinuousWithinAt g s x)
    {f : Y → Z} (hf : ContinuousAt f (g x)) :
    ContinuousWithinAt (fun y => f (g y)) s x := by
  have h : ContinuousWithinAt (f ∘ g) s x := hf.comp_continuousWithinAt hg
  exact h

private theorem e5_continuousAt_finsetSum {X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {ι : Type*} (s : Finset ι) {f : ι → X → E} {x : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | insert a t ha ih =>
      have heq : (fun y => ∑ i ∈ insert a t, f i y) = fun y => f a y + ∑ i ∈ t, f i y :=
        funext (fun y => Finset.sum_insert ha)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem e5_diffAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {x : E} (hg : DifferentiableAt ℂ g x)
    {f : F → G} (hf : DifferentiableAt ℂ f (g x)) :
    DifferentiableAt ℂ (fun y => f (g y)) x := by
  have h : DifferentiableAt ℂ (f ∘ g) x := hf.comp x hg
  exact h

private theorem e5_analyticAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {x : E} (hg : AnalyticAt ℂ g x)
    {f : F → G} (hf : AnalyticAt ℂ f (g x)) :
    AnalyticAt ℂ (fun y => f (g y)) x := by
  have h : AnalyticAt ℂ (f ∘ g) x := hf.comp hg
  exact h

private theorem e5_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a := by
  have h1 : AnalyticAt ℂ ((ContinuousLinearMap.inl ℂ F G) ∘ f) a :=
    ((ContinuousLinearMap.inl ℂ F G).analyticAt (f a)).comp hf
  have h2 : AnalyticAt ℂ ((ContinuousLinearMap.inr ℂ F G) ∘ g) a :=
    ((ContinuousLinearMap.inr ℂ F G).analyticAt (g a)).comp hg
  have heq : (fun x => (f x, g x)) =
      ((ContinuousLinearMap.inl ℂ F G ∘ f) + (ContinuousLinearMap.inr ℂ F G ∘ g)) := by
    funext x; apply Prod.ext <;> simp
  rw [heq]
  exact h1.add h2

private theorem e5_analyticAt_right {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E₁ × E₂ → G} {x : E₁} {y : E₂}
    (hf : AnalyticAt ℂ f (x, y)) :
    AnalyticAt ℂ (fun v => f (x, v)) y := by
  have hg : AnalyticAt ℂ (fun v : E₂ => (x, v)) y :=
    e5_analyticAt_prodMk analyticAt_const (analyticAt_id (𝕜 := ℂ))
  exact e5_analyticAt_comp hg hf

private def e5_param_spinCount4 (B : Fin 4 → SpinIndex) : ℕ := ∑ i : Fin 4, (B i : ℕ)

private theorem e5_param_prod_piLow4_eq_pow (B : Fin 4 → SpinIndex) (ζ : ℂ) :
    (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) = ζ ^ e5_param_spinCount4 B := by
  have h1 : ∀ i : Fin 4, e1AlphaPiLow false ζ (B i) = ζ ^ (B i : ℕ) := by
    intro i; generalize B i = bi; fin_cases bi <;> simp [e1AlphaPiLow]
  unfold e5_param_spinCount4
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]

private def e5_K_xw (δ'' : ℝ) : Set (Point × ℂ) :=
  closedBall (0 : Point) δ'' ×ˢ (closedBall (0 : ℂ) (6 / 5 : ℝ) ∩ {w : ℂ | (5 / 6 : ℝ) ≤ ‖w‖})

/-! ### Part 2: Clause (2c) uniform coboundary wrapper -/

private theorem e5_param_coboundary_uniform
    (hParam : T_e_5_param_core)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {K_P : Set P} (hKP : IsCompact K_P) (hKPsub : K_P ⊆ W) :
    ∃ (W₀ : Set P) (δ' C_cob : ℝ),
      IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ W ∧ 0 < δ' ∧ δ' < ε ∧ 0 < C_cob ∧
      (∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U_in a) ∧
      ∀ (b : P → (Fin 3 → ℂ) → ℂ),
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in) →
        (∀ p ∈ W, ∀ x ∈ ball (0 : Point) ε, ∀ B,
          e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p) x B = 0) →
        (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
          e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) a q.2)
          (W₀ ×ˢ e1QuotientBox δ' (11 / 10 : ℝ))) ∧
        (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
          φ p false true z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
          b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
              e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) true (φ p false true z) -
            e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) false z) ∧
        (∀ M : ℝ, 0 ≤ M →
          (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ',
            ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
            ‖b p (H p false (x, ζ))‖ ≤ M) →
          ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ' (11 / 10 : ℝ),
            ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (b p) a z‖ ≤ C_cob * M) := by
  have hP := hParam.1 P W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ hFam
  obtain ⟨p₀, hp₀⟩ := hFam.2.1
  have hε_pos : 0 < ε := (hFam.2.2.2.2.2.1 p₀ hp₀).2.2.1.2.1
  obtain ⟨W₀, δ', C_cob, hW₀_open, hKP_W₀, hW₀_W, hδ'_pos, hδ'_lt, hC_pos, hbox_U, _, hCore⟩ :=
    hP.2.2.2.2.2 W O_in ε (5 / 4 : ℝ)⁻¹ (5 / 4 : ℝ)
      hFam.1 Subset.rfl hFam.2.1 hε_pos le_rfl le_rfl (by norm_num) (by norm_num) le_rfl
      (fun p hp => (hFam.2.2.2.2.2.1 p hp).2.2.2.2.2.2) K_P hKP hKPsub
  refine ⟨W₀, δ', C_cob, hW₀_open, hKP_W₀, hW₀_W, hδ'_pos, hδ'_lt, hC_pos, hbox_U,
    fun b hb hPzero => ?_⟩
  have hC := hCore b hb hPzero
  exact ⟨hC.1, hC.2.1, fun M hM hb_le p hp a z hz =>
    hC.2.2 δ' hδ'_pos le_rfl M hM p hp (fun x hx w hw1 hw2 =>
      hb_le p hp x hx w
        (lt_of_lt_of_le (by norm_num : (5 / 4 : ℝ)⁻¹ < 5 / 6) hw1)
        (lt_of_le_of_lt hw2 (by norm_num : (6 / 5 : ℝ) < 5 / 4))) a z hz⟩

/-! ### Part 3: Shrinking lemma, compact uniform bounds, and Clause (2d) uniform left-inverse -/

private theorem e5_path_stays_in_ball {γ γ' : ℝ → Point} {B : ℝ}
    (hB : 0 < B)
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hcont' : ContinuousOn γ' (Icc (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (h0 : ‖γ 0‖ < B / 2)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ B → ‖γ' t‖ < B / 2) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ < B := by
  by_contra h
  set S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | B ≤ ‖γ s‖}
  have hS_ne : S.Nonempty := by
    by_contra hne
    apply h
    intro s hs
    by_contra hlt
    exact hne ⟨s, hs, not_lt.mp hlt⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) 1 :=
      isClosed_Icc.closure_subset (closure_mono (fun _ ht => ht.1) hs)
    refine ⟨hsIcc, ?_⟩
    have hlim : Filter.Tendsto (fun t => ‖γ t‖) (𝓝[S] s) (𝓝 ‖γ s‖) :=
      (hcont.norm s hsIcc).mono_left (nhdsWithin_mono s (fun _ ht => ht.1))
    have : (𝓝[S] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs
    exact ge_of_tendsto hlim
      (Filter.Eventually.filter_mono (inf_le_right : 𝓝[S] s ≤ Filter.principal S)
        (Filter.eventually_principal.mpr (fun _ ht => ht.2)))
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ ht => ht.1)
  obtain ⟨s₀, hs₀S, hs₀_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
  have hs₀_pos : 0 < s₀ := by
    rcases eq_or_lt_of_le hs₀S.1.1 with h0eq | hlt
    · exfalso; rw [← h0eq] at hs₀S; linarith [hs₀S.2]
    · exact hlt
  have hleft : ∀ t ∈ Ioo (0 : ℝ) s₀, ‖γ t‖ ≤ B := by
    intro t ht
    by_contra hgt
    have htS : t ∈ S := ⟨⟨le_of_lt ht.1, (le_of_lt ht.2).trans hs₀S.1.2⟩, le_of_lt (not_le.mp hgt)⟩
    have hle : s₀ ≤ t := hs₀_min htS
    linarith [ht.2]
  have hs₀_le_B : ‖γ s₀‖ ≤ B := by
    have hmem_cl : s₀ ∈ closure (Ioo (0 : ℝ) s₀) := by
      rw [closure_Ioo (ne_of_lt hs₀_pos)]
      exact right_mem_Icc.mpr (le_of_lt hs₀_pos)
    have : (𝓝[Ioo (0 : ℝ) s₀] s₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    have hlim : Filter.Tendsto (fun t => ‖γ t‖) (𝓝[Ioo (0 : ℝ) s₀] s₀) (𝓝 ‖γ s₀‖) :=
      (hcont.norm s₀ hs₀S.1).mono_left
        (nhdsWithin_mono s₀ (fun t ht => ⟨le_of_lt ht.1, (le_of_lt ht.2).trans hs₀S.1.2⟩))
    exact le_of_tendsto hlim
      (Filter.Eventually.filter_mono
        (inf_le_right : 𝓝[Ioo (0 : ℝ) s₀] s₀ ≤ Filter.principal (Ioo (0 : ℝ) s₀))
        (Filter.eventually_principal.mpr hleft))
  have hle_on : ∀ t ∈ Icc (0 : ℝ) s₀, ‖γ t‖ ≤ B := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · rcases eq_or_lt_of_le ht.2 with rfl | hts
      · exact hs₀_le_B
      · exact hleft t ⟨ht0, hts⟩
  have hint_eq : ∫ t in (0 : ℝ)..s₀, γ' t = γ s₀ - γ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le (le_of_lt hs₀_pos)] at ht
      exact hderiv t ⟨ht.1, ht.2.trans hs₀S.1.2⟩
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (le_of_lt hs₀_pos)]
      exact hcont'.mono (fun t ht => ⟨ht.1, ht.2.trans hs₀S.1.2⟩)
  have hnorm_diff : ‖γ s₀ - γ 0‖ ≤ B / 2 := by
    rw [← hint_eq]
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) s₀, ‖γ' t‖ ≤ B / 2 := by
      intro t ht
      rw [Set.uIoc_of_le (le_of_lt hs₀_pos)] at ht
      have ht' : t ∈ Icc (0 : ℝ) s₀ := ⟨le_of_lt ht.1, ht.2⟩
      exact le_of_lt (hbound t ⟨ht'.1, ht'.2.trans hs₀S.1.2⟩ (hle_on t ht'))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hs₀_pos] at h1
    have h2 : B / 2 * s₀ ≤ B / 2 * 1 := mul_le_mul_of_nonneg_left hs₀S.1.2 (by linarith)
    linarith
  have htri : ‖γ s₀‖ ≤ ‖γ s₀ - γ 0‖ + ‖γ 0‖ := by
    have heq : γ s₀ = (γ s₀ - γ 0) + γ 0 := by abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  linarith [hs₀S.2]

private theorem e5_shrink_shortLeafData
    {g : MetricField} {E : Point → Matrix Index Index ℂ} {R₀ r ε : ℝ}
    {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) :
    ∃ (r₁ ε₁ : ℝ) (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ)),
      (∀ a, U' a ⊆ U a) ∧ (∀ a b, O' a b ⊆ O a b) ∧
      (∀ z ∈ O false true, z ∈ U' false → φ false true z ∈ U' true → z ∈ O' false true) ∧
      IsE2ShortLeafData g E (ε / 2) r₁ ε₁ U' O' φ H Γ := by
  have hAtlas := hData.2.2.2.2.1
  have hε_pos : 0 < ε := hData.2.1
  have hεr : ε < r := hData.2.2.1
  have h2rR0 : 2 * r < R₀ := hData.2.2.2.1
  set K_E : Set (Point × ℂ) := closedBall (0 : Point) (ε / 4) ×ˢ closedBall (0 : ℂ) 2
  have hK_E_comp : IsCompact K_E :=
    (isCompact_closedBall (0 : Point) (ε / 4)).prod (isCompact_closedBall (0 : ℂ) 2)
  have hK_E_sub : K_E ⊆ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4 := fun q hq =>
    ⟨mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hq.1; linarith),
     mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hq.2; linarith)⟩
  have hE_cont : ContinuousOn (fun q : Point × ℂ =>
      ∑ a : Bool, ∑ A : SpinIndex, ‖(e1AlphaFieldNorm g E a A q).1‖) K_E := by
    refine continuousOn_finsetSum _ (fun a _ => continuousOn_finsetSum _ (fun A _ => ?_))
    intro q hq
    have hq' := hK_E_sub hq
    have hc := e5_contAt_comp ((hData.1.2 a q hq'.1 hq'.2).2.1 A).1.continuousAt
      continuous_fst.continuousAt
    exact hc.norm.continuousWithinAt
  obtain ⟨ME0, hME0⟩ := hK_E_comp.exists_bound_of_continuousOn hE_cont
  set M_E := max 1 ME0
  have hME_pos : 0 < M_E := lt_of_lt_of_le one_pos (le_max_left 1 ME0)
  have hME_le : ∀ a A, ∀ q ∈ K_E, ‖(e1AlphaFieldNorm g E a A q).1‖ ≤ M_E := by
    intro a A q hq
    have h1 : ‖(e1AlphaFieldNorm g E a A q).1‖ ≤
        ∑ a' : Bool, ∑ A' : SpinIndex, ‖(e1AlphaFieldNorm g E a' A' q).1‖ := by
      have s1 := Finset.single_le_sum (f := fun A' => ‖(e1AlphaFieldNorm g E a A' q).1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ A)
      have s2 := Finset.single_le_sum (f := fun a' => ∑ A' : SpinIndex, ‖(e1AlphaFieldNorm g E a' A' q).1‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ a)
      exact s1.trans s2
    have hnn : 0 ≤ ∑ a' : Bool, ∑ A' : SpinIndex, ‖(e1AlphaFieldNorm g E a' A' q).1‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    have h2 := hME0 q hq
    rw [Real.norm_of_nonneg hnn] at h2
    exact h1.trans (h2.trans (le_max_right 1 ME0))
  set r₁ := min (ε / 8) (ε / (32 * M_E))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_ε8 : r₁ ≤ ε / 8 := min_le_left _ _
  have hr₁_M : r₁ ≤ ε / (32 * M_E) := min_le_right _ _
  have hr₁_r : r₁ < r := by linarith
  have h2r₁_ε2 : 2 * r₁ < ε / 2 := by linarith
  set ε₁ := min (r₁ / 4) (r₁ / (16 * M_E))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁_r4 : ε₁ ≤ r₁ / 4 := min_le_left _ _
  have hε₁_M : ε₁ ≤ r₁ / (16 * M_E) := min_le_right _ _
  have hε₁_r₁ : ε₁ < r₁ := by linarith
  have hε₁_ε : ε₁ < ε := by linarith
  set U' : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z ∈ U a | (e1AlphaSection a z).1 ∈ ball (0 : Point) r₁}
  set O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    if a = b then U' a else {z ∈ O a b | z ∈ U' a ∧ φ a b z ∈ U' b}
  have hmemO' : ∀ z, z ∈ O false true → z ∈ U' false → φ false true z ∈ U' true →
      z ∈ O' false true := fun z h1 h2 h3 => by
    simp only [O', Bool.false_eq_true, ↓reduceIte]
    exact ⟨h1, h2, h3⟩
  have hU'_open : ∀ a, IsOpen (U' a) := fun a => by
    have hsec_c : Continuous (fun z : Fin 3 → ℂ => (e1AlphaSection a z).1) :=
      continuous_pi (fun idx => by
        rcases idx with ⟨A, A'⟩
        cases a <;> fin_cases A <;> fin_cases A' <;>
          first | exact continuous_apply _ | exact continuous_const)
    exact (hAtlas.1 a).inter (isOpen_ball.preimage hsec_c)
  have hU'_sub : ∀ a, U' a ⊆ U a := fun a _ hz => hz.1
  have hO'_sub : ∀ a b, O' a b ⊆ O a b := by
    intro a b z hz
    by_cases hab : a = b
    · subst hab
      simp only [O', ↓reduceIte] at hz
      rw [(hAtlas.2.2.1 a).1]
      exact hz.1
    · simp only [O', hab, ↓reduceIte] at hz
      exact hz.1
  have hO'_open : ∀ a b, IsOpen (O' a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [O', ↓reduceIte]; exact hU'_open a
    · simp only [O', hab, ↓reduceIte]
      have hpre : IsOpen {z : Fin 3 → ℂ | z ∈ O a b ∧ φ a b z ∈ U' b} :=
        (hAtlas.2.2.2.1 a b).continuousOn.isOpen_inter_preimage (hAtlas.2.1 a b).1 (hU'_open b)
      have heq : {z ∈ O a b | z ∈ U' a ∧ φ a b z ∈ U' b} =
          U' a ∩ {z | z ∈ O a b ∧ φ a b z ∈ U' b} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
      rw [heq]; exact (hU'_open a).inter hpre
  have hAtlas' : IsHoloAtlas 3 U' O' φ := by
    refine ⟨hU'_open, fun i j => ⟨hO'_open i j, ?_⟩, fun i => ?_, fun i j => ?_,
      fun i j => ?_, fun i j x hx => ?_, fun i j l x hx hxj => ?_, fun i j x hx y hy hseq => ?_⟩
    · intro z hz
      by_cases hij : i = j
      · subst hij; simpa only [O', ↓reduceIte] using hz
      · simp only [O', hij, ↓reduceIte] at hz; exact hz.2.1
    · refine ⟨by simp [O'], fun x hx => (hAtlas.2.2.1 i).2 x (hU'_sub i hx)⟩
    · exact (hAtlas.2.2.2.1 i j).mono (hO'_sub i j)
    · intro x hx
      by_cases hij : i = j
      · subst hij
        simp only [O', ↓reduceIte] at hx ⊢
        rwa [(hAtlas.2.2.1 i).2 x (hU'_sub i hx)]
      · have hji : j ≠ i := Ne.symm hij
        simp only [O', hij, hji, ↓reduceIte] at hx ⊢
        refine ⟨hAtlas.2.2.2.2.1 i j hx.1, hx.2.2, ?_⟩
        rw [hAtlas.2.2.2.2.2.1 i j x hx.1]
        exact hx.2.1
    · exact hAtlas.2.2.2.2.2.1 i j x (hO'_sub i j hx)
    · have h1 := hAtlas.2.2.2.2.2.2.1 i j l x (hO'_sub i j hx) (hO'_sub j l hxj)
      refine ⟨?_, h1.2⟩
      by_cases hil : i = l
      · subst hil
        simp only [O', ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simpa only [O', ↓reduceIte] using hx
        · simp only [O', hij, ↓reduceIte] at hx; exact hx.2.1
      · simp only [O', hil, ↓reduceIte]
        have hxU : x ∈ U' i := by
          by_cases hij : i = j
          · subst hij; simpa only [O', ↓reduceIte] using hx
          · simp only [O', hij, ↓reduceIte] at hx; exact hx.2.1
        have hφl : φ j l (φ i j x) ∈ U' l := by
          by_cases hjl : j = l
          · subst hjl
            simp only [O', ↓reduceIte] at hxj
            rwa [(hAtlas.2.2.1 j).2 _ (hU'_sub j hxj)]
          · simp only [O', hjl, ↓reduceIte] at hxj; exact hxj.2.2
        exact ⟨h1.1, hxU, by rw [← h1.2]; exact hφl⟩
    · obtain ⟨s, hs_mem, hs_x, hs_y⟩ := hseq
      have h1 := hAtlas.2.2.2.2.2.2.2 i j x (hU'_sub i hx) y (hU'_sub j hy)
        ⟨s, fun m => hO'_sub i j (hs_mem m), hs_x, hs_y⟩
      refine ⟨?_, h1.2⟩
      by_cases hij : i = j
      · subst hij; simpa only [O', ↓reduceIte] using hx
      · simp only [O', hij, ↓reduceIte]
        exact ⟨h1.1, hx, by rw [h1.2]; exact hy⟩
  have hfwd : ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ U' a →
      ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₁), (Γ a lam z).1 ∈ ball (0 : Point) (ε / 2) := by
    intro a z hz lam hlam
    have hlam2r : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := ball_subset_ball (by linarith) hlam
    have hΓ_an := (hData.2.2.2.2.2.1 a).1
    have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
    set γ : ℝ → Point := fun s => (Γ a ((s : ℂ) • lam) z).1
    set γ' : ℝ → Point := fun s =>
      lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a ((s : ℂ) • lam) z)).1 +
      lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a ((s : ℂ) • lam) z)).1
    have hpath_c : Continuous (fun s : ℝ => ((s : ℂ) • lam, z)) :=
      (Complex.continuous_ofReal.smul continuous_const).prodMk continuous_const
    have hΓ_c : ContinuousOn (fun s : ℝ => Γ a ((s : ℂ) • lam) z) (Icc (0 : ℝ) 1) :=
      hΓ_an.continuousOn.comp hpath_c.continuousOn (fun s hs => ⟨e5_smul_mem_ball hlam2r hs, hz.1⟩)
    have hcont : ContinuousOn γ (Icc (0 : ℝ) 1) := continuous_fst.comp_continuousOn hΓ_c
    have hcont' : ContinuousOn γ' (Icc (0 : ℝ) 1) := by
      have hterm : ∀ A : SpinIndex, ContinuousOn
          (fun s : ℝ => (e1AlphaFieldNorm g E a A (Γ a ((s : ℂ) • lam) z)).1) (Icc (0 : ℝ) 1) := by
        intro A s hs
        have hmem := hΓ_prop z hz.1 ((s : ℂ) • lam) (e5_smul_mem_ball hlam2r hs)
        have h4 : (Γ a ((s : ℂ) • lam) z).2 ∈ ball (0 : ℂ) 4 :=
          ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1
        have hc := e5_contAt_comp
          ((hData.1.2 a (Γ a ((s : ℂ) • lam) z) hmem.1 h4).2.1 A).1.continuousAt
          continuous_fst.continuousAt
        exact e5_contWithinAt_comp (hΓ_c s hs) hc
      intro s hs
      exact ((continuousWithinAt_const (b := lam 0)).smul (hterm 0 s hs)).add
        ((continuousWithinAt_const (b := lam 1)).smul (hterm 1 s hs))
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := e5_hasDerivAt_ofReal t
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • lam) lam t := by
        simpa only [one_smul] using h1.smul_const lam
      have h3' := ((hΓ_prop z hz.1 _ (e5_smul_mem_ball hlam2r ht)).2.2.2.restrictScalars ℝ).comp_hasDerivAt t h2
      have h3 : HasDerivAt (fun s : ℝ => Γ a ((s : ℂ) • lam) z)
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 0 (Γ a ((t : ℂ) • lam) z)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 1 (Γ a ((t : ℂ) • lam) z))) lam) t := h3'
      have h4' := ((ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h3
      have hval : ((ContinuousLinearMap.fst ℂ Point ℂ).restrictScalars ℝ)
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 0 (Γ a ((t : ℂ) • lam) z)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 1 (Γ a ((t : ℂ) • lam) z))) lam) = γ' t := rfl
      rw [hval] at h4'
      exact h4'
    have h0 : ‖γ 0‖ < (ε / 4) / 2 := by
      have hΓ0 : Γ a 0 z = e1AlphaSection a z := ((hData.2.2.2.2.2.1 a).2.2.1 z hz.1).1
      change ‖(Γ a (((0 : ℝ) : ℂ) • lam) z).1‖ < _
      rw [Complex.ofReal_zero, zero_smul, hΓ0]
      have h1 : ‖(e1AlphaSection a z).1‖ < r₁ := mem_ball_zero_iff.mp hz.2
      linarith
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ ε / 4 → ‖γ' t‖ < (ε / 4) / 2 := by
      intro t ht hγt
      have h2 := mem_ball_zero_iff.mp (hΓ_prop z hz.1 _ (e5_smul_mem_ball hlam2r ht)).2.1
      have hqK : Γ a ((t : ℂ) • lam) z ∈ K_E :=
        ⟨mem_closedBall_zero_iff.mpr hγt, mem_closedBall_zero_iff.mpr (le_of_lt h2)⟩
      have h0le : ‖lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a ((t : ℂ) • lam) z)).1‖ ≤ ‖lam‖ * M_E := by
        rw [norm_smul]
        exact mul_le_mul (e5_norm_fin2_le lam 0) (hME_le a 0 _ hqK) (norm_nonneg _) (norm_nonneg _)
      have h1le : ‖lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a ((t : ℂ) • lam) z)).1‖ ≤ ‖lam‖ * M_E := by
        rw [norm_smul]
        exact mul_le_mul (e5_norm_fin2_le lam 1) (hME_le a 1 _ hqK) (norm_nonneg _) (norm_nonneg _)
      have hlam_lt : ‖lam‖ < 2 * r₁ := mem_ball_zero_iff.mp hlam
      have hprod_lt : 2 * ‖lam‖ * M_E < 4 * r₁ * M_E := by nlinarith
      have h4rM : 4 * r₁ * M_E ≤ ε / 8 := by
        have h := mul_le_mul_of_nonneg_right hr₁_M (by positivity : (0 : ℝ) ≤ 4 * M_E)
        have hME_ne : M_E ≠ 0 := ne_of_gt hME_pos
        have heq : ε / (32 * M_E) * (4 * M_E) = ε / 8 := by
          rw [div_mul_eq_mul_div, show (32 * M_E : ℝ) = 8 * (4 * M_E) by ring,
            mul_div_mul_right _ _ (mul_ne_zero (by norm_num) hME_ne)]
        linarith
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hstay := e5_path_stays_in_ball (by positivity : (0 : ℝ) < ε / 4) hcont hcont' hderiv h0 hbound
      1 (right_mem_Icc.mpr zero_le_one)
    simp only [γ, Complex.ofReal_one, one_smul] at hstay
    exact mem_ball_zero_iff.mpr (by linarith)
  have hbwd : ∀ (a : Bool) (x : Point), x ∈ ball (0 : Point) ε₁ →
      ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ),
        ∀ s ∈ Icc (0 : ℝ) 1,
          (Γ a ((s : ℂ) • e1AlphaFree a x) (H a (x, ζ))).1 ∈ ball (0 : Point) r₁ := by
    intro a x hx ζ hζ
    have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (le_of_lt hε₁_ε) hx
    have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hεr) hxε
    have hζ2 : ζ ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) hζ
    have hHU : H a (x, ζ) ∈ U a := (hData.2.2.2.2.2.2.2.2.1 a x hxε ζ hζ).1
    have hfree2r : e1AlphaFree a x ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      ((hData.2.2.2.2.2.1 a).2.2.2.2.2 (x, ζ) ⟨hxr, hζ2⟩ hHU).1
    have hΓ1 : Γ a (e1AlphaFree a x) (H a (x, ζ)) = (x, ζ) :=
      ((hData.2.2.2.2.2.1 a).2.2.2.2.2 (x, ζ) ⟨hxr, hζ2⟩ hHU).2
    have hΓ_an := (hData.2.2.2.2.2.1 a).1
    have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
    set lam := e1AlphaFree a x
    set z := H a (x, ζ)
    set γ : ℝ → Point := fun t => (Γ a (((1 - t : ℝ) : ℂ) • lam) z).1
    set γ' : ℝ → Point := fun t =>
      -(lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1 +
        lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1)
    have hsub_mem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hpath_c : Continuous (fun t : ℝ => (((1 - t : ℝ) : ℂ) • lam, z)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        continuous_const).prodMk continuous_const
    have hΓ_c : ContinuousOn (fun t : ℝ => Γ a (((1 - t : ℝ) : ℂ) • lam) z) (Icc (0 : ℝ) 1) :=
      hΓ_an.continuousOn.comp hpath_c.continuousOn
        (fun t ht => ⟨e5_smul_mem_ball hfree2r (hsub_mem t ht), hHU⟩)
    have hcont : ContinuousOn γ (Icc (0 : ℝ) 1) := continuous_fst.comp_continuousOn hΓ_c
    have hcont' : ContinuousOn γ' (Icc (0 : ℝ) 1) := by
      have hterm : ∀ A : SpinIndex, ContinuousOn
          (fun t : ℝ => (e1AlphaFieldNorm g E a A (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1) (Icc (0 : ℝ) 1) := by
        intro A t ht
        have hmem := hΓ_prop z hHU (((1 - t : ℝ) : ℂ) • lam) (e5_smul_mem_ball hfree2r (hsub_mem t ht))
        have h4 : (Γ a (((1 - t : ℝ) : ℂ) • lam) z).2 ∈ ball (0 : ℂ) 4 :=
          ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1
        have hc := e5_contAt_comp
          ((hData.1.2 a (Γ a (((1 - t : ℝ) : ℂ) • lam) z) hmem.1 h4).2.1 A).1.continuousAt
          continuous_fst.continuousAt
        exact e5_contWithinAt_comp (hΓ_c t ht) hc
      intro t ht
      exact (((continuousWithinAt_const (b := lam 0)).smul (hterm 0 t ht)).add
        ((continuousWithinAt_const (b := lam 1)).smul (hterm 1 t ht))).neg
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
      intro t ht
      have h1c : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t :=
        e5_hasDerivAt_ofReal_one_sub t
      have h2 : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) • lam) (-lam) t := by
        simpa only [neg_one_smul] using h1c.smul_const lam
      have h3' := ((hΓ_prop z hHU _ (e5_smul_mem_ball hfree2r (hsub_mem t ht))).2.2.2.restrictScalars ℝ).comp_hasDerivAt t h2
      have h3 : HasDerivAt (fun s : ℝ => Γ a (((1 - s : ℝ) : ℂ) • lam) z)
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z))) (-lam)) t := h3'
      have h4' := ((ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h3
      have hval : ((ContinuousLinearMap.fst ℂ Point ℂ).restrictScalars ℝ)
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z))) (-lam)) = γ' t := by
        change (-(lam 0)) • (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1 +
            (-(lam 1)) • (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1 = γ' t
        simp only [γ', neg_smul]
        abel
      rw [hval] at h4'
      exact h4'
    have h0 : ‖γ 0‖ < (r₁ / 2) / 2 := by
      change ‖(Γ a (((1 - (0 : ℝ) : ℝ) : ℂ) • lam) z).1‖ < _
      rw [sub_zero, Complex.ofReal_one, one_smul, hΓ1]
      have h1 : ‖x‖ < ε₁ := mem_ball_zero_iff.mp hx
      linarith
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ r₁ / 2 → ‖γ' t‖ < (r₁ / 2) / 2 := by
      intro t ht hγt
      have h2 := mem_ball_zero_iff.mp (hΓ_prop z hHU _ (e5_smul_mem_ball hfree2r (hsub_mem t ht))).2.1
      have hqK : Γ a (((1 - t : ℝ) : ℂ) • lam) z ∈ K_E :=
        ⟨mem_closedBall_zero_iff.mpr (by change ‖γ t‖ ≤ ε / 4; linarith),
         mem_closedBall_zero_iff.mpr (le_of_lt h2)⟩
      have hlam_lt : ‖lam‖ < ε₁ := (e5_alphaFree_norm_le a x).trans_lt (mem_ball_zero_iff.mp hx)
      have h0le : ‖lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1‖ ≤ ‖lam‖ * M_E := by
        rw [norm_smul]
        exact mul_le_mul (e5_norm_fin2_le lam 0) (hME_le a 0 _ hqK) (norm_nonneg _) (norm_nonneg _)
      have h1le : ‖lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1‖ ≤ ‖lam‖ * M_E := by
        rw [norm_smul]
        exact mul_le_mul (e5_norm_fin2_le lam 1) (hME_le a 1 _ hqK) (norm_nonneg _) (norm_nonneg _)
      have h2εM : 2 * ε₁ * M_E ≤ r₁ / 4 := by
        have h := mul_le_mul_of_nonneg_right hε₁_M (by positivity : (0 : ℝ) ≤ 2 * M_E)
        have hME_ne : M_E ≠ 0 := ne_of_gt hME_pos
        have heq : r₁ / (16 * M_E) * (2 * M_E) = r₁ / 8 := by
          rw [div_mul_eq_mul_div, show (16 * M_E : ℝ) = 8 * (2 * M_E) by ring,
            mul_div_mul_right _ _ (mul_ne_zero (by norm_num) hME_ne)]
        linarith
      have hprod_lt : 2 * ‖lam‖ * M_E < 2 * ε₁ * M_E := by nlinarith
      rw [show ‖γ' t‖ = ‖lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1 +
          lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1‖ from norm_neg _]
      exact (norm_add_le _ _).trans_lt (by linarith)
    intro s hs
    have hstay := e5_path_stays_in_ball (by positivity : (0 : ℝ) < r₁ / 2) hcont hcont' hderiv h0 hbound
      (1 - s) (hsub_mem s hs)
    simp only [γ, lam, z, sub_sub_cancel] at hstay
    exact mem_ball_zero_iff.mpr (by linarith)
  have hH_in_U' : ∀ (a : Bool) (x : Point), x ∈ ball (0 : Point) ε₁ →
      ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ), H a (x, ζ) ∈ U' a := by
    intro a x hx ζ hζ
    have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (le_of_lt hε₁_ε) hx
    have hHU : H a (x, ζ) ∈ U a := (hData.2.2.2.2.2.2.2.2.1 a x hxε ζ hζ).1
    have h0 := hbwd a x hx ζ hζ 0 (left_mem_Icc.mpr zero_le_one)
    rw [Complex.ofReal_zero, zero_smul, ((hData.2.2.2.2.2.1 a).2.2.1 _ hHU).1] at h0
    exact ⟨hHU, h0⟩
  refine ⟨r₁, ε₁, U', O', hU'_sub, hO'_sub, hmemO', ?_⟩
  refine ⟨⟨by positivity, fun a p hp1 hp2 => hData.1.2 a p (ball_subset_ball (by linarith) hp1) hp2⟩,
    hε₁_pos, hε₁_r₁, h2r₁_ε2, hAtlas', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have ha := hData.2.2.2.2.2.1 a
    refine ⟨ha.1.mono (Set.prod_mono (ball_subset_ball (by linarith)) (hU'_sub a)),
      ha.2.1.mono (Set.prod_mono (ball_subset_ball (le_of_lt hr₁_r)) Subset.rfl),
      fun z hz => ⟨(ha.2.2.1 z hz.1).1, hz.2, (ha.2.2.1 z hz.1).2.2.1, (ha.2.2.1 z hz.1).2.2.2⟩,
      fun z hz lam hlam => ?_,
      fun p hp A => ha.2.2.2.2.1 p ⟨ball_subset_ball (le_of_lt hr₁_r) hp.1, hp.2⟩ A,
      fun p hp hHp => ?_⟩
    · have hm := ha.2.2.2.1 z hz.1 lam (ball_subset_ball (by linarith) hlam)
      exact ⟨hfwd a z hz lam hlam, hm.2.1, hm.2.2.1, hm.2.2.2⟩
    · have hfree : e1AlphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r₁) := by
        rw [mem_ball_zero_iff]
        exact (e5_alphaFree_norm_le a p.1).trans_lt ((mem_ball_zero_iff.mp hp.1).trans (by linarith))
      exact ⟨hfree, (ha.2.2.2.2.2 p ⟨ball_subset_ball (le_of_lt hr₁_r) hp.1, hp.2⟩ (hU'_sub a hHp)).2⟩
  · intro a z hz
    exact hData.2.2.2.2.2.2.1 a z (hO'_sub a (!a) hz)
  · intro x hx ζ hζ1 hζ2
    have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (le_of_lt hε₁_ε) hx
    have hov := hData.2.2.2.2.2.2.2.1 x hxε ζ hζ1 hζ2
    have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr hζ2
    have hζi_43 : ζ⁻¹ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by
      rw [mem_ball_zero_iff, norm_inv]
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ1
      simpa only [inv_inv] using hlt
    have hHN : H false (x, ζ) ∈ U' false := hH_in_U' false x hx ζ hζ_43
    have hHS : H true (x, ζ⁻¹) ∈ U' true := hH_in_U' true x hx ζ⁻¹ hζi_43
    refine ⟨hmemO' _ hov.1 hHN (by rw [← hov.2.1]; exact hHS), hov.2.1, fun s hs => ?_⟩
    have hseg := hov.2.2 s hs
    exact ⟨hbwd false x hx ζ hζ_43 s hs, hseg.2.1, hseg.2.2.1, hseg.2.2.2.1,
      hseg.2.2.2.2.1, hseg.2.2.2.2.2⟩
  · intro a x hx ζ hζ
    have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (le_of_lt hε₁_ε) hx
    refine ⟨hH_in_U' a x hx ζ hζ, fun s hs =>
      ⟨hbwd a x hx ζ hζ s hs, (hData.2.2.2.2.2.2.2.2.1 a x hxε ζ hζ).2 s hs |>.2⟩⟩
  · intro a ζ hζ
    have h0 := hData.2.2.2.2.2.2.2.2.2.1 a ζ hζ
    refine ⟨h0.1, h0.2, ?_⟩
    have hsec0 : (e1AlphaSection a ![0, 0, ζ]).1 = 0 := by
      funext idx; rcases idx with ⟨A, A'⟩; cases a <;> fin_cases A <;> fin_cases A' <;> rfl
    rw [hsec0]
    exact mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hr₁_pos)
  · intro ζ hζ1 hζ2
    have h0 := hData.2.2.2.2.2.2.2.2.2.2 ζ hζ1 hζ2
    have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr hζ2
    have hζi_43 : ζ⁻¹ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by
      rw [mem_ball_zero_iff, norm_inv]
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ1
      simpa only [inv_inv] using hlt
    have hsec0 : ∀ a : Bool, ∀ w : ℂ, (e1AlphaSection a ![0, 0, w]).1 = 0 := fun a w => by
      funext idx; rcases idx with ⟨A, A'⟩; cases a <;> fin_cases A <;> fin_cases A' <;> rfl
    refine ⟨hmemO' _ h0.1
      ⟨(hData.2.2.2.2.2.2.2.2.2.1 false ζ hζ_43).2,
        by rw [hsec0]; exact mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hr₁_pos)⟩
      (by rw [h0.2]; exact ⟨(hData.2.2.2.2.2.2.2.2.2.1 true ζ⁻¹ hζi_43).2,
        by rw [hsec0]; exact mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hr₁_pos)⟩), h0.2⟩

private theorem e5_param_compact_bound
    {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]
    {W_sub : Set P} (hW : IsOpen W_sub)
    {K_P : Set P} (hKP : IsCompact K_P) (hKPsub : K_P ⊆ W_sub)
    {K_X : Set X} (hKX : IsCompact K_X) (hKXne : K_X.Nonempty)
    {f : P × X → ℝ} (hf : ∀ q ∈ K_P ×ˢ K_X, ContinuousAt f q) :
    ∃ (W₀ : Set P) (C : ℝ), IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ W_sub ∧ 1 ≤ C ∧
      ∀ p ∈ W₀, ∀ x ∈ K_X, f (p, x) ≤ C := by
  by_cases hKPne : K_P.Nonempty
  · obtain ⟨C0, hC0⟩ := (hKP.prod hKX).exists_bound_of_continuousOn
      (fun q hq => (hf q hq).continuousWithinAt)
    set C := max 1 (C0 + 1)
    have hloc : ∀ p : K_P, ∃ rp : ℝ, 0 < rp ∧ ball p.1 rp ⊆ W_sub ∧
        ∀ p' ∈ ball p.1 rp, ∀ x ∈ K_X, f (p', x) ≤ C := by
      intro p
      obtain ⟨ηW, hηW_pos, hηW_sub⟩ := Metric.isOpen_iff.mp hW p.1 (hKPsub p.2)
      have hν : ∀ u : K_X, ∃ ν : ℝ, 0 < ν ∧ ∀ q ∈ ball (p.1, u.1) ν, f q ≤ C := by
        intro u
        obtain ⟨ν, hν_pos, hν_lt⟩ := Metric.continuousAt_iff.mp (hf (p.1, u.1) ⟨p.2, u.2⟩) 1 one_pos
        refine ⟨ν, hν_pos, fun q hq => ?_⟩
        have hd : |f q - f (p.1, u.1)| < 1 := by
          simpa only [Real.dist_eq] using hν_lt (mem_ball.mp hq)
        have hlt : f q - f (p.1, u.1) < 1 := (abs_lt.mp hd).2
        have h0 : f (p.1, u.1) ≤ C0 :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC0 (p.1, u.1) ⟨p.2, u.2⟩)
        have hle : C0 + 1 ≤ C := le_max_right 1 (C0 + 1)
        linarith
      choose ν hν_pos hν_bd using hν
      obtain ⟨tu, htu_cov⟩ := hKX.elim_finite_subcover
        (fun u : K_X => ball u.1 (ν u)) (fun _ => isOpen_ball)
        (fun v hv => Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hν_pos ⟨v, hv⟩)⟩)
      have htu_ne : tu.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hKXne
        obtain ⟨u, hut, _⟩ := Set.mem_iUnion₂.mp (htu_cov hx₀)
        exact ⟨u, hut⟩
      set m := tu.inf' htu_ne ν
      have hm_pos : 0 < m := (Finset.lt_inf'_iff htu_ne).mpr (fun u _ => hν_pos u)
      refine ⟨min ηW m, lt_min hηW_pos hm_pos, (ball_subset_ball (min_le_left _ _)).trans hηW_sub,
        fun p' hp' x hx => ?_⟩
      obtain ⟨u, hut, hx_ball⟩ := Set.mem_iUnion₂.mp (htu_cov hx)
      have hm_le : m ≤ ν u := Finset.inf'_le ν hut
      exact hν_bd u (p', x) (by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt ((mem_ball.mp hp').trans_le ((min_le_right _ _).trans hm_le))
          (mem_ball.mp hx_ball))
    choose rp hrp_pos hrp_W hrp_bd using hloc
    obtain ⟨tP, htP_cov⟩ := hKP.elim_finite_subcover
      (fun p : K_P => ball p.1 (rp p)) (fun _ => isOpen_ball)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrp_pos ⟨q, hq⟩)⟩)
    refine ⟨⋃ p ∈ tP, ball p.1 (rp p), C, isOpen_biUnion (fun _ _ => isOpen_ball),
      htP_cov, Set.iUnion₂_subset (fun p _ => hrp_W p), le_max_left 1 (C0 + 1),
      fun p' hp' x hx => ?_⟩
    obtain ⟨p, _, hp'_ball⟩ := Set.mem_iUnion₂.mp hp'
    exact hrp_bd p p' hp'_ball x hx
  · rw [Set.not_nonempty_iff_eq_empty] at hKPne
    subst hKPne
    exact ⟨∅, 1, isOpen_empty, Subset.rfl, Set.empty_subset _, le_rfl, fun _ h => h.elim⟩

private theorem e5_param_compact_shrink_domain
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {K_P : Set P} (hKP : IsCompact K_P) (hKPsub : K_P ⊆ W) :
    ∃ (W₁ W₂ : Set P) (δ_O ε_in : ℝ),
      IsOpen W₁ ∧ K_P ⊆ W₁ ∧ W₁ ⊆ W ∧
      IsOpen W₂ ∧ K_P ⊆ W₂ ∧ W₂ ⊆ W₁ ∧ W₂.Nonempty ∧
      0 < δ_O ∧ δ_O < ε / 4 ∧ δ_O < r / 2 ∧
      IsOpen (e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ)) ∧
      e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ) ⊆ O_in ∧
      (∀ p ∈ W₁, ∀ z ∈ e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
        (s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
        Γ p true ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) (φ p false true z) ∈
          ball (0 : Point) (ε / 4) ×ˢ ball (0 : ℂ) 3) ∧
      0 < ε_in ∧ ε_in < ε / 2 ∧
      (∀ p ∈ W₂, ∀ x ∈ ball (0 : Point) ε_in,
        ∀ ζ : ℂ, (50 / 41 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 50 / 41 →
        H p false (x, ζ) ∈ e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ) ∧
        H p false (x, ζ) ∈ U_in false) := by
  obtain ⟨p₀, hp₀⟩ := hFam.2.1
  have hε_pos : 0 < ε := (hFam.2.2.2.2.2.1 p₀ hp₀).2.2.1.2.1
  have hεr : ε < r := (hFam.2.2.2.2.2.1 p₀ hp₀).2.2.1.2.2.1
  set K_P' : Set P := K_P ∪ {p₀}
  have hKP'_comp : IsCompact K_P' := hKP.union isCompact_singleton
  have hKP'_sub : K_P' ⊆ W := Set.union_subset hKPsub (Set.singleton_subset_iff.mpr hp₀)
  -- Step A: shrink overlap annulus to `O_shrunk` so `Γ_S(s • ![z 0, z 1], φ z) ∈ ball (ε/4) × ball 3`
  set K_911 : Set ℂ := closedBall (0 : ℂ) (11 / 9 : ℝ) ∩ {w : ℂ | (9 / 11 : ℝ) ≤ ‖w‖}
  have hK911_comp : IsCompact K_911 :=
    (isCompact_closedBall (0 : ℂ) (11 / 9 : ℝ)).inter_right (isClosed_le continuous_const continuous_norm)
  set Ω_Γ : Set (P × ((Fin 3 → ℂ) × ℝ)) :=
    {q | q.1 ∈ W ∧ q.2.1 ∈ O_in ∧ ‖q.2.1 0‖ < r / 2 ∧ ‖q.2.1 1‖ < r / 2 ∧ |q.2.2| < 2}
  have hΩ_Γ_open : IsOpen Ω_Γ := by
    have h1 : IsOpen {q : P × ((Fin 3 → ℂ) × ℝ) | q.1 ∈ W} := hFam.1.preimage continuous_fst
    have h2 : IsOpen {q : P × ((Fin 3 → ℂ) × ℝ) | q.2.1 ∈ O_in} :=
      hFam.2.2.2.2.1.preimage (continuous_fst.comp continuous_snd)
    have h3 : IsOpen {q : P × ((Fin 3 → ℂ) × ℝ) | ‖q.2.1 0‖ < r / 2} :=
      isOpen_lt (((continuous_apply (0 : Fin 3)).comp (continuous_fst.comp continuous_snd)).norm) continuous_const
    have h4 : IsOpen {q : P × ((Fin 3 → ℂ) × ℝ) | ‖q.2.1 1‖ < r / 2} :=
      isOpen_lt (((continuous_apply (1 : Fin 3)).comp (continuous_fst.comp continuous_snd)).norm) continuous_const
    have h5 : IsOpen {q : P × ((Fin 3 → ℂ) × ℝ) | |q.2.2| < 2} :=
      isOpen_lt ((continuous_snd.comp continuous_snd).abs) continuous_const
    have heq : Ω_Γ = {q | q.1 ∈ W} ∩ ({q | q.2.1 ∈ O_in} ∩ ({q | ‖q.2.1 0‖ < r / 2} ∩
        ({q | ‖q.2.1 1‖ < r / 2} ∩ {q | |q.2.2| < 2}))) := by
      ext q; simp only [Ω_Γ, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]; exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  set S_Γ : Set (P × ((Fin 3 → ℂ) × ℝ)) :=
    {q | q ∈ Ω_Γ ∧
      Γ q.1 true ((q.2.2 : ℂ) • (![q.2.1 0, q.2.1 1] : Fin 2 → ℂ)) (φ q.1 false true q.2.1) ∈
        ball (0 : Point) (ε / 4) ×ˢ ball (0 : ℂ) 3}
  have hSΓ_open : IsOpen S_Γ := by
    have hmap_cont : ContinuousOn
        (fun q : P × ((Fin 3 → ℂ) × ℝ) =>
          Γ q.1 true ((q.2.2 : ℂ) • (![q.2.1 0, q.2.1 1] : Fin 2 → ℂ)) (φ q.1 false true q.2.1))
        Ω_Γ := by
      intro q hq
      have hbp := hFam.2.2.2.2.2.1 q.1 hq.1
      have hφ_in : φ q.1 false true q.2.1 ∈ U_in true := hbp.2.2.2.2.2.1 q.2.1 hq.2.1
      have hlam_2r : (q.2.2 : ℂ) • (![q.2.1 0, q.2.1 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hvec_lt : ‖(![q.2.1 0, q.2.1 1] : Fin 2 → ℂ)‖ < r / 2 := by
          rw [pi_norm_lt_iff (by linarith)]
          intro i; fin_cases i
          · exact hq.2.2.1
          · exact hq.2.2.2.1
        have h1 : |q.2.2| * ‖(![q.2.1 0, q.2.1 1] : Fin 2 → ℂ)‖ < 2 * (r / 2) :=
          mul_lt_mul_of_nonneg hq.2.2.2.2 hvec_lt (abs_nonneg _) (norm_nonneg _)
        linarith
      have hφ_c : ContinuousAt (fun s : P × ((Fin 3 → ℂ) × ℝ) => φ s.1 false true s.2.1) q :=
        e5_contAt_comp (continuousAt_fst.prodMk (continuous_fst.comp continuous_snd).continuousAt)
          (hFam.2.2.2.2.2.2.2.2.2.2.1 (q.1, q.2.1) ⟨hq.1, hq.2.1⟩).continuousAt
      have hlam_c : ContinuousAt (fun s : P × ((Fin 3 → ℂ) × ℝ) =>
          (s.2.2 : ℂ) • (![s.2.1 0, s.2.1 1] : Fin 2 → ℂ)) q := by
        have hv : Continuous (fun s : P × ((Fin 3 → ℂ) × ℝ) => (![s.2.1 0, s.2.1 1] : Fin 2 → ℂ)) :=
          continuous_pi (fun i => by
            fin_cases i
            · exact (continuous_apply (0 : Fin 3)).comp (continuous_fst.comp continuous_snd)
            · exact (continuous_apply (1 : Fin 3)).comp (continuous_fst.comp continuous_snd))
        exact ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).smul hv).continuousAt
      have harg_c := continuousAt_fst.prodMk (hlam_c.prodMk hφ_c)
      exact (e5_contAt_comp harg_c
        (hFam.2.2.2.2.2.2.2.2.2.2.2.2 true
          (q.1, ((q.2.2 : ℂ) • ![q.2.1 0, q.2.1 1], φ q.1 false true q.2.1))
          ⟨hq.1, hlam_2r, hφ_in⟩).continuousAt).continuousWithinAt
    exact hmap_cont.isOpen_inter_preimage hΩ_Γ_open (isOpen_ball.prod isOpen_ball)
  have hSΓ_axis : ∀ p ∈ W, ∀ ζ ∈ K_911, ∀ s ∈ Icc (0 : ℝ) 1,
      (p, ((![0, 0, ζ] : Fin 3 → ℂ), s)) ∈ S_Γ := by
    intro p hp ζ hζ s hs
    have hbp := hFam.2.2.2.2.2.1 p hp
    have hDatap := hbp.2.2.1
    have hζ_hi : ‖ζ‖ ≤ 11 / 9 := mem_closedBall_zero_iff.mp hζ.1
    have hζ_lo : (9 / 11 : ℝ) ≤ ‖ζ‖ := hζ.2
    have hζ_Oin : (![0, 0, ζ] : Fin 3 → ℂ) ∈ O_in :=
      hFam.2.2.2.2.2.2.2.1 ζ
        (lt_of_lt_of_le (by norm_num : (5 / 4 : ℝ)⁻¹ < 9 / 11) hζ_lo)
        (lt_of_le_of_lt hζ_hi (by norm_num : (11 / 9 : ℝ) < 5 / 4))
    have hφ0 : φ p false true ![0, 0, ζ] = ![0, 0, ζ⁻¹] :=
      (hDatap.2.2.2.2.2.2.2.2.2.2 ζ
        (lt_of_lt_of_le (by norm_num : (4 / 3 : ℝ)⁻¹ < 9 / 11) hζ_lo)
        (lt_of_le_of_lt hζ_hi (by norm_num : (11 / 9 : ℝ) < 4 / 3))).2
    have hφU : φ p false true ![0, 0, ζ] ∈ U p true :=
      hbp.2.2.2.1 true (hbp.2.2.2.2.2.1 ![0, 0, ζ] hζ_Oin)
    have hlam0 : (s : ℂ) • (![(![0, 0, ζ] : Fin 3 → ℂ) 0, (![0, 0, ζ] : Fin 3 → ℂ) 1] : Fin 2 → ℂ) = 0 := by
      funext i; fin_cases i <;> simp
    have hΓ0 : Γ p true ((s : ℂ) • (![(![0, 0, ζ] : Fin 3 → ℂ) 0, (![0, 0, ζ] : Fin 3 → ℂ) 1] : Fin 2 → ℂ))
        (φ p false true ![0, 0, ζ]) = (0, ζ⁻¹) := by
      rw [hlam0, ((hDatap.2.2.2.2.2.1 true).2.2.1 _ hφU).1, hφ0]
      apply Prod.ext
      · funext idx; rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A' <;> rfl
      · rfl
    refine ⟨⟨hp, hζ_Oin, by change ‖(0 : ℂ)‖ < r / 2; rw [norm_zero]; linarith,
      by change ‖(0 : ℂ)‖ < r / 2; rw [norm_zero]; linarith,
      by rw [abs_of_nonneg hs.1]; linarith [hs.2]⟩, ?_⟩
    rw [hΓ0]
    refine ⟨mem_ball_zero_iff.mpr (by rw [norm_zero]; positivity), mem_ball_zero_iff.mpr ?_⟩
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 11) hζ_lo).trans_lt
      (by norm_num : (9 / 11 : ℝ)⁻¹ < 3)
  have hloc1 : ∀ p : K_P', ∃ rp : ℝ, 0 < rp ∧ rp < ε / 4 ∧ rp < r / 2 ∧ ball p.1 rp ⊆ W ∧
      ∀ p' ∈ ball p.1 rp, ∀ z : Fin 3 → ℂ, ‖z 0‖ < rp → ‖z 1‖ < rp →
        (9 / 11 : ℝ) < ‖z 2‖ → ‖z 2‖ < 11 / 9 → ∀ s ∈ Icc (0 : ℝ) 1,
        (p', (z, s)) ∈ S_Γ := by
    intro p
    obtain ⟨ηW, hηW_pos, hηW_sub⟩ := Metric.isOpen_iff.mp hFam.1 p.1 (hKP'_sub p.2)
    have hη : ∀ u : K_911 ×ˢ Icc (0 : ℝ) 1,
        ∃ η : ℝ, 0 < η ∧ ball (p.1, ((![0, 0, u.1.1] : Fin 3 → ℂ), u.1.2)) η ⊆ S_Γ :=
      fun u => Metric.isOpen_iff.mp hSΓ_open _ (hSΓ_axis p.1 (hKP'_sub p.2) u.1.1 u.2.1 u.1.2 u.2.2)
    choose η hη_pos hη_sub using hη
    obtain ⟨t, ht_cov⟩ := (hK911_comp.prod isCompact_Icc).elim_finite_subcover
      (fun u : K_911 ×ˢ Icc (0 : ℝ) 1 => ball u.1 (η u)) (fun _ => isOpen_ball)
      (fun v hv => Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hη_pos ⟨v, hv⟩)⟩)
    have ht_ne : t.Nonempty := by
      have h10 : ((1 : ℂ), (0 : ℝ)) ∈ K_911 ×ˢ Icc (0 : ℝ) 1 :=
        ⟨⟨mem_closedBall_zero_iff.mpr (by rw [norm_one]; norm_num),
          show (9 / 11 : ℝ) ≤ ‖(1 : ℂ)‖ by rw [norm_one]; norm_num⟩,
         left_mem_Icc.mpr zero_le_one⟩
      obtain ⟨u, hut, _⟩ := Set.mem_iUnion₂.mp (ht_cov h10)
      exact ⟨u, hut⟩
    set m := t.inf' ht_ne η
    have hm_pos : 0 < m := (Finset.lt_inf'_iff ht_ne).mpr (fun u _ => hη_pos u)
    set rp := min ηW (min m (min (ε / 8) (r / 4)))
    have hrp_pos : 0 < rp := lt_min hηW_pos (lt_min hm_pos (lt_min (by positivity) (by linarith)))
    have hrp_m : rp ≤ m := (min_le_right _ _).trans (min_le_left _ _)
    have hrp_ε4 : rp < ε / 4 := lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
    have hrp_r2 : rp < r / 2 := lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
    refine ⟨rp, hrp_pos, hrp_ε4, hrp_r2, (ball_subset_ball (min_le_left _ _)).trans hηW_sub,
      fun p' hp' z hz0 hz1 hz2_lo hz2_hi s hs => ?_⟩
    have hzs : (z 2, s) ∈ K_911 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨mem_closedBall_zero_iff.mpr (le_of_lt hz2_hi), le_of_lt hz2_lo⟩, hs⟩
    obtain ⟨u, hut, hu_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hzs)
    have hm_le : m ≤ η u := Finset.inf'_le η hut
    have hdu := Metric.mem_ball.mp hu_ball
    rw [Prod.dist_eq] at hdu
    have hdp : dist p' p.1 < η u := (Metric.mem_ball.mp hp').trans_le (hrp_m.trans hm_le)
    have hdz : dist z (![0, 0, u.1.1] : Fin 3 → ℂ) < η u := by
      rw [dist_pi_lt_iff (hη_pos u)]; intro i; fin_cases i
      · change dist (z 0) 0 < η u; rw [dist_zero_right]; exact hz0.trans_le (hrp_m.trans hm_le)
      · change dist (z 1) 0 < η u; rw [dist_zero_right]; exact hz1.trans_le (hrp_m.trans hm_le)
      · exact (le_max_left _ _).trans_lt hdu
    have hds : dist s u.1.2 < η u := (le_max_right _ _).trans_lt hdu
    exact hη_sub u (by rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]; exact max_lt hdp (max_lt hdz hds))
  choose rp1 hrp1_pos hrp1_ε4 hrp1_r2 hrp1_W hrp1_S using hloc1
  obtain ⟨tP1, htP1_cov⟩ := hKP'_comp.elim_finite_subcover
    (fun p : K_P' => ball p.1 (rp1 p)) (fun _ => isOpen_ball)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrp1_pos ⟨q, hq⟩)⟩)
  have htP1_ne : tP1.Nonempty := by
    obtain ⟨p, hpt, _⟩ := Set.mem_iUnion₂.mp (htP1_cov (Or.inr rfl))
    exact ⟨p, hpt⟩
  set W₁ : Set P := ⋃ p ∈ tP1, ball p.1 (rp1 p)
  have hW₁_open : IsOpen W₁ := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hKP'_W₁ : K_P' ⊆ W₁ := htP1_cov
  have hKP_W₁ : K_P ⊆ W₁ := Set.subset_union_left.trans hKP'_W₁
  have hW₁_W : W₁ ⊆ W := Set.iUnion₂_subset (fun p _ => hrp1_W p)
  set δ_O := tP1.inf' htP1_ne rp1
  have hδO_pos : 0 < δ_O := (Finset.lt_inf'_iff htP1_ne).mpr (fun p _ => hrp1_pos p)
  obtain ⟨p₁, hp₁t⟩ := htP1_ne
  have hδO_ε4 : δ_O < ε / 4 := (Finset.inf'_le rp1 hp₁t).trans_lt (hrp1_ε4 p₁)
  have hδO_r2 : δ_O < r / 2 := (Finset.inf'_le rp1 hp₁t).trans_lt (hrp1_r2 p₁)
  set O_shrunk : Set (Fin 3 → ℂ) := e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ)
  have hOshrunk_open : IsOpen O_shrunk := by
    have h1 : IsOpen {z : Fin 3 → ℂ | ‖z 0‖ < δ_O} :=
      isOpen_lt ((continuous_apply (0 : Fin 3)).norm) continuous_const
    have h2 : IsOpen {z : Fin 3 → ℂ | ‖z 1‖ < δ_O} :=
      isOpen_lt ((continuous_apply (1 : Fin 3)).norm) continuous_const
    have h3 : IsOpen {z : Fin 3 → ℂ | (9 / 11 : ℝ) < ‖z 2‖} :=
      isOpen_lt continuous_const ((continuous_apply (2 : Fin 3)).norm)
    have h4 : IsOpen {z : Fin 3 → ℂ | ‖z 2‖ < 11 / 9} :=
      isOpen_lt ((continuous_apply (2 : Fin 3)).norm) continuous_const
    have heq : O_shrunk = {z | ‖z 0‖ < δ_O} ∩ ({z | ‖z 1‖ < δ_O} ∩
        ({z | (9 / 11 : ℝ) < ‖z 2‖} ∩ {z | ‖z 2‖ < 11 / 9})) := by
      ext z; simp only [O_shrunk, e1OverlapAnnulus, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]; exact h1.inter (h2.inter (h3.inter h4))
  have hSΓ_on : ∀ p ∈ W₁, ∀ z ∈ O_shrunk, ∀ s ∈ Icc (0 : ℝ) 1, (p, (z, s)) ∈ S_Γ := by
    intro p hp z hz s hs
    obtain ⟨q, hqt, hp_ball⟩ := Set.mem_iUnion₂.mp hp
    have hle : δ_O ≤ rp1 q := Finset.inf'_le rp1 hqt
    exact hrp1_S q p hp_ball z (hz.1.trans_le hle) (hz.2.1.trans_le hle) hz.2.2.1 hz.2.2.2 s hs
  have hOshrunk_Oin : O_shrunk ⊆ O_in := fun z hz =>
    (hSΓ_on p₀ (hKP'_W₁ (Or.inr rfl)) z hz 0 (left_mem_Icc.mpr zero_le_one)).1.2.1
  have hΓ_shrunk : ∀ p ∈ W₁, ∀ z ∈ O_shrunk, ∀ s ∈ Icc (0 : ℝ) 1,
      (s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
      Γ p true ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) (φ p false true z) ∈
        ball (0 : Point) (ε / 4) ×ˢ ball (0 : ℂ) 3 := by
    intro p hp z hz s hs
    have hS := hSΓ_on p hp z hz s hs
    refine ⟨?_, hS.2⟩
    have hvec_lt : ‖(![z 0, z 1] : Fin 2 → ℂ)‖ < 2 * r := by
      rw [pi_norm_lt_iff (by linarith)]
      intro i; fin_cases i
      · exact hz.1.trans (by linarith)
      · exact hz.2.1.trans (by linarith)
    exact e5_smul_mem_ball (mem_ball_zero_iff.mpr hvec_lt) hs
  -- Step B: find `W₂ ⊆ W₁` and `0 < ε_in < ε / 2` so `H_N(x, ζ) ∈ O_shrunk` for `‖x‖ < ε_in`, `(50/41)⁻¹ < ‖ζ‖ < 50/41`
  set K_50 : Set ℂ := closedBall (0 : ℂ) (50 / 41 : ℝ) ∩ {w : ℂ | (41 / 50 : ℝ) ≤ ‖w‖}
  have hK50_comp : IsCompact K_50 :=
    (isCompact_closedBall (0 : ℂ) (50 / 41 : ℝ)).inter_right (isClosed_le continuous_const continuous_norm)
  set Ω_H : Set (P × (Point × ℂ)) := W₁ ×ˢ (ball (0 : Point) (ε / 2) ×ˢ ball (0 : ℂ) 2)
  have hΩ_H_open : IsOpen Ω_H := hW₁_open.prod (isOpen_ball.prod isOpen_ball)
  set S_H : Set (P × (Point × ℂ)) := {q | q ∈ Ω_H ∧ H q.1 false q.2 ∈ O_shrunk}
  have hSH_open : IsOpen S_H := by
    have hsub : Ω_H ⊆ W ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) 2) :=
      Set.prod_mono hW₁_W (Set.prod_mono (ball_subset_ball (by linarith)) Subset.rfl)
    exact ((hFam.2.2.2.2.2.2.2.2.2.2.2.1 false).continuousOn.mono hsub).isOpen_inter_preimage
      hΩ_H_open hOshrunk_open
  have hSH_axis : ∀ p ∈ W₁, ∀ ζ ∈ K_50, (p, ((0 : Point), ζ)) ∈ S_H := by
    intro p hp ζ hζ
    have hDatap := (hFam.2.2.2.2.2.1 p (hW₁_W hp)).2.2.1
    have hζ_hi : ‖ζ‖ ≤ 50 / 41 := mem_closedBall_zero_iff.mp hζ.1
    have hζ_lo : (41 / 50 : ℝ) ≤ ‖ζ‖ := hζ.2
    have hH0 : H p false (0, ζ) = ![0, 0, ζ] :=
      (hDatap.2.2.2.2.2.2.2.2.2.1 false ζ (mem_ball_zero_iff.mpr (by linarith))).1
    refine ⟨⟨hp, mem_ball_zero_iff.mpr (by rw [norm_zero]; positivity),
      mem_ball_zero_iff.mpr (by linarith)⟩, ?_⟩
    rw [hH0]
    exact ⟨by change ‖(0 : ℂ)‖ < δ_O; rw [norm_zero]; exact hδO_pos,
      by change ‖(0 : ℂ)‖ < δ_O; rw [norm_zero]; exact hδO_pos,
      by change (9 / 11 : ℝ) < ‖ζ‖; linarith,
      by change ‖ζ‖ < 11 / 9; linarith⟩
  have hloc2 : ∀ p : K_P', ∃ rp : ℝ, 0 < rp ∧ rp < ε / 2 ∧ ball p.1 rp ⊆ W₁ ∧
      ∀ p' ∈ ball p.1 rp, ∀ x ∈ ball (0 : Point) rp, ∀ ζ ∈ K_50, (p', (x, ζ)) ∈ S_H := by
    intro p
    obtain ⟨ηW, hηW_pos, hηW_sub⟩ := Metric.isOpen_iff.mp hW₁_open p.1 (hKP'_W₁ p.2)
    have hη : ∀ ζ : K_50, ∃ η : ℝ, 0 < η ∧ ball (p.1, ((0 : Point), ζ.1)) η ⊆ S_H :=
      fun ζ => Metric.isOpen_iff.mp hSH_open _ (hSH_axis p.1 (hKP'_W₁ p.2) ζ.1 ζ.2)
    choose η hη_pos hη_sub using hη
    obtain ⟨t, ht_cov⟩ := hK50_comp.elim_finite_subcover
      (fun ζ : K_50 => ball ζ.1 (η ζ)) (fun _ => isOpen_ball)
      (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hη_pos ⟨w, hw⟩)⟩)
    have ht_ne : t.Nonempty := by
      have h1 : (1 : ℂ) ∈ K_50 :=
        ⟨mem_closedBall_zero_iff.mpr (by rw [norm_one]; norm_num),
         show (41 / 50 : ℝ) ≤ ‖(1 : ℂ)‖ by rw [norm_one]; norm_num⟩
      obtain ⟨ζ, hζt, _⟩ := Set.mem_iUnion₂.mp (ht_cov h1)
      exact ⟨ζ, hζt⟩
    set m := t.inf' ht_ne η
    have hm_pos : 0 < m := (Finset.lt_inf'_iff ht_ne).mpr (fun ζ _ => hη_pos ζ)
    set rp := min ηW (min m (ε / 4))
    have hrp_pos : 0 < rp := lt_min hηW_pos (lt_min hm_pos (by positivity))
    have hrp_m : rp ≤ m := (min_le_right _ _).trans (min_le_left _ _)
    have hrp_ε2 : rp < ε / 2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    refine ⟨rp, hrp_pos, hrp_ε2, (ball_subset_ball (min_le_left _ _)).trans hηW_sub,
      fun p' hp' x hx ζ hζ => ?_⟩
    obtain ⟨u, hut, hu_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hζ)
    have hm_le : m ≤ η u := Finset.inf'_le η hut
    have hdp : dist p' p.1 < η u := (Metric.mem_ball.mp hp').trans_le (hrp_m.trans hm_le)
    have hdx : dist x 0 < η u := by rw [dist_zero_right]; exact (mem_ball_zero_iff.mp hx).trans_le (hrp_m.trans hm_le)
    exact hη_sub u (by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      exact max_lt hdp (max_lt hdx (Metric.mem_ball.mp hu_ball)))
  choose rp2 hrp2_pos hrp2_ε2 hrp2_W₁ hrp2_S using hloc2
  obtain ⟨tP2, htP2_cov⟩ := hKP'_comp.elim_finite_subcover
    (fun p : K_P' => ball p.1 (rp2 p)) (fun _ => isOpen_ball)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrp2_pos ⟨q, hq⟩)⟩)
  have htP2_ne : tP2.Nonempty := by
    obtain ⟨p, hpt, _⟩ := Set.mem_iUnion₂.mp (htP2_cov (Or.inr rfl))
    exact ⟨p, hpt⟩
  set W₂ : Set P := ⋃ p ∈ tP2, ball p.1 (rp2 p)
  have hW₂_open : IsOpen W₂ := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hKP_W₂ : K_P ⊆ W₂ := Set.subset_union_left.trans htP2_cov
  have hW₂_W₁ : W₂ ⊆ W₁ := Set.iUnion₂_subset (fun p _ => hrp2_W₁ p)
  have hW₂_ne : W₂.Nonempty := ⟨p₀, htP2_cov (Or.inr rfl)⟩
  set ε_in := tP2.inf' htP2_ne rp2
  have hεin_pos : 0 < ε_in := (Finset.lt_inf'_iff htP2_ne).mpr (fun p _ => hrp2_pos p)
  obtain ⟨p₂, hp₂t⟩ := htP2_ne
  have hεin_ε2 : ε_in < ε / 2 := (Finset.inf'_le rp2 hp₂t).trans_lt (hrp2_ε2 p₂)
  refine ⟨W₁, W₂, δ_O, ε_in, hW₁_open, hKP_W₁, hW₁_W, hW₂_open, hKP_W₂, hW₂_W₁, hW₂_ne,
    hδO_pos, hδO_ε4, hδO_r2, hOshrunk_open, hOshrunk_Oin, hΓ_shrunk, hεin_pos, hεin_ε2, ?_⟩
  intro p hp x hx ζ hζ1 hζ2
  obtain ⟨q, hqt, hp_ball⟩ := Set.mem_iUnion₂.mp hp
  have hle : ε_in ≤ rp2 q := Finset.inf'_le rp2 hqt
  have hζK : ζ ∈ K_50 := ⟨mem_closedBall_zero_iff.mpr (le_of_lt hζ2), by
    change (41 / 50 : ℝ) ≤ ‖ζ‖
    have hinv : ((50 / 41 : ℝ))⁻¹ = (41 / 50 : ℝ) := by norm_num
    linarith⟩
  have hS := hrp2_S q p hp_ball x (ball_subset_ball hle hx) ζ hζK
  have hbp := hFam.2.2.2.2.2.1 p (hW₁_W (hW₂_W₁ hp))
  have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (by linarith) hx
  exact ⟨hS.2, (hbp.2.2.2.2.2.2 x hxε ζ
    (lt_trans (by norm_num : (5 / 4 : ℝ)⁻¹ < (50 / 41 : ℝ)⁻¹) hζ1)
    (lt_trans hζ2 (by norm_num : (50 / 41 : ℝ) < 5 / 4))).2⟩

private theorem e5_param_line_integral_analytic
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W₁ : Set P} {O_in O_shrunk U_S : Set (Fin 3 → ℂ)} {r ε : ℝ}
    (φ_NS : P → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Γ_S : P → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (t_S : P → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (k_S : P → SpinIndex → Point × ℂ → ℂ)
    (hW₁_open : IsOpen W₁) (hW₁_W : W₁ ⊆ W)
    (hOshrunk_open : IsOpen O_shrunk) (hOshrunk_Oin : O_shrunk ⊆ O_in)
    (hφ_in : ∀ p ∈ W, ∀ z ∈ O_in, φ_NS p z ∈ U_S)
    (hφ_an : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ_NS q.1 q.2) (W ×ˢ O_in))
    (hΓ_an : AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ_S q.1 q.2.1 q.2.2)
      (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_S)))
    (hΓ_shrunk : ∀ p ∈ W₁, ∀ z ∈ O_shrunk, ∀ s ∈ Icc (0 : ℝ) 1,
      (s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
      Γ_S p ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) (φ_NS p z) ∈
        ball (0 : Point) (ε / 2) ×ˢ ball (0 : ℂ) 4)
    (ht_an : AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => t_S q.1 q.2.1 q.2.2)
      (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_S)))
    (ht_ne : ∀ p ∈ W, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ z ∈ U_S, t_S p lam z ≠ 0)
    (hk_an : ∀ A : SpinIndex, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => k_S q.1 A q.2)
      (W ×ˢ (ball (0 : Point) (ε / 2) ×ˢ ball (0 : ℂ) 4))) :
    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
      ∫ s in (0 : ℝ)..1,
        (t_S q.1 ((s : ℂ) • ![q.2 0, q.2 1]) (φ_NS q.1 q.2))⁻¹ *
          ((![q.2 0, q.2 1] : Fin 2 → ℂ) 0 *
            k_S q.1 0 (Γ_S q.1 ((s : ℂ) • ![q.2 0, q.2 1]) (φ_NS q.1 q.2)) +
          (![q.2 0, q.2 1] : Fin 2 → ℂ) 1 *
            k_S q.1 1 (Γ_S q.1 ((s : ℂ) • ![q.2 0, q.2 1]) (φ_NS q.1 q.2))))
      (W₁ ×ˢ O_shrunk) := by
  set Ω : Set (P × (Fin 3 → ℂ)) := W₁ ×ˢ O_shrunk
  have hΩ_open : IsOpen Ω := hW₁_open.prod hOshrunk_open
  set G : P × (Fin 3 → ℂ) → ℝ → ℂ := fun q s =>
    (t_S q.1 ((s : ℂ) • ![q.2 0, q.2 1]) (φ_NS q.1 q.2))⁻¹ *
      ((![q.2 0, q.2 1] : Fin 2 → ℂ) 0 *
        k_S q.1 0 (Γ_S q.1 ((s : ℂ) • ![q.2 0, q.2 1]) (φ_NS q.1 q.2)) +
      (![q.2 0, q.2 1] : Fin 2 → ℂ) 1 *
        k_S q.1 1 (Γ_S q.1 ((s : ℂ) • ![q.2 0, q.2 1]) (φ_NS q.1 q.2)))
  have hG_cont : ContinuousOn (fun p : (P × (Fin 3 → ℂ)) × ℝ => G p.1 p.2) (Ω ×ˢ Icc (0 : ℝ) 1) := by
    intro p hp
    have hqW : p.1.1 ∈ W := hW₁_W hp.1.1
    have hφU : φ_NS p.1.1 p.1.2 ∈ U_S := hφ_in p.1.1 hqW p.1.2 (hOshrunk_Oin hp.1.2)
    have hΓs := hΓ_shrunk p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2
    have hlam_c : ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ =>
        (u.2 : ℂ) • (![u.1.2 0, u.1.2 1] : Fin 2 → ℂ)) p := by
      have hv : Continuous (fun u : (P × (Fin 3 → ℂ)) × ℝ => (![u.1.2 0, u.1.2 1] : Fin 2 → ℂ)) :=
        continuous_pi (fun i => by
          fin_cases i
          · exact (continuous_apply (0 : Fin 3)).comp (continuous_snd.comp continuous_fst)
          · exact (continuous_apply (1 : Fin 3)).comp (continuous_snd.comp continuous_fst))
      exact ((Complex.continuous_ofReal.comp continuous_snd).smul hv).continuousAt
    have hφ_c : ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ => φ_NS u.1.1 u.1.2) p :=
      e5_contAt_comp continuousAt_fst (hφ_an p.1 ⟨hqW, hOshrunk_Oin hp.1.2⟩).continuousAt
    have harg_c : ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ =>
        (u.1.1, ((u.2 : ℂ) • ![u.1.2 0, u.1.2 1], φ_NS u.1.1 u.1.2))) p :=
      (continuous_fst.comp continuous_fst).continuousAt.prodMk (hlam_c.prodMk hφ_c)
    have ht_c : ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ =>
        t_S u.1.1 ((u.2 : ℂ) • ![u.1.2 0, u.1.2 1]) (φ_NS u.1.1 u.1.2)) p :=
      e5_contAt_comp harg_c
        (ht_an (p.1.1, ((p.2 : ℂ) • ![p.1.2 0, p.1.2 1], φ_NS p.1.1 p.1.2)) ⟨hqW, hΓs.1, hφU⟩).continuousAt
    have hΓ_c : ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ =>
        Γ_S u.1.1 ((u.2 : ℂ) • ![u.1.2 0, u.1.2 1]) (φ_NS u.1.1 u.1.2)) p :=
      e5_contAt_comp harg_c
        (hΓ_an (p.1.1, ((p.2 : ℂ) • ![p.1.2 0, p.1.2 1], φ_NS p.1.1 p.1.2)) ⟨hqW, hΓs.1, hφU⟩).continuousAt
    have hpair_c : ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ =>
        (u.1.1, Γ_S u.1.1 ((u.2 : ℂ) • ![u.1.2 0, u.1.2 1]) (φ_NS u.1.1 u.1.2))) p :=
      (continuous_fst.comp continuous_fst).continuousAt.prodMk hΓ_c
    have hk_c : ∀ A : SpinIndex, ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ =>
        k_S u.1.1 A (Γ_S u.1.1 ((u.2 : ℂ) • ![u.1.2 0, u.1.2 1]) (φ_NS u.1.1 u.1.2))) p := fun A =>
      e5_contAt_comp hpair_c
        (hk_an A (p.1.1, Γ_S p.1.1 ((p.2 : ℂ) • ![p.1.2 0, p.1.2 1]) (φ_NS p.1.1 p.1.2))
          ⟨hqW, hΓs.2⟩).continuousAt
    have hz0_c : ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ => (![u.1.2 0, u.1.2 1] : Fin 2 → ℂ) 0) p :=
      ((continuous_apply (0 : Fin 3)).comp (continuous_snd.comp continuous_fst)).continuousAt
    have hz1_c : ContinuousAt (fun u : (P × (Fin 3 → ℂ)) × ℝ => (![u.1.2 0, u.1.2 1] : Fin 2 → ℂ) 1) p :=
      ((continuous_apply (1 : Fin 3)).comp (continuous_snd.comp continuous_fst)).continuousAt
    exact ((ht_c.inv₀ (ht_ne p.1.1 hqW _ hΓs.1 _ hφU)).mul
      ((hz0_c.mul (hk_c 0)).add (hz1_c.mul (hk_c 1)))).continuousWithinAt
  have hG_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun q => G q s) Ω := by
    intro s hs q hq
    have hqW : q.1 ∈ W := hW₁_W hq.1
    have hφU : φ_NS q.1 q.2 ∈ U_S := hφ_in q.1 hqW q.2 (hOshrunk_Oin hq.2)
    have hΓs := hΓ_shrunk q.1 hq.1 q.2 hq.2 s hs
    have hlam_d : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) =>
        (s : ℂ) • (![u.2 0, u.2 1] : Fin 2 → ℂ)) q := by
      have hv : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) => (![u.2 0, u.2 1] : Fin 2 → ℂ)) q :=
        differentiableAt_pi.mpr (fun i => by
          fin_cases i
          · exact ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
              (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).differentiableAt
          · exact ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
              (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).differentiableAt)
      exact hv.const_smul (s : ℂ)
    have hφ_d : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) => φ_NS u.1 u.2) q :=
      (hφ_an q ⟨hqW, hOshrunk_Oin hq.2⟩).differentiableAt
    have harg_d : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) =>
        (u.1, ((s : ℂ) • ![u.2 0, u.2 1], φ_NS u.1 u.2))) q :=
      (differentiableAt_fst (p := q)).prodMk (hlam_d.prodMk hφ_d)
    have ht_d : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) =>
        t_S u.1 ((s : ℂ) • ![u.2 0, u.2 1]) (φ_NS u.1 u.2)) q :=
      e5_diffAt_comp harg_d
        (ht_an (q.1, ((s : ℂ) • ![q.2 0, q.2 1], φ_NS q.1 q.2)) ⟨hqW, hΓs.1, hφU⟩).differentiableAt
    have hΓ_d : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) =>
        Γ_S u.1 ((s : ℂ) • ![u.2 0, u.2 1]) (φ_NS u.1 u.2)) q :=
      e5_diffAt_comp harg_d
        (hΓ_an (q.1, ((s : ℂ) • ![q.2 0, q.2 1], φ_NS q.1 q.2)) ⟨hqW, hΓs.1, hφU⟩).differentiableAt
    have hpair_d : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) =>
        (u.1, Γ_S u.1 ((s : ℂ) • ![u.2 0, u.2 1]) (φ_NS u.1 u.2))) q :=
      (differentiableAt_fst (p := q)).prodMk hΓ_d
    have hk_d : ∀ A : SpinIndex, DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) =>
        k_S u.1 A (Γ_S u.1 ((s : ℂ) • ![u.2 0, u.2 1]) (φ_NS u.1 u.2))) q := fun A =>
      e5_diffAt_comp hpair_d
        (hk_an A (q.1, Γ_S q.1 ((s : ℂ) • ![q.2 0, q.2 1]) (φ_NS q.1 q.2))
          ⟨hqW, hΓs.2⟩).differentiableAt
    have hz0_d : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) => (![u.2 0, u.2 1] : Fin 2 → ℂ) 0) q :=
      ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).differentiableAt
    have hz1_d : DifferentiableAt ℂ (fun u : P × (Fin 3 → ℂ) => (![u.2 0, u.2 1] : Fin 2 → ℂ) 1) q :=
      ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).differentiableAt
    exact ((e5_diffAt_comp ht_d (hasDerivAt_inv (ht_ne q.1 hqW _ hΓs.1 _ hφU)).differentiableAt).fun_mul
      ((hz0_d.fun_mul (hk_d 0)).fun_add (hz1_d.fun_mul (hk_d 1)))).differentiableWithinAt
  exact hOsgood (P × (Fin 3 → ℂ)) Ω _ hΩ_open
    (hIntFDeriv (P × (Fin 3 → ℂ)) Ω G 0 1 hΩ_open zero_le_one hG_cont hG_diff).1

private theorem e5_param_KPb_analytic
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W₁ : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε δ_O : ℝ}
    {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (hW₁_open : IsOpen W₁) (hW₁_W : W₁ ⊆ W)
    (hδO_ε4 : δ_O < ε / 4)
    (hOshrunk_open : IsOpen (e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ)))
    (hOshrunk_Oin : e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ) ⊆ O_in)
    (hΓ_shrunk : ∀ p ∈ W₁, ∀ z ∈ e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1,
      (s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
      Γ p true ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) (φ p false true z) ∈
        ball (0 : Point) (ε / 4) ×ˢ ball (0 : ℂ) 3)
    (hPF_S : AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
      e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) true q.2.1 q.2.2)
      (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in true)))
    {ψ : P → Point → (Fin 4 → SpinIndex) → ℂ}
    (hψ_an : ∀ B, AnalyticOnNhd ℂ (fun q : P × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) ε))
    (hsplit_an : ∀ A, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      e1SplitNorm (g q.1) (E q.1) (ψ q.1) true A q.2)
      (W ×ˢ (ball (0 : Point) (ε / 2) ×ˢ ball (0 : ℂ) 4))) :
    AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
      e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1) (ψ q.1) q.2)
      (W₁ ×ˢ e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ)) := by
  obtain ⟨p₀, hp₀⟩ := hFam.2.1
  have hε_pos : 0 < ε := (hFam.2.2.2.2.2.1 p₀ hp₀).2.2.1.2.1
  set O_shrunk : Set (Fin 3 → ℂ) := e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ)
  have hI_an := e5_param_line_integral_analytic hIntFDeriv hOsgood
    (fun p z => φ p false true z)
    (fun p lam z => Γ p true lam z)
    (fun p lam z => e1ParallelFactor6 (g p) (E p) (Γ p) true lam z)
    (fun p A q => e1SplitNorm (g p) (E p) (ψ p) true A q)
    hW₁_open hW₁_W hOshrunk_open hOshrunk_Oin
    (fun p hp z hz => (hFam.2.2.2.2.2.1 p hp).2.2.2.2.2.1 z hz)
    hFam.2.2.2.2.2.2.2.2.2.2.1
    (hFam.2.2.2.2.2.2.2.2.2.2.2.2 true)
    (fun p hp z hz s hs =>
      ⟨(hΓ_shrunk p hp z hz s hs).1,
       ball_subset_ball (by linarith) (hΓ_shrunk p hp z hz s hs).2.1,
       ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (hΓ_shrunk p hp z hz s hs).2.2⟩)
    hPF_S
    (fun _ _ _ _ _ _ => pow_ne_zero 6 (Complex.exp_ne_zero _))
    hsplit_an
  intro q hq
  have hqW : q.1 ∈ W := hW₁_W hq.1
  have hbp := hFam.2.2.2.2.2.1 q.1 hqW
  have hz2_ne : q.2 2 ≠ 0 := by intro h0; have := hq.2.2.2.1; rw [h0, norm_zero] at this; linarith
  have hsec_in : (e1AlphaSection false q.2).1 ∈ ball (0 : Point) ε := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε_pos]
    intro idx; rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A'
    · change ‖q.2 0‖ < ε; linarith [hq.2.1]
    · change ‖(0 : ℂ)‖ < ε; rw [norm_zero]; exact hε_pos
    · change ‖q.2 1‖ < ε; linarith [hq.2.2.1]
    · change ‖(0 : ℂ)‖ < ε; rw [norm_zero]; exact hε_pos
  have hterm1 : AnalyticAt ℂ (fun u : P × (Fin 3 → ℂ) => e1FiveTermLift (ψ u.1) (e1AlphaSection false u.2)) q := by
    unfold e1FiveTermLift
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 5)) (fun j _ => ?_)
    have hsec1 : AnalyticAt ℂ (fun u : P × (Fin 3 → ℂ) => (u.1, (e1AlphaSection false u.2).1)) q :=
      e5_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q)) (AnalyticAt.pi (fun idx => by
        rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A'
        · exact ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
        · exact analyticAt_const
        · exact ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
        · exact analyticAt_const))
    have hψj := e5_analyticAt_comp hsec1
      (hψ_an (fun i : Fin 4 => if (i : ℕ) < (j : ℕ) then 1 else 0) (q.1, (e1AlphaSection false q.2).1)
        ⟨hqW, hsec_in⟩)
    have hpow_eq : (fun u : P × (Fin 3 → ℂ) => (e1AlphaSection false u.2).2 ^ (-((j : ℕ) : ℤ) - 1)) =
        fun u => (u.2 2 ^ ((j : ℕ) + 1))⁻¹ := funext (fun u => by
      change (u.2 2) ^ (-((j : ℕ) : ℤ) - 1) = _
      rw [show (-((j : ℕ) : ℤ) - 1 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast])
    have hpow : AnalyticAt ℂ (fun u : P × (Fin 3 → ℂ) => (e1AlphaSection false u.2).2 ^ (-((j : ℕ) : ℤ) - 1)) q := by
      rw [hpow_eq]
      exact ((((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q).pow ((j : ℕ) + 1)).fun_inv
        (pow_ne_zero ((j : ℕ) + 1) hz2_ne)
    exact hψj.fun_mul hpow
  have hpow6 : AnalyticAt ℂ (fun u : P × (Fin 3 → ℂ) => (u.2 2) ^ (-6 : ℤ)) q := by
    have heq : (fun u : P × (Fin 3 → ℂ) => (u.2 2) ^ (-6 : ℤ)) = fun u => (u.2 2 ^ (6 : ℕ))⁻¹ :=
      funext (fun u => by rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast])
    rw [heq]
    exact ((((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q).pow 6).fun_inv (pow_ne_zero 6 hz2_ne)
  have hlam1_mem : (![q.2 0, q.2 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    have h := (hΓ_shrunk q.1 hq.1 q.2 hq.2 1 (right_mem_Icc.mpr zero_le_one)).1
    simpa only [Complex.ofReal_one, one_smul] using h
  have hlam_an : AnalyticAt ℂ (fun u : P × (Fin 3 → ℂ) => (![u.2 0, u.2 1] : Fin 2 → ℂ)) q :=
    AnalyticAt.pi (fun i => by
      fin_cases i
      · exact ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q
      · exact ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ))).analyticAt q)
  have hφ_in : φ q.1 false true q.2 ∈ U_in true := hbp.2.2.2.2.2.1 q.2 (hOshrunk_Oin hq.2)
  have ht_an := e5_analyticAt_comp
    (e5_analyticAt_prodMk (analyticAt_fst (𝕜 := ℂ) (p := q))
      (e5_analyticAt_prodMk hlam_an (hFam.2.2.2.2.2.2.2.2.2.2.1 q ⟨hqW, hOshrunk_Oin hq.2⟩)))
    (hPF_S (q.1, (![q.2 0, q.2 1], φ q.1 false true q.2)) ⟨hqW, hlam1_mem, hφ_in⟩)
  exact hterm1.fun_sub (hpow6.fun_mul (ht_an.fun_mul (hI_an q hq)))

private theorem e5_param_KPb_zero
    (hFlat : T_e_5_filtration_flat)
    (hStage3 : T_e_1_penrose_inverse)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W₂ : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε ε_in : ℝ}
    {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (hW₂_W : W₂ ⊆ W)
    (hεin_pos : 0 < ε_in) (hεin_ε2 : ε_in < ε / 2)
    {b : P → (Fin 3 → ℂ) → ℂ}
    (hψ_massless : ∀ p ∈ W, IsNegMasslessOn (g p) (E p) ε
      (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p)))
    (hF_b_an : AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      e1QuotientPullback (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1) q.2)
      (W ×ˢ (ball (0 : Point) ε ×ˢ {ζ : ℂ | (5 / 4 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 5 / 4})))
    (hF_KPb_an : AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      e1QuotientPullback (g q.1) (E q.1) (H q.1) (Γ q.1)
        (e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1)
          (e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1))) q.2)
      (W₂ ×ˢ (ball (0 : Point) ε_in ×ˢ {ζ : ℂ | (50 / 41 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 50 / 41})))
    (hF_d_an : AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      e1QuotientPullback (g q.1) (E q.1) (H q.1) (Γ q.1)
        (fun z => e1PenroseInverse (g q.1) (E q.1) (φ q.1) (Γ q.1)
          (e1CurvedContour2Chart (g q.1) (E q.1) (H q.1) (Γ q.1) (b q.1)) z - b q.1 z) q.2)
      (W₂ ×ˢ (ball (0 : Point) ε_in ×ˢ {ζ : ℂ | (50 / 41 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 50 / 41}))) :
    ∀ p ∈ W₂, ∀ x ∈ ball (0 : Point) ε_in, ∀ B,
      e1CurvedContour2Chart (g p) (E p) (H p) (Γ p)
        (fun z => e1PenroseInverse (g p) (E p) (φ p) (Γ p)
          (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p)) z - b p z) x B = 0 := by
  obtain ⟨p₀, hp₀⟩ := hFam.2.1
  have hDatap₀ := (hFam.2.2.2.2.2.1 p₀ hp₀).2.2.1
  have hε_pos : 0 < ε := hDatap₀.2.1
  have hεr : ε < r := hDatap₀.2.2.1
  have h2rR0 : 2 * r < R₀ := hDatap₀.2.2.2.1
  set ψ : P → Point → (Fin 4 → SpinIndex) → ℂ := fun p =>
    e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p)
  set KPb : P → (Fin 3 → ℂ) → ℂ := fun p => e1PenroseInverse (g p) (E p) (φ p) (Γ p) (ψ p)
  set d : P → (Fin 3 → ℂ) → ℂ := fun p z => KPb p z - b p z
  intro p hpW₂
  have hpW : p ∈ W := hW₂_W hpW₂
  have hbp := hFam.2.2.2.2.2.1 p hpW
  have hDatap := hbp.2.2.1
  obtain ⟨r₁, ε₁, U', O', _, _, _, hData'⟩ := e5_shrink_shortLeafData hDatap
  have hS3' := hStage3 (Λ p) (g p) ρ (E p) (ε / 2) r₁ ε₁ U' O' (φ p) (H p) (Γ p)
    hbp.1 hbp.2.1 (by linarith [hFam.2.2.1]) hData'
  have hPK_eq := (hS3'.2.2.1.2.1 ε (ψ p) (by linarith) (by linarith [hFam.2.2.1]) (hψ_massless p hpW)).2.2
  intro x hx B
  have hPd_an : AnalyticOnNhd ℂ
      (fun y => e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (d p) y B) (ball (0 : Point) ε_in) := by
    have hsph1 : sphere (0 : ℂ) |(1 : ℝ)| ⊆ {ζ : ℂ | (50 / 41 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 50 / 41} := fun ζ hζ => by
      rw [abs_one] at hζ; have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
    have hdiff : DifferentiableOn ℂ
        (fun y => e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (d p) y B) (ball (0 : Point) ε_in) := by
      unfold e1CurvedContour2Chart e1Spin4Contour
      refine (differentiableOn_const ((2 * (Real.pi : ℂ) * I)⁻¹)).fun_mul
        (hCircDiff Point (ball (0 : Point) ε_in)
          (fun y ζ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
            e1QuotientPullback (g p) (E p) (H p) (Γ p) (d p) (y, ζ))
          0 1 isOpen_ball ?_ ?_)
      · intro q hq
        have hpow_c : ContinuousAt (fun s : Point × ℂ => ∏ i : Fin 4, e1AlphaPiLow false s.2 (B i)) q := by
          have heq : (fun s : Point × ℂ => ∏ i : Fin 4, e1AlphaPiLow false s.2 (B i)) =
              fun s => s.2 ^ e5_param_spinCount4 B := funext (fun s => e5_param_prod_piLow4_eq_pow B s.2)
          rw [heq]; exact ((continuous_pow _).comp continuous_snd).continuousAt
        have hF_c := (e5_analyticAt_right (hF_d_an (p, q) ⟨hpW₂, hq.1, hsph1 hq.2⟩)).continuousAt
        exact (hpow_c.mul hF_c).continuousWithinAt
      · intro ζ hζ y hy
        have hF_d := e5_diffAt_comp ((differentiableAt_id (x := y)).prodMk (differentiableAt_const (x := y) ζ))
          (e5_analyticAt_right (hF_d_an (p, (y, ζ)) ⟨hpW₂, hy, hsph1 hζ⟩)).differentiableAt
        exact ((differentiableAt_const _).fun_mul hF_d).differentiableWithinAt
    exact hOsgood Point (ball (0 : Point) ε_in) _ isOpen_ball hdiff
  have hPd_small : ∀ y ∈ ball (0 : Point) (min ε_in ε₁),
      e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (d p) y B = 0 := by
    intro y hy
    have hy_in : y ∈ ball (0 : Point) ε_in := ball_subset_ball (min_le_left _ _) hy
    have hy_1 : y ∈ ball (0 : Point) ε₁ := ball_subset_ball (min_le_right _ _) hy
    have hy_ε : y ∈ ball (0 : Point) ε := ball_subset_ball (by linarith) hy_in
    have hcongr : Set.EqOn
        (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
          e1QuotientPullback (g p) (E p) (H p) (Γ p) (d p) (y, ζ))
        (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
          e1QuotientPullback (g p) (E p) (H p) (Γ p) (KPb p) (y, ζ) -
          (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
          e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p) (y, ζ))
        (sphere (0 : ℂ) 1) := fun ζ _ => by
      dsimp only [d, e1QuotientPullback]; ring
    have hpow_c : Continuous (fun ζ : ℂ => ∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) := by
      have heq : (fun ζ : ℂ => ∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) =
          fun ζ => ζ ^ e5_param_spinCount4 B := funext (fun ζ => e5_param_prod_piLow4_eq_pow B ζ)
      rw [heq]; exact continuous_pow _
    have hci1 : CircleIntegrable (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
        e1QuotientPullback (g p) (E p) (H p) (Γ p) (KPb p) (y, ζ)) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hc := (e5_analyticAt_right (e5_analyticAt_right
        (hF_KPb_an (p, (y, ζ)) ⟨hpW₂, hy_in, by rw [h1]; norm_num, by rw [h1]; norm_num⟩))).continuousAt
      exact (hpow_c.continuousAt.mul hc).continuousWithinAt
    have hci2 : CircleIntegrable (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
        e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p) (y, ζ)) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hc := (e5_analyticAt_right (e5_analyticAt_right
        (hF_b_an (p, (y, ζ)) ⟨hpW, hy_ε, by rw [h1]; norm_num, by rw [h1]; norm_num⟩))).continuousAt
      exact (hpow_c.continuousAt.mul hc).continuousWithinAt
    have hsub : e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (d p) y B =
        e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (KPb p) y B - ψ p y B := by
      unfold ψ e1CurvedContour2Chart e1Spin4Contour
      rw [circleIntegral.integral_congr zero_le_one hcongr, circleIntegral.integral_sub hci1 hci2]
      ring
    rw [hsub, hPK_eq y hy_1 B, sub_self]
  exact hFlat.2.2.1 ε_in (min ε_in ε₁)
    (fun y => e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (d p) y B)
    (lt_min hεin_pos hData'.2.1) (min_le_left _ _) hPd_an hPd_small x hx

private theorem e5_param_left_inverse_bounds_geom
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W₃ : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ}
    {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {K_P : Set P} (hKP : IsCompact K_P)
    (hW₃_open : IsOpen W₃) (hKP_W₃ : K_P ⊆ W₃) (hW₃_W : W₃ ⊆ W)
    (hPF_N : AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =>
      e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) false q.2.1 q.2.2)
      (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in false)))
    (hB_an : ∀ m i j, AnalyticOnNhd ℂ (fun q : P × Point =>
      e1PrimedSpinConn (g q.1) (E q.1) q.2 m i j) (W ×ˢ ball (0 : Point) ρ))
    (hmin_inv : ∀ i j, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      (e1AlphaFreeMinor (E q.1) true q.2)⁻¹ i j)
      (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4))) :
    ∃ (W_g : Set P) (Ct1 Cm Ce Cb : ℝ),
      IsOpen W_g ∧ K_P ⊆ W_g ∧ W_g ⊆ W₃ ∧
      1 ≤ Ct1 ∧ 1 ≤ Cm ∧ 1 ≤ Ce ∧ 1 ≤ Cb ∧
      (∀ p ∈ W_g, ∀ q ∈ closedBall (0 : Point) (ε / 2) ×ˢ sphere (0 : ℂ) 1,
        ‖e1ParallelFactor6 (g p) (E p) (Γ p) false (e1AlphaFree false q.1) (H p false q)‖ ≤ Ct1) ∧
      (∀ p ∈ W_g, ∀ q ∈ closedBall (0 : Point) (ε / 4) ×ˢ closedBall (0 : ℂ) 3,
        ∑ C : SpinIndex, ∑ A : SpinIndex, ‖(e1AlphaFreeMinor (E p) true q)⁻¹ C A‖ ≤ Cm) ∧
      (∀ p ∈ W_g, ∀ x ∈ closedBall (0 : Point) (ε / 4),
        ∑ C : SpinIndex, ∑ A' : SpinIndex, ‖e1FrameVec (E p) x C A'‖ ≤ Ce) ∧
      (∀ p ∈ W_g, ∀ x ∈ closedBall (0 : Point) (ε / 4),
        ∑ C : SpinIndex, ∑ A' : SpinIndex, ∑ i : SpinIndex, ∑ j : SpinIndex,
          ‖e1PrimedSpinConnDir (g p) (E p) x (e1FrameVec (E p) x C A') i j‖ ≤ Cb) := by
  obtain ⟨p₀, hp₀⟩ := hFam.2.1
  have hDatap₀ := (hFam.2.2.2.2.2.1 p₀ hp₀).2.2.1
  have hε_pos : 0 < ε := hDatap₀.2.1
  have hεr : ε < r := hDatap₀.2.2.1
  have h2rR0 : 2 * r < R₀ := hDatap₀.2.2.2.1
  have hE_an := hFam.2.2.2.2.2.2.2.2.2.1
  -- 1. `Ct1`
  obtain ⟨W_t1, Ct1, hWt1_open, hKP_Wt1, hWt1_W₃, hCt1_ge1, hCt1_le⟩ :=
    e5_param_compact_bound hW₃_open hKP hKP_W₃
      ((isCompact_closedBall (0 : Point) (ε / 2)).prod (isCompact_sphere (0 : ℂ) 1))
      ⟨((0 : Point), (1 : ℂ)),
        mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity),
        mem_sphere_zero_iff_norm.mpr norm_one⟩
      (f := fun q : P × (Point × ℂ) =>
        ‖e1ParallelFactor6 (g q.1) (E q.1) (Γ q.1) false (e1AlphaFree false q.2.1) (H q.1 false q.2)‖)
      (fun q hq => by
        have hqW : q.1 ∈ W := hW₃_W (hKP_W₃ hq.1)
        have hbp := hFam.2.2.2.2.2.1 q.1 hqW
        have hDatap := hbp.2.2.1
        have hqx : q.2.1 ∈ ball (0 : Point) ε := closedBall_subset_ball (by linarith) hq.2.1
        have hqr : q.2.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hεr) hqx
        have h1 : ‖q.2.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq.2.2
        have hq2 : q.2.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith)
        have hHU_in : H q.1 false q.2 ∈ U_in false :=
          (hbp.2.2.2.2.2.2 q.2.1 hqx q.2.2 (by rw [h1]; norm_num) (by rw [h1]; norm_num)).2
        have hfree : e1AlphaFree false q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
          ((hDatap.2.2.2.2.2.1 false).2.2.2.2.2 q.2 ⟨hqr, hq2⟩ (hbp.2.2.2.1 false hHU_in)).1
        have hfree_c : ContinuousAt (fun s : P × (Point × ℂ) => e1AlphaFree false s.2.1) q :=
          continuousAt_pi.mpr (fun B =>
            ((continuous_apply (B, (1 : SpinIndex))).comp (continuous_fst.comp continuous_snd)).continuousAt)
        have hH_c : ContinuousAt (fun s : P × (Point × ℂ) => H s.1 false s.2) q :=
          (hFam.2.2.2.2.2.2.2.2.2.2.2.1 false q ⟨hqW, hqr, hq2⟩).continuousAt
        exact (e5_contAt_comp (continuousAt_fst.prodMk (hfree_c.prodMk hH_c))
          (hPF_N (q.1, (e1AlphaFree false q.2.1, H q.1 false q.2)) ⟨hqW, hfree, hHU_in⟩).continuousAt).norm)
  -- 2. `Cm`
  obtain ⟨W_m, Cm, hWm_open, hKP_Wm, _, hCm_ge1, hCm_sum⟩ :=
    e5_param_compact_bound hW₃_open hKP hKP_W₃
      ((isCompact_closedBall (0 : Point) (ε / 4)).prod (isCompact_closedBall (0 : ℂ) 3))
      ⟨((0 : Point), (0 : ℂ)),
        mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity),
        mem_closedBall_zero_iff.mpr (by rw [norm_zero]; norm_num)⟩
      (f := fun q : P × (Point × ℂ) =>
        ∑ C : SpinIndex, ∑ A : SpinIndex, ‖(e1AlphaFreeMinor (E q.1) true q.2)⁻¹ C A‖)
      (fun q hq => e5_continuousAt_finsetSum _ (fun C _ => e5_continuousAt_finsetSum _ (fun A _ =>
        (hmin_inv C A q ⟨hW₃_W (hKP_W₃ hq.1),
          closedBall_subset_ball (by linarith) hq.2.1,
          closedBall_subset_ball (by norm_num) hq.2.2⟩).continuousAt.norm)))
  -- 3. `Ce`
  obtain ⟨W_e, Ce, hWe_open, hKP_We, _, hCe_ge1, hCe_sum⟩ :=
    e5_param_compact_bound hW₃_open hKP hKP_W₃
      (isCompact_closedBall (0 : Point) (ε / 4))
      ⟨(0 : Point), mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)⟩
      (f := fun q : P × Point =>
        ∑ C : SpinIndex, ∑ A' : SpinIndex, ‖e1FrameVec (E q.1) q.2 C A'‖)
      (fun q hq => e5_continuousAt_finsetSum _ (fun C _ => e5_continuousAt_finsetSum _ (fun A' _ =>
        (continuousAt_pi.mpr (fun m => by
          have heq : (fun s : P × Point => e1FrameVec (E s.1) s.2 C A' m) =
              fun s => E s.1 s.2 m (C, A') := funext (fun s => e5_frameVec_apply (E s.1) s.2 C A' m)
          rw [heq]
          exact (hE_an m (C, A') q ⟨hW₃_W (hKP_W₃ hq.1),
            closedBall_subset_ball (by linarith [hFam.2.2.1]) hq.2⟩).continuousAt)).norm)))
  -- 4. `Cb`
  obtain ⟨W_b, Cb, hWb_open, hKP_Wb, _, hCb_ge1, hCb_sum⟩ :=
    e5_param_compact_bound hW₃_open hKP hKP_W₃
      (isCompact_closedBall (0 : Point) (ε / 4))
      ⟨(0 : Point), mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)⟩
      (f := fun q : P × Point =>
        ∑ C : SpinIndex, ∑ A' : SpinIndex, ∑ i : SpinIndex, ∑ j : SpinIndex,
          ‖e1PrimedSpinConnDir (g q.1) (E q.1) q.2 (e1FrameVec (E q.1) q.2 C A') i j‖)
      (fun q hq => e5_continuousAt_finsetSum _ (fun C _ => e5_continuousAt_finsetSum _ (fun A' _ =>
        e5_continuousAt_finsetSum _ (fun i _ => e5_continuousAt_finsetSum _ (fun j _ => by
          have hqρ : q ∈ W ×ˢ ball (0 : Point) ρ :=
            ⟨hW₃_W (hKP_W₃ hq.1), closedBall_subset_ball (by linarith [hFam.2.2.1]) hq.2⟩
          have hc : ContinuousAt (fun s : P × Point =>
              e1PrimedSpinConnDir (g s.1) (E s.1) s.2 (e1FrameVec (E s.1) s.2 C A') i j) q := by
            unfold e1PrimedSpinConnDir
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, e5_frameVec_apply]
            exact e5_continuousAt_finsetSum _ (fun m _ =>
              (hE_an m (C, A') q hqρ).continuousAt.mul (hB_an m i j q hqρ).continuousAt)
          exact hc.norm)))))
  refine ⟨W_t1 ∩ (W_m ∩ (W_e ∩ W_b)), Ct1, Cm, Ce, Cb,
    hWt1_open.inter (hWm_open.inter (hWe_open.inter hWb_open)),
    fun p hp => ⟨hKP_Wt1 hp, hKP_Wm hp, hKP_We hp, hKP_Wb hp⟩,
    fun _ hp => hWt1_W₃ hp.1,
    hCt1_ge1, hCm_ge1, hCe_ge1, hCb_ge1,
    fun p hp => hCt1_le p hp.1,
    fun p hp => hCm_sum p hp.2.1,
    fun p hp => hCe_sum p hp.2.2.1,
    fun p hp => hCb_sum p hp.2.2.2⟩

private theorem e5_param_bound_tS
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W₃ : Set P} {O_in U_S : Set (Fin 3 → ℂ)} {r δ'' : ℝ}
    {K_P : Set P} (hW₃_open : IsOpen W₃) (hKP : IsCompact K_P) (hKP_W₃ : K_P ⊆ W₃) (hW₃_W : W₃ ⊆ W)
    (hKxw_comp : IsCompact (e5_K_xw δ'')) (hKxw_ne : (e5_K_xw δ'').Nonempty)
    (H_N : P → Point × ℂ → Fin 3 → ℂ)
    (φ_NS : P → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (t_S : P → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (hH_K_mem : ∀ p ∈ W₃, ∀ q ∈ e5_K_xw δ'',
      q.1 ∈ ball (0 : Point) r ∧ q.2 ∈ ball (0 : ℂ) 2 ∧
      H_N p q ∈ O_in ∧
      (![H_N p q 0, H_N p q 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
      φ_NS p (H_N p q) ∈ U_S)
    (hH_an : AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H_N q.1 q.2)
      (W ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) 2)))
    (hφ_an : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ_NS q.1 q.2) (W ×ˢ O_in))
    (ht_an : AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => t_S q.1 q.2.1 q.2.2)
      (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_S))) :
    ∃ (W_tS : Set P) (CtS : ℝ),
      IsOpen W_tS ∧ K_P ⊆ W_tS ∧ W_tS ⊆ W₃ ∧ 1 ≤ CtS ∧
      ∀ p ∈ W_tS, ∀ q ∈ e5_K_xw δ'',
        ‖t_S p (![H_N p q 0, H_N p q 1] : Fin 2 → ℂ) (φ_NS p (H_N p q))‖ ≤ CtS :=
  e5_param_compact_bound hW₃_open hKP hKP_W₃ hKxw_comp hKxw_ne
    (f := fun q : P × (Point × ℂ) =>
      ‖t_S q.1 (![H_N q.1 q.2 0, H_N q.1 q.2 1] : Fin 2 → ℂ) (φ_NS q.1 (H_N q.1 q.2))‖)
    (fun q hq => by
      have hm := hH_K_mem q.1 (hKP_W₃ hq.1) q.2 hq.2
      have hqW : q.1 ∈ W := hW₃_W (hKP_W₃ hq.1)
      have hH_c : ContinuousAt (fun s : P × (Point × ℂ) => H_N s.1 s.2) q :=
        (hH_an q ⟨hqW, hm.1, hm.2.1⟩).continuousAt
      have hlam_c : ContinuousAt (fun s : P × (Point × ℂ) =>
          (![H_N s.1 s.2 0, H_N s.1 s.2 1] : Fin 2 → ℂ)) q :=
        continuousAt_pi.mpr (fun i => by
          fin_cases i
          · exact e5_contAt_comp hH_c (continuous_apply (0 : Fin 3)).continuousAt
          · exact e5_contAt_comp hH_c (continuous_apply (1 : Fin 3)).continuousAt)
      have hφ_c : ContinuousAt (fun s : P × (Point × ℂ) => φ_NS s.1 (H_N s.1 s.2)) q :=
        e5_contAt_comp (continuousAt_fst.prodMk hH_c)
          (hφ_an (q.1, H_N q.1 q.2) ⟨hqW, hm.2.2.1⟩).continuousAt
      have harg_c : ContinuousAt (fun s : P × (Point × ℂ) =>
          (s.1, ((![H_N s.1 s.2 0, H_N s.1 s.2 1] : Fin 2 → ℂ), φ_NS s.1 (H_N s.1 s.2)))) q :=
        continuousAt_fst.prodMk (hlam_c.prodMk hφ_c)
      exact (e5_contAt_comp harg_c
        (ht_an (q.1, ((![H_N q.1 q.2 0, H_N q.1 q.2 1] : Fin 2 → ℂ), φ_NS q.1 (H_N q.1 q.2)))
          ⟨hqW, hm.2.2.2.1, hm.2.2.2.2⟩).continuousAt).norm)

private theorem e5_param_bound_ti
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W W₃ : Set P} {O_in U_S : Set (Fin 3 → ℂ)} {r δ'' : ℝ}
    {K_P : Set P} (hW₃_open : IsOpen W₃) (hKP : IsCompact K_P) (hKP_W₃ : K_P ⊆ W₃) (hW₃_W : W₃ ⊆ W)
    (hKxw_comp : IsCompact (e5_K_xw δ'')) (hKxw_ne : (e5_K_xw δ'').Nonempty)
    (H_N : P → Point × ℂ → Fin 3 → ℂ)
    (φ_NS : P → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (t_S : P → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (hH_K_mem : ∀ p ∈ W₃, ∀ q ∈ e5_K_xw δ'',
      q.1 ∈ ball (0 : Point) r ∧ q.2 ∈ ball (0 : ℂ) 2 ∧
      H_N p q ∈ O_in ∧
      (![H_N p q 0, H_N p q 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
      φ_NS p (H_N p q) ∈ U_S)
    (hH_an : AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H_N q.1 q.2)
      (W ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) 2)))
    (hφ_an : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ_NS q.1 q.2) (W ×ˢ O_in))
    (ht_an : AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => t_S q.1 q.2.1 q.2.2)
      (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_S)))
    (ht_ne : ∀ p ∈ W, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ z ∈ U_S, t_S p lam z ≠ 0) :
    ∃ (W_ti : Set P) (Cti : ℝ),
      IsOpen W_ti ∧ K_P ⊆ W_ti ∧ W_ti ⊆ W₃ ∧ 1 ≤ Cti ∧
      ∀ p ∈ W_ti, ∀ q ∈ e5_K_xw δ'' ×ˢ Icc (0 : ℝ) 1,
        ‖(t_S p ((q.2 : ℂ) • (![H_N p q.1 0, H_N p q.1 1] : Fin 2 → ℂ)) (φ_NS p (H_N p q.1)))⁻¹‖ ≤ Cti :=
  e5_param_compact_bound hW₃_open hKP hKP_W₃
    (hKxw_comp.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
    (hKxw_ne.prod ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩)
    (f := fun q : P × ((Point × ℂ) × ℝ) =>
      ‖(t_S q.1 ((q.2.2 : ℂ) • (![H_N q.1 q.2.1 0, H_N q.1 q.2.1 1] : Fin 2 → ℂ))
        (φ_NS q.1 (H_N q.1 q.2.1)))⁻¹‖)
    (fun q hq => by
      have hm := hH_K_mem q.1 (hKP_W₃ hq.1) q.2.1 hq.2.1
      have hqW : q.1 ∈ W := hW₃_W (hKP_W₃ hq.1)
      have hlam_s : (q.2.2 : ℂ) • (![H_N q.1 q.2.1 0, H_N q.1 q.2.1 1] : Fin 2 → ℂ) ∈
          ball (0 : Fin 2 → ℂ) (2 * r) := e5_smul_mem_ball hm.2.2.2.1 hq.2.2
      have hH_c : ContinuousAt (fun s : P × ((Point × ℂ) × ℝ) => H_N s.1 s.2.1) q :=
        e5_contAt_comp (continuousAt_fst.prodMk (continuous_fst.comp continuous_snd).continuousAt)
          (hH_an (q.1, q.2.1) ⟨hqW, hm.1, hm.2.1⟩).continuousAt
      have hlam0_c : ContinuousAt (fun s : P × ((Point × ℂ) × ℝ) =>
          (![H_N s.1 s.2.1 0, H_N s.1 s.2.1 1] : Fin 2 → ℂ)) q :=
        continuousAt_pi.mpr (fun i => by
          fin_cases i
          · exact e5_contAt_comp hH_c (continuous_apply (0 : Fin 3)).continuousAt
          · exact e5_contAt_comp hH_c (continuous_apply (1 : Fin 3)).continuousAt)
      have hlam_c : ContinuousAt (fun s : P × ((Point × ℂ) × ℝ) =>
          (s.2.2 : ℂ) • (![H_N s.1 s.2.1 0, H_N s.1 s.2.1 1] : Fin 2 → ℂ)) q :=
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousAt).smul hlam0_c
      have hφ_c : ContinuousAt (fun s : P × ((Point × ℂ) × ℝ) => φ_NS s.1 (H_N s.1 s.2.1)) q :=
        e5_contAt_comp (continuousAt_fst.prodMk hH_c)
          (hφ_an (q.1, H_N q.1 q.2.1) ⟨hqW, hm.2.2.1⟩).continuousAt
      have harg_c : ContinuousAt (fun s : P × ((Point × ℂ) × ℝ) =>
          (s.1, (((s.2.2 : ℂ) • (![H_N s.1 s.2.1 0, H_N s.1 s.2.1 1] : Fin 2 → ℂ)),
            φ_NS s.1 (H_N s.1 s.2.1)))) q :=
        continuousAt_fst.prodMk (hlam_c.prodMk hφ_c)
      have ht_c : ContinuousAt (fun s : P × ((Point × ℂ) × ℝ) =>
          t_S s.1 ((s.2.2 : ℂ) • (![H_N s.1 s.2.1 0, H_N s.1 s.2.1 1] : Fin 2 → ℂ))
            (φ_NS s.1 (H_N s.1 s.2.1))) q :=
        e5_contAt_comp harg_c
          (ht_an (q.1, ((q.2.2 : ℂ) • (![H_N q.1 q.2.1 0, H_N q.1 q.2.1 1] : Fin 2 → ℂ),
            φ_NS q.1 (H_N q.1 q.2.1))) ⟨hqW, hlam_s, hm.2.2.2.2⟩).continuousAt
      exact (ht_c.inv₀ (ht_ne q.1 hqW _ hlam_s _ hm.2.2.2.2)).norm)

private theorem e5_param_left_inverse_uniform
    (hFlat : T_e_5_filtration_flat)
    (hParam : T_e_5_param_core)
    (hStage3 : T_e_1_penrose_inverse)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W : Set P} {Λ : P → ℂ} {g : P → MetricField} {ρ : ℝ}
    {E : P → Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : P → Bool → Set (Fin 3 → ℂ)} {O : P → Bool → Bool → Set (Fin 3 → ℂ)}
    {U_in : Bool → Set (Fin 3 → ℂ)} {O_in : Set (Fin 3 → ℂ)}
    {φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : P → Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hFam : IsHoloShortLeafFamily W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    {K_P : Set P} (hKP : IsCompact K_P) (hKPsub : K_P ⊆ W) :
    ∃ (W₀ : Set P) (O_shrunk : Set (Fin 3 → ℂ)) (δ'' C_d C_b : ℝ),
      IsOpen W₀ ∧ K_P ⊆ W₀ ∧ W₀ ⊆ W ∧
      IsOpen O_shrunk ∧ O_shrunk ⊆ O_in ∧
      0 < δ'' ∧ δ'' < ε ∧ 0 < C_d ∧ 0 < C_b ∧
      (∀ a : Bool, e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ U_in a) ∧
      (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
        φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O_shrunk) ∧
      ∀ (b : P → (Fin 3 → ℂ) → ℂ),
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (W ×ˢ O_in) →
        let KPb : P → (Fin 3 → ℂ) → ℂ := fun p =>
          e1PenroseInverse (g p) (E p) (φ p) (Γ p)
            (e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p))
        let d : P → (Fin 3 → ℂ) → ℂ := fun p z => KPb p z - b p z
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => KPb q.1 q.2) (W₀ ×ˢ O_shrunk) ∧
        (∀ a : Bool, AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) =>
          e1CoboundaryCochain (g q.1) (E q.1) (H q.1) (Γ q.1) (d q.1) a q.2)
          (W₀ ×ˢ e1QuotientBox δ'' (11 / 10 : ℝ))) ∧
        (∀ p ∈ W₀, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
          φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
          KPb p z - b p z = e1QuotientLineTrans (g p) (E p) (φ p) (Γ p) z ^ 6 *
              e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) true (φ p false true z) -
            e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) false z) ∧
        (∀ M : ℝ, 0 ≤ M →
          (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) δ'',
            ∀ ζ : ℂ, (50 / 41 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 50 / 41 →
            ‖d p (H p false (x, ζ))‖ ≤ M) →
          ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
            ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_d * M) ∧
        (∀ M : ℝ, 0 ≤ M →
          (∀ p ∈ W₀, ∀ x ∈ closedBall (0 : Point) (ε / 2),
            ∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 →
            ‖b p (H p false (x, ζ))‖ ≤ M) →
          ∀ p ∈ W₀, ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
            ‖e1CoboundaryCochain (g p) (E p) (H p) (Γ p) (d p) a z‖ ≤ C_b * M) := by
  have hP := hParam.1 P W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ hFam
  obtain ⟨p₀, hp₀⟩ := hFam.2.1
  have hDatap₀ := (hFam.2.2.2.2.2.1 p₀ hp₀).2.2.1
  have hε_pos : 0 < ε := hDatap₀.2.1
  have hεr : ε < r := hDatap₀.2.2.1
  have h2rR0 : 2 * r < R₀ := hDatap₀.2.2.2.1
  obtain ⟨W₁, W₂, δ_O, ε_in, hW₁_open, _, hW₁_W, hW₂_open, hKP_W₂, hW₂_W₁, hW₂_ne,
    hδO_pos, hδO_ε4, _, hOshrunk_open, hOshrunk_Oin, hΓ_shrunk, hεin_pos, hεin_ε2, hH_shrunk⟩ :=
    e5_param_compact_shrink_domain hFam hKP hKPsub
  set O_shrunk : Set (Fin 3 → ℂ) := e1OverlapAnnulus δ_O (9 / 11 : ℝ) (11 / 9 : ℝ)
  have hW₂_W : W₂ ⊆ W := hW₂_W₁.trans hW₁_W
  obtain ⟨W₃, δ₃, C_d, hW₃_open, hKP_W₃, hW₃_W₂, hδ₃_pos, hδ₃_lt, hCd_pos, hbox₃_U, hBonus, hCore⟩ :=
    hP.2.2.2.2.2 W₂ O_shrunk ε_in (50 / 41 : ℝ)⁻¹ (50 / 41 : ℝ)
      hW₂_open hW₂_W hW₂_ne hεin_pos (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hH_shrunk K_P hKP hKP_W₂
  set δ'' : ℝ := min δ₃ δ_O
  have hδ''_pos : 0 < δ'' := lt_min hδ₃_pos hδO_pos
  have hδ''_δ₃ : δ'' ≤ δ₃ := min_le_left _ _
  have hδ''_δO : δ'' ≤ δ_O := min_le_right _ _
  have hδ''_εin : δ'' < ε_in := hδ''_δ₃.trans_lt hδ₃_lt
  have hδ''_ε : δ'' < ε := by linarith
  have hbox_U'' : ∀ a : Bool, e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ U_in a := fun a z hz =>
    hbox₃_U a ⟨hz.1.trans_le hδ''_δ₃, hz.2.1.trans_le hδ''_δ₃, hz.2.2⟩
  have hO_inc : ∀ p ∈ W₃, ∀ z ∈ O p false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
      φ p false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O_shrunk := by
    intro p hp z hzO hzV hφV
    have h56 := hBonus p hp z hzO
      ⟨hzV.1.trans_le hδ''_δ₃, hzV.2.1.trans_le hδ''_δ₃, hzV.2.2⟩
      ⟨hφV.1.trans_le hδ''_δ₃, hφV.2.1.trans_le hδ''_δ₃, hφV.2.2⟩
    exact ⟨hzV.1.trans_le hδ''_δO, hzV.2.1.trans_le hδ''_δO, by linarith, by linarith [hzV.2.2]⟩
  have hW₃_W : W₃ ⊆ W := hW₃_W₂.trans hW₂_W
  obtain ⟨W_g, Ct1, Cm, Ce, Cb, hWg_open, hKP_Wg, hWg_W₃,
    hCt1_ge1, hCm_ge1, hCe_ge1, hCb_ge1, hCt1_le, hCm_sum, hCe_sum, hCb_sum⟩ :=
    e5_param_left_inverse_bounds_geom hFam hKP hW₃_open hKP_W₃ hW₃_W
      (hP.1.1.1 false).2 hP.1.2.1 (hP.1.2.2 true)
  have hKann_comp : IsCompact (closedBall (0 : ℂ) (6 / 5 : ℝ) ∩ {w : ℂ | (5 / 6 : ℝ) ≤ ‖w‖}) :=
    (isCompact_closedBall (0 : ℂ) (6 / 5 : ℝ)).inter_right (isClosed_le continuous_const continuous_norm)
  have h1_Kann : (1 : ℂ) ∈ closedBall (0 : ℂ) (6 / 5 : ℝ) ∩ {w : ℂ | (5 / 6 : ℝ) ≤ ‖w‖} :=
    ⟨mem_closedBall_zero_iff.mpr (by rw [norm_one]; norm_num),
     show (5 / 6 : ℝ) ≤ ‖(1 : ℂ)‖ by rw [norm_one]; norm_num⟩
  have hKxw_comp : IsCompact (e5_K_xw δ'') := (isCompact_closedBall (0 : Point) δ'').prod hKann_comp
  have hKxw_ne : (e5_K_xw δ'').Nonempty := ⟨((0 : Point), (1 : ℂ)),
    mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact le_of_lt hδ''_pos), h1_Kann⟩
  have hH_K_mem : ∀ p ∈ W₃, ∀ q ∈ e5_K_xw δ'',
      q.1 ∈ ball (0 : Point) r ∧ q.2 ∈ ball (0 : ℂ) 2 ∧
      H p false q ∈ O_in ∧
      (![H p false q 0, H p false q 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
      φ p false true (H p false q) ∈ U_in true := by
    intro p hp q hq
    have hq1_in : q.1 ∈ ball (0 : Point) ε_in := closedBall_subset_ball hδ''_εin hq.1
    have hq1_r : q.1 ∈ ball (0 : Point) r := ball_subset_ball (by linarith) hq1_in
    have hq2_hi : ‖q.2‖ ≤ 6 / 5 := mem_closedBall_zero_iff.mp hq.2.1
    have hq2_lo : (5 / 6 : ℝ) ≤ ‖q.2‖ := hq.2.2
    have hq2_2 : q.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith)
    have hHO : H p false q ∈ O_shrunk :=
      (hH_shrunk p (hW₃_W₂ hp) q.1 hq1_in q.2
        (lt_of_lt_of_le (by norm_num : (50 / 41 : ℝ)⁻¹ < 5 / 6) hq2_lo)
        (lt_of_le_of_lt hq2_hi (by norm_num : (6 / 5 : ℝ) < 50 / 41))).1
    have hlam : (![H p false q 0, H p false q 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      have h := (hΓ_shrunk p (hW₂_W₁ (hW₃_W₂ hp)) (H p false q) hHO 1 (right_mem_Icc.mpr zero_le_one)).1
      simpa only [Complex.ofReal_one, one_smul] using h
    have hφU : φ p false true (H p false q) ∈ U_in true :=
      (hFam.2.2.2.2.2.1 p (hW₃_W hp)).2.2.2.2.2.1 (H p false q) (hOshrunk_Oin hHO)
    exact ⟨hq1_r, hq2_2, hOshrunk_Oin hHO, hlam, hφU⟩
  obtain ⟨W_tS, CtS, hWtS_open, hKP_WtS, _, hCtS_ge1, hCtS_le⟩ :=
    e5_param_bound_tS hW₃_open hKP hKP_W₃ hW₃_W hKxw_comp hKxw_ne
      (fun p q => H p false q) (fun p z => φ p false true z)
      (fun p lam z => e1ParallelFactor6 (g p) (E p) (Γ p) true lam z)
      hH_K_mem (hFam.2.2.2.2.2.2.2.2.2.2.2.1 false) hFam.2.2.2.2.2.2.2.2.2.2.1 (hP.1.1.1 true).2
  obtain ⟨W_ti, Cti, hWti_open, hKP_Wti, _, hCti_ge1, hCti_le⟩ :=
    e5_param_bound_ti hW₃_open hKP hKP_W₃ hW₃_W hKxw_comp hKxw_ne
      (fun p q => H p false q) (fun p z => φ p false true z)
      (fun p lam z => e1ParallelFactor6 (g p) (E p) (Γ p) true lam z)
      hH_K_mem (hFam.2.2.2.2.2.2.2.2.2.2.2.1 false) hFam.2.2.2.2.2.2.2.2.2.2.1 (hP.1.1.1 true).2
      (fun _ _ _ _ _ _ => pow_ne_zero 6 (Complex.exp_ne_zero _))
  set W₀ : Set P := W_g ∩ (W_tS ∩ W_ti)
  have hW₀_open : IsOpen W₀ := hWg_open.inter (hWtS_open.inter hWti_open)
  have hKP_W₀ : K_P ⊆ W₀ := fun p hp => ⟨hKP_Wg hp, hKP_WtS hp, hKP_Wti hp⟩
  have hW₀_W₃ : W₀ ⊆ W₃ := fun _ hp => hWg_W₃ hp.1
  have hW₀_W₂ : W₀ ⊆ W₂ := hW₀_W₃.trans hW₃_W₂
  have hW₀_W₁ : W₀ ⊆ W₁ := hW₀_W₂.trans hW₂_W₁
  have hW₀_W : W₀ ⊆ W := hW₀_W₁.trans hW₁_W
  -- Explicit uniform constants
  set C_split : ℝ := 2 * Cm * ((16 / ε) * Ce + 28 * Cb)
  set C_KP : ℝ := 5 * (11 / 9 : ℝ) ^ 5 * Ct1 +
    (11 / 9 : ℝ) ^ 6 * CtS * Cti * (2 * δ_O) * C_split * Ct1
  set C_b : ℝ := C_d * (C_KP + 1)
  have hCsplit_pos : 0 < C_split := by positivity
  have hCKP_pos : 0 < C_KP := by positivity
  have hCb_pos : 0 < C_b := by positivity
  have hbox_sub : e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ e1QuotientBox δ₃ (11 / 10 : ℝ) :=
    fun z hz => ⟨hz.1.trans_le hδ''_δ₃, hz.2.1.trans_le hδ''_δ₃, hz.2.2⟩
  refine ⟨W₀, O_shrunk, δ'', C_d, C_b, hW₀_open, hKP_W₀, hW₀_W, hOshrunk_open, hOshrunk_Oin,
    hδ''_pos, hδ''_ε, hCd_pos, hCb_pos, hbox_U'',
    fun p hp z hzO hzV hφV => hO_inc p (hW₀_W₃ hp) z hzO hzV hφV, ?_⟩
  intro b hb
  set ψ : P → Point → (Fin 4 → SpinIndex) → ℂ := fun p =>
    e1CurvedContour2Chart (g p) (E p) (H p) (Γ p) (b p)
  set KPb : P → (Fin 3 → ℂ) → ℂ := fun p => e1PenroseInverse (g p) (E p) (φ p) (Γ p) (ψ p)
  set d : P → (Fin 3 → ℂ) → ℂ := fun p z => KPb p z - b p z
  have hψ_res := hP.2.2.2.2.1 b hb
  have hψ_an := hψ_res.1
  have hsplit_an : ∀ A, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      e1SplitNorm (g q.1) (E q.1) (ψ q.1) true A q.2)
      (W ×ˢ (ball (0 : Point) (ε / 2) ×ˢ ball (0 : ℂ) 4)) :=
    hP.2.1 (ε / 2) ε ψ (by linarith) (by linarith) (by linarith [hFam.2.2.1]) hψ_an true
  have hKPb_an : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => KPb q.1 q.2) (W₁ ×ˢ O_shrunk) :=
    e5_param_KPb_analytic hIntFDeriv hOsgood hFam hW₁_open hW₁_W hδO_ε4
      hOshrunk_open hOshrunk_Oin hΓ_shrunk (hP.1.1.1 true).2 hψ_an hsplit_an
  have hd_an : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => d q.1 q.2) (W₂ ×ˢ O_shrunk) := fun q hq =>
    (hKPb_an q ⟨hW₂_W₁ hq.1, hq.2⟩).fun_sub (hb q ⟨hW₁_W (hW₂_W₁ hq.1), hOshrunk_Oin hq.2⟩)
  have hF_b_an := hP.2.2.2.1 W O_in ε (5 / 4 : ℝ)⁻¹ (5 / 4 : ℝ)
    Subset.rfl le_rfl (by norm_num) (fun p hp => (hFam.2.2.2.2.2.1 p hp).2.2.2.2.2.2) b hb
  have hF_KPb_an := hP.2.2.2.1 W₂ O_shrunk ε_in (50 / 41 : ℝ)⁻¹ (50 / 41 : ℝ)
    hW₂_W (by linarith) (by norm_num : (50 / 41 : ℝ) ≤ 2) hH_shrunk KPb
    (hKPb_an.mono (Set.prod_mono hW₂_W₁ Subset.rfl))
  have hF_d_an := hP.2.2.2.1 W₂ O_shrunk ε_in (50 / 41 : ℝ)⁻¹ (50 / 41 : ℝ)
    hW₂_W (by linarith) (by norm_num : (50 / 41 : ℝ) ≤ 2) hH_shrunk d hd_an
  have hPd_zero := e5_param_KPb_zero hFlat hStage3 hCircDiff hOsgood hFam hW₂_W
    hεin_pos hεin_ε2 hψ_res.2 hF_b_an hF_KPb_an hF_d_an
  have hC := hCore d hd_an hPd_zero
  refine ⟨hKPb_an.mono (Set.prod_mono hW₀_W₁ Subset.rfl),
    fun a => (hC.1 a).mono (Set.prod_mono hW₀_W₃ hbox_sub),
    fun p hp z hzO hzV hφV => hC.2.1 p (hW₀_W₃ hp) z hzO (hbox_sub hzV) (hbox_sub hφV),
    fun M hM hd_le p hp a z hzV =>
      hC.2.2 δ'' hδ''_pos hδ''_δ₃ M hM p (hW₀_W₃ hp)
        (fun x hx w hw1 hw2 => hd_le p hp x hx w
          (lt_of_lt_of_le (by norm_num : (50 / 41 : ℝ)⁻¹ < 5 / 6) hw1)
          (lt_of_le_of_lt hw2 (by norm_num : (6 / 5 : ℝ) < 50 / 41))) a z hzV,
    ?_⟩
  intro M hM hb_le p hp a z hzV
  -- Bound `ψ p` on `ball 0 (ε / 2)`
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hψ_bd : ∀ y ∈ ball (0 : Point) (ε / 2), ∀ B, ‖ψ p y B‖ ≤ Ct1 * M := by
    intro y hy B
    unfold ψ e1CurvedContour2Chart e1Spin4Contour
    rw [norm_mul, h2pi_norm]
    have hbound : ∀ ζ ∈ sphere (0 : ℂ) 1,
        ‖(∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
          e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p) (y, ζ)‖ ≤ Ct1 * M := by
      intro ζ hζ
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hpi_norm : ‖∏ i : Fin 4, e1AlphaPiLow false ζ (B i)‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one (fun i _ => ?_)
        generalize B i = bi; fin_cases bi
        · simp [e1AlphaPiLow]
        · simpa [e1AlphaPiLow] using h1
      rw [norm_mul, hpi_norm, one_mul]
      unfold e1QuotientPullback; rw [norm_mul]
      have ht := hCt1_le p hp.1 (y, ζ) ⟨ball_subset_closedBall hy, hζ⟩
      have hby := hb_le p hp y (ball_subset_closedBall hy) ζ (by rw [h1]; norm_num) (by rw [h1]; norm_num)
      exact mul_le_mul ht hby (norm_nonneg _) (by linarith)
    have hint := circleIntegral.norm_integral_le_of_norm_le_const zero_le_one hbound
    calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, 1), (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
            e1QuotientPullback (g p) (E p) (H p) (Γ p) (b p) (y, ζ)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (Ct1 * M)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = Ct1 * M := by
          rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  -- Bound `fderiv (ψ p · B)` on `closedBall 0 (ε / 4)`
  have hψ_fd : ∀ y ∈ closedBall (0 : Point) (ε / 4), ∀ B,
      ‖fderiv ℂ (fun x' => ψ p x' B) y‖ ≤ (16 / ε) * (Ct1 * M) := by
    intro y hy B
    have h1 := hFlat.2.2.2 (fun x' => ψ p x' B) (ε / 4) (ε / 2) (Ct1 * M)
      (by linarith) (by positivity)
      (fun x' hx' => e5_analyticAt_right (hψ_an B (p, x') ⟨hW₀_W hp, ball_subset_ball (by linarith) hx'⟩))
      (fun x' hx' => hψ_bd x' hx' B) y hy
    have heq : 4 / (ε / 2 - ε / 4) = 16 / ε := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
      field_simp; ring
    rwa [heq] at h1
  -- Bound `e1SplitNorm (g p) (E p) (ψ p) true A q` on `closedBall (ε/4) × closedBall 3`
  have hsplit_bd : ∀ q ∈ closedBall (0 : Point) (ε / 4) ×ˢ closedBall (0 : ℂ) 3, ∀ A : SpinIndex,
      ‖e1SplitNorm (g p) (E p) (ψ p) true A q‖ ≤ C_split * (Ct1 * M) := by
    intro q hq A
    have hq1_in : q.1 ∈ ball (0 : Point) (ε / 2) := closedBall_subset_ball (by linarith) hq.1
    have hq2_le : ‖q.2‖ ≤ 3 := mem_closedBall_zero_iff.mp hq.2
    have hCm_pt : ∀ C : SpinIndex, ‖(e1AlphaFreeMinor (E p) true q)⁻¹ C A‖ ≤ Cm := fun C => by
      have s1 := Finset.single_le_sum (f := fun A' => ‖(e1AlphaFreeMinor (E p) true q)⁻¹ C A'‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ A)
      have s2 := Finset.single_le_sum
        (f := fun C' => ∑ A' : SpinIndex, ‖(e1AlphaFreeMinor (E p) true q)⁻¹ C' A'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ C)
      exact (s1.trans s2).trans (hCm_sum p hp.1 q hq)
    have hCe_pt : ∀ C A' : SpinIndex, ‖e1FrameVec (E p) q.1 C A'‖ ≤ Ce := fun C A' => by
      have s1 := Finset.single_le_sum (f := fun A'' => ‖e1FrameVec (E p) q.1 C A''‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ A')
      have s2 := Finset.single_le_sum
        (f := fun C' => ∑ A'' : SpinIndex, ‖e1FrameVec (E p) q.1 C' A''‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ C)
      exact (s1.trans s2).trans (hCe_sum p hp.1 q.1 hq.1)
    have hCb_pt : ∀ C A' i j : SpinIndex,
        ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C A') i j‖ ≤ Cb := fun C A' i j => by
      have s1 := Finset.single_le_sum
        (f := fun j' => ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C A') i j'‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have s2 := Finset.single_le_sum
        (f := fun i' => ∑ j' : SpinIndex, ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C A') i' j'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
      have s3 := Finset.single_le_sum
        (f := fun A'' => ∑ i' : SpinIndex, ∑ j' : SpinIndex,
          ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C A'') i' j'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
        (Finset.mem_univ A')
      have s4 := Finset.single_le_sum
        (f := fun C' => ∑ A'' : SpinIndex, ∑ i' : SpinIndex, ∑ j' : SpinIndex,
          ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C' A'') i' j'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
        (Finset.mem_univ C)
      exact (s1.trans (s2.trans (s3.trans s4))).trans (hCb_sum p hp.1 q.1 hq.1)
    have hL_bd : ∀ C : SpinIndex,
        ‖e1SplitSouthL (g p) (E p) (ψ p) C q‖ ≤ ((16 / ε) * Ce + 28 * Cb) * (Ct1 * M) := by
      intro C
      have hcov_bd : ‖e1FrameCovDeriv (g p) (E p) (ψ p) q.1 C 1 (fun _ => 1)‖ ≤
          ((16 / ε) * Ce + 8 * Cb) * (Ct1 * M) := by
        unfold e1FrameCovDeriv
        have h1 : ‖fderiv ℂ (fun y => ψ p y (fun _ => 1)) q.1 (e1FrameVec (E p) q.1 C 1)‖ ≤
            (16 / ε) * Ce * (Ct1 * M) := by
          calc _ ≤ ‖fderiv ℂ (fun y => ψ p y (fun _ => 1)) q.1‖ * ‖e1FrameVec (E p) q.1 C 1‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ((16 / ε) * (Ct1 * M)) * Ce :=
                mul_le_mul (hψ_fd q.1 hq.1 _) (hCe_pt C 1) (norm_nonneg _) (by positivity)
            _ = (16 / ε) * Ce * (Ct1 * M) := by ring
        have h2 : ‖∑ k : Fin 4, ∑ C' : SpinIndex,
            e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 1) C' 1 *
              ψ p q.1 (Function.update (fun _ => 1) k C')‖ ≤ 8 * Cb * (Ct1 * M) := by
          calc _ ≤ ∑ k : Fin 4, ‖∑ C' : SpinIndex,
                e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 1) C' 1 *
                  ψ p q.1 (Function.update (fun _ => 1) k C')‖ := norm_sum_le _ _
            _ ≤ ∑ _k : Fin 4, (2 * (Cb * (Ct1 * M))) := by
                refine Finset.sum_le_sum (fun k _ => ?_)
                calc _ ≤ ∑ C' : SpinIndex, ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 1) C' 1 *
                      ψ p q.1 (Function.update (fun _ => 1) k C')‖ := norm_sum_le _ _
                  _ ≤ ∑ _C' : SpinIndex, (Cb * (Ct1 * M)) := by
                      refine Finset.sum_le_sum (fun C' _ => ?_)
                      rw [norm_mul]
                      exact mul_le_mul (hCb_pt C 1 C' 1) (hψ_bd q.1 hq1_in _) (norm_nonneg _) (by linarith)
                  _ = 2 * (Cb * (Ct1 * M)) := by simp
            _ = 8 * Cb * (Ct1 * M) := by simp; ring
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have hpsi4_bd : ‖e1FieldComp (ψ p) 4 q.1‖ ≤ Ct1 * M :=
        hψ_bd q.1 hq1_in (fun i : Fin 4 => if (i : ℕ) < (4 : ℕ) then 1 else 0)
      have ht1 : ‖(5 : ℂ) * e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 0) 0 1 *
          e1FieldComp (ψ p) 4 q.1‖ ≤ 5 * Cb * (Ct1 * M) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hm := mul_le_mul (hCb_pt C 0 0 1) hpsi4_bd (norm_nonneg _) (by linarith)
        calc 5 * ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 0) 0 1‖ *
              ‖e1FieldComp (ψ p) 4 q.1‖
            = 5 * (‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 0) 0 1‖ *
              ‖e1FieldComp (ψ p) 4 q.1‖) := by ring
          _ ≤ 5 * (Cb * (Ct1 * M)) := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = 5 * Cb * (Ct1 * M) := by ring
      have ht2 : ‖(5 : ℂ) * e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 1) 0 1 *
          e1FieldComp (ψ p) 4 q.1 * q.2‖ ≤ 15 * Cb * (Ct1 * M) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
        have hm1 := mul_le_mul (hCb_pt C 1 0 1) hpsi4_bd (norm_nonneg _) (by linarith)
        have h5 : 5 * ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 1) 0 1‖ *
            ‖e1FieldComp (ψ p) 4 q.1‖ ≤ 5 * (Cb * (Ct1 * M)) := by
          calc 5 * ‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 1) 0 1‖ *
                ‖e1FieldComp (ψ p) 4 q.1‖
              = 5 * (‖e1PrimedSpinConnDir (g p) (E p) q.1 (e1FrameVec (E p) q.1 C 1) 0 1‖ *
                ‖e1FieldComp (ψ p) 4 q.1‖) := by ring
            _ ≤ 5 * (Cb * (Ct1 * M)) := mul_le_mul_of_nonneg_left hm1 (by norm_num)
        exact (mul_le_mul h5 hq2_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
      unfold e1SplitSouthL
      exact (norm_sub_le _ _).trans
        ((add_le_add ((norm_add_le _ _).trans (add_le_add hcov_bd ht1)) ht2).trans_eq (by ring))
    unfold e1SplitNorm
    simp only [↓reduceIte]
    calc ‖∑ C : SpinIndex, (e1AlphaFreeMinor (E p) true q)⁻¹ C A * e1SplitSouthL (g p) (E p) (ψ p) C q‖
        ≤ ∑ C : SpinIndex, ‖(e1AlphaFreeMinor (E p) true q)⁻¹ C A * e1SplitSouthL (g p) (E p) (ψ p) C q‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _C : SpinIndex, (Cm * (((16 / ε) * Ce + 28 * Cb) * (Ct1 * M))) := by
          refine Finset.sum_le_sum (fun C _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hCm_pt C) (hL_bd C) (norm_nonneg _) (by linarith)
      _ = C_split * (Ct1 * M) := by simp [C_split]; ring
  -- Bound `‖d p (H p false (x, w))‖ ≤ (C_KP + 1) * M` for `x ∈ closedBall δ''`, `w ∈ K_ann`
  have hd_pt : ∀ x ∈ closedBall (0 : Point) δ'', ∀ w : ℂ, (5 / 6 : ℝ) ≤ ‖w‖ → ‖w‖ ≤ 6 / 5 →
      ‖d p (H p false (x, w))‖ ≤ (C_KP + 1) * M := by
    intro x hx w hw1 hw2
    have hxw : (x, w) ∈ e5_K_xw δ'' := ⟨hx, mem_closedBall_zero_iff.mpr hw2, hw1⟩
    set z₀ := H p false (x, w)
    have hz₀_O : z₀ ∈ O_shrunk :=
      (hH_shrunk p (hW₀_W₂ hp) x (closedBall_subset_ball hδ''_εin hx) w
        (lt_of_lt_of_le (by norm_num : (50 / 41 : ℝ)⁻¹ < 5 / 6) hw1)
        (lt_of_le_of_lt hw2 (by norm_num : (6 / 5 : ℝ) < 50 / 41))).1
    have hz2_inv : ‖(z₀ 2)⁻¹‖ ≤ 11 / 9 := by
      rw [norm_inv]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 11) (le_of_lt hz₀_O.2.2.1)).trans_eq
        (by norm_num)
    have hsec_in : (e1AlphaSection false z₀).1 ∈ ball (0 : Point) (ε / 2) := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by positivity)]
      intro idx; rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A'
      · change ‖z₀ 0‖ < ε / 2; linarith [hz₀_O.1]
      · change ‖(0 : ℂ)‖ < ε / 2; rw [norm_zero]; positivity
      · change ‖z₀ 1‖ < ε / 2; linarith [hz₀_O.2.1]
      · change ‖(0 : ℂ)‖ < ε / 2; rw [norm_zero]; positivity
    have hfive_le : ‖e1FiveTermLift (ψ p) (e1AlphaSection false z₀)‖ ≤
        5 * (11 / 9 : ℝ) ^ 5 * Ct1 * M := by
      unfold e1FiveTermLift
      calc ‖∑ j : Fin 5, e1FieldComp (ψ p) j (e1AlphaSection false z₀).1 * (z₀ 2) ^ (-((j : ℕ) : ℤ) - 1)‖
          ≤ ∑ j : Fin 5, ‖e1FieldComp (ψ p) j (e1AlphaSection false z₀).1 * (z₀ 2) ^ (-((j : ℕ) : ℤ) - 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin 5, (Ct1 * M) * (11 / 9 : ℝ) ^ 5 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [norm_mul]
            have hpow : ‖(z₀ 2) ^ (-((j : ℕ) : ℤ) - 1)‖ ≤ (11 / 9 : ℝ) ^ 5 := by
              have heq : (-((j : ℕ) : ℤ) - 1 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [heq, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, ← norm_inv]
              exact (pow_le_pow_left₀ (norm_nonneg _) hz2_inv _).trans
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 11 / 9) (Nat.succ_le_of_lt j.isLt))
            exact mul_le_mul (hψ_bd _ hsec_in _) hpow (norm_nonneg _) (by positivity)
        _ = 5 * (11 / 9 : ℝ) ^ 5 * Ct1 * M := by simp; ring
    have hu_le : ‖(z₀ 2) ^ (-6 : ℤ) *
        e1RadialPrimitive (g p) (E p) (Γ p) (ψ p) true ![z₀ 0, z₀ 1] (φ p false true z₀)‖ ≤
        (11 / 9 : ℝ) ^ 6 * CtS * Cti * (2 * δ_O) * C_split * Ct1 * M := by
      have hpow6 : ‖(z₀ 2) ^ (-6 : ℤ)‖ ≤ (11 / 9 : ℝ) ^ 6 := by
        rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, norm_inv, norm_pow,
          ← inv_pow, ← norm_inv]
        exact pow_le_pow_left₀ (norm_nonneg _) hz2_inv 6
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
          ‖(e1ParallelFactor6 (g p) (E p) (Γ p) true ((s : ℂ) • ![z₀ 0, z₀ 1]) (φ p false true z₀))⁻¹ *
            ((![z₀ 0, z₀ 1] : Fin 2 → ℂ) 0 *
              e1SplitNorm (g p) (E p) (ψ p) true 0 (Γ p true ((s : ℂ) • ![z₀ 0, z₀ 1]) (φ p false true z₀)) +
            (![z₀ 0, z₀ 1] : Fin 2 → ℂ) 1 *
              e1SplitNorm (g p) (E p) (ψ p) true 1 (Γ p true ((s : ℂ) • ![z₀ 0, z₀ 1]) (φ p false true z₀)))‖ ≤
          Cti * (2 * δ_O) * C_split * (Ct1 * M) := by
        intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hsIcc : s ∈ Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
        have hΓs := (hΓ_shrunk p (hW₀_W₁ hp) z₀ hz₀_O s hsIcc).2
        have hqK : Γ p true ((s : ℂ) • ![z₀ 0, z₀ 1]) (φ p false true z₀) ∈
            closedBall (0 : Point) (ε / 4) ×ˢ closedBall (0 : ℂ) 3 :=
          ⟨ball_subset_closedBall hΓs.1, ball_subset_closedBall hΓs.2⟩
        have hti := hCti_le p hp.2.2 ((x, w), s) ⟨hxw, hsIcc⟩
        have hsum : ‖(![z₀ 0, z₀ 1] : Fin 2 → ℂ) 0 *
              e1SplitNorm (g p) (E p) (ψ p) true 0 (Γ p true ((s : ℂ) • ![z₀ 0, z₀ 1]) (φ p false true z₀)) +
            (![z₀ 0, z₀ 1] : Fin 2 → ℂ) 1 *
              e1SplitNorm (g p) (E p) (ψ p) true 1 (Γ p true ((s : ℂ) • ![z₀ 0, z₀ 1]) (φ p false true z₀))‖ ≤
            (2 * δ_O) * (C_split * (Ct1 * M)) := by
          have h0 : ‖z₀ 0 * e1SplitNorm (g p) (E p) (ψ p) true 0
              (Γ p true ((s : ℂ) • ![z₀ 0, z₀ 1]) (φ p false true z₀))‖ ≤ δ_O * (C_split * (Ct1 * M)) := by
            rw [norm_mul]
            exact mul_le_mul (le_of_lt hz₀_O.1) (hsplit_bd _ hqK 0) (norm_nonneg _) (le_of_lt hδO_pos)
          have h1 : ‖z₀ 1 * e1SplitNorm (g p) (E p) (ψ p) true 1
              (Γ p true ((s : ℂ) • ![z₀ 0, z₀ 1]) (φ p false true z₀))‖ ≤ δ_O * (C_split * (Ct1 * M)) := by
            rw [norm_mul]
            exact mul_le_mul (le_of_lt hz₀_O.2.1) (hsplit_bd _ hqK 1) (norm_nonneg _) (le_of_lt hδO_pos)
          exact (norm_add_le _ _).trans ((add_le_add h0 h1).trans_eq (by ring))
        rw [norm_mul]
        exact (mul_le_mul hti hsum (norm_nonneg _) (by linarith)).trans_eq (by ring)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simp only [sub_zero, abs_one, mul_one] at hint
      have htS := hCtS_le p hp.2.1 (x, w) hxw
      unfold e1RadialPrimitive
      rw [norm_mul, norm_mul]
      have hm1 := mul_le_mul htS hint (norm_nonneg _) (by linarith)
      exact (mul_le_mul hpow6 hm1 (by positivity) (by positivity)).trans_eq (by ring)
    have hb_pt : ‖b p z₀‖ ≤ M :=
      hb_le p hp x (closedBall_subset_closedBall (by linarith) hx) w
        (lt_of_lt_of_le (by norm_num : (5 / 4 : ℝ)⁻¹ < 5 / 6) hw1)
        (lt_of_le_of_lt hw2 (by norm_num : (6 / 5 : ℝ) < 5 / 4))
    have hKPb_pt : ‖KPb p z₀‖ ≤ C_KP * M := by
      unfold KPb e1PenroseInverse
      exact (norm_sub_le _ _).trans ((add_le_add hfive_le hu_le).trans_eq (by simp only [C_KP]; ring))
    exact (norm_sub_le _ _).trans ((add_le_add hKPb_pt hb_pt).trans_eq (by ring))
  have hfin := hC.2.2 δ'' hδ''_pos hδ''_δ₃ ((C_KP + 1) * M) (by positivity) p (hW₀_W₃ hp) hd_pt a z hzV
  exact hfin.trans_eq (by simp only [C_b]; ring)

/-! ### Part 4: Final Stage 4c theorem -/

theorem S_e_5_filtration_families_v1
    (hFlat : T_e_5_filtration_flat)
    (hParam : T_e_5_param_core)
    (hStage3 : T_e_1_penrose_inverse)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood) :
    T_e_5_filtration_families := by
  refine ⟨hFlat.1, ?_, hParam.2, hFlat.2.1⟩
  intro P _ _ _ W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ hFam
  have hP := hParam.1 P W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ hFam
  refine ⟨hP.1.1, ?_, fun b hb => (hP.2.2.2.2.1 b hb).1,
    fun K_P hKP hKPsub => e5_param_coboundary_uniform hParam hFam hKP hKPsub,
    fun K_P hKP hKPsub =>
      e5_param_left_inverse_uniform hFlat hParam hStage3 hCircDiff hIntFDeriv hOsgood hFam hKP hKPsub⟩
  intro ρ' ψ hR₀ρ' hρ' _ hψ_an
  exact ⟨hP.2.1 R₀ ρ' ψ le_rfl hR₀ρ' hρ' hψ_an, hP.2.2.1 ρ' ψ hR₀ρ' hρ' hψ_an⟩

end ProjectiveTwistorEinsteinGerms.Cards
