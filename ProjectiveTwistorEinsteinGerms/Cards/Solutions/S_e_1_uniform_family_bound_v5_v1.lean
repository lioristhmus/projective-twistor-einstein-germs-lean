module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_uniform_family_bound_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_param_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Enlarge the parameter compact inside the family. The image of its product
with the retained overlap compact and the closed radial interval controls
the source radius and both parallel factors. Bound the frame, connection and
inverse minor on compact products, then apply the south splitting estimate
and the radial integral to each field separately.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set Metric Filter
open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix Topology

private theorem uniform_components {X Y ι : Type} [TopologicalSpace X]
    [NormedAddCommGroup Y] [Fintype ι] {K : Set X} (hK : IsCompact K)
    (f : X → ι → Y) (hf : ∀ i, ContinuousOn (fun x => f x i) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ i, ‖f x i‖ ≤ C := by
  have hc : ContinuousOn f K := continuousOn_pi.mpr hf
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max 1 b, one_pos.trans_le (le_max_left _ _),
    fun x hx i => (norm_le_pi_norm (f x) i).trans ((hb x hx).trans (le_max_right _ _))⟩

private theorem e5_frameVec_apply (E : Point → Matrix Index Index ℂ) (x : Point)
    (A A' : SpinIndex) (m : Index) :
    e1FrameVec E x A A' m = E x m (A, A') := by
  unfold e1FrameVec
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (A, A')]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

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

private theorem e1p_norm_fin2_le (lam : Fin 2 → ℂ) (i : Fin 2) : ‖lam i‖ ≤ ‖lam‖ :=
  norm_le_pi_norm lam i

private theorem e1p_alphaFree_norm_le (a : Bool) (x : Point) : ‖e1AlphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro A
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem e1p_alphaFree_section_opp (z : Fin 3 → ℂ) :
    e1AlphaFree true (e1AlphaSection false z).1 = ![z 0, z 1] := by
  funext A
  fin_cases A <;> simp [e1AlphaFree, e1AlphaU, e1AlphaSection, e1AlphaMkPoint]

private theorem e1p_smul_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} {v : E} (hv : v ∈ ball (0 : E) r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) • v ∈ ball (0 : E) r := by
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hle : s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
  linarith

/-- Only the south primitive occurs in evaluation on the north section.
The inverse minor converts the splitting to coordinate-normalized fields. -/
private theorem split_at (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (C_inv C_E C_B : ℝ) (hC_inv_nn : 0 ≤ C_inv) (hCe1 : 1 ≤ C_E) (hC_B_nn : 0 ≤ C_B)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (M₀ M₁ : ℝ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (p : Point × ℂ) (hz3 : ‖p.2‖ ≤ 3) (A : SpinIndex)
    (hinv_le : ∀ C, ‖(e1AlphaFreeMinor E true p)⁻¹ C A‖ ≤ C_inv)
    (hE_le : ∀ C A', ‖e1FrameVec E p.1 C A'‖ ≤ C_E)
    (hB_le : ∀ C A' i j, ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') i j‖ ≤ C_B)
    (hbd : ∀ B, ‖ψ p.1 B‖ ≤ M₀ ∧ (‖fderiv ℂ (fun y => ψ y B) p.1‖ ≤ M₁ ∨
      ∀ A A', ‖e1FrameCovDeriv g E ψ p.1 A A' B‖ ≤ M₁)) :
    ‖e1SplitNorm g E ψ true A p‖ ≤ 2 * C_inv * (C_E + 28 * C_B) * (M₀ + M₁) := by
  have hC_E_nn : 0 ≤ C_E := zero_le_one.trans hCe1
  have hcov_le : ∀ C A' B, ‖e1FrameCovDeriv g E ψ p.1 C A' B‖ ≤ C_E * M₁ + 8 * C_B * M₀ := by
    intro C A' B
    by_cases hd : ‖fderiv ℂ (fun y => ψ y B) p.1‖ ≤ M₁
    case neg =>
      exact ((hbd B).2.resolve_left hd C A').trans
        ((le_mul_of_one_le_left hM₁ hCe1).trans (le_add_of_nonneg_right (by positivity)))
    unfold e1FrameCovDeriv
    dsimp only
    have h1 : ‖fderiv ℂ (fun y => ψ y B) p.1 (e1FrameVec E p.1 C A')‖ ≤ C_E * M₁ := by
      calc ‖fderiv ℂ (fun y => ψ y B) p.1 (e1FrameVec E p.1 C A')‖
          ≤ ‖fderiv ℂ (fun y => ψ y B) p.1‖ * ‖e1FrameVec E p.1 C A'‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * C_E := mul_le_mul hd (hE_le C A') (norm_nonneg _) hM₁
        _ = C_E * M₁ := mul_comm _ _
    have h2 : ‖∑ k : Fin 4, ∑ C' : SpinIndex,
        e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') C' (B k) *
          ψ p.1 (Function.update B k C')‖ ≤ 8 * C_B * M₀ := by
      calc ‖∑ k : Fin 4, ∑ C' : SpinIndex,
            e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') C' (B k) *
              ψ p.1 (Function.update B k C')‖
          ≤ ∑ k : Fin 4, ‖∑ C' : SpinIndex,
              e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') C' (B k) *
                ψ p.1 (Function.update B k C')‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin 4, ∑ C' : SpinIndex,
              ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') C' (B k) *
                ψ p.1 (Function.update B k C')‖ :=
            Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _k : Fin 4, ∑ _C' : SpinIndex, C_B * M₀ := by
            refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun C' _ => ?_))
            rw [norm_mul]
            exact mul_le_mul (hB_le C A' C' (B k)) (hbd _).1 (norm_nonneg _) hC_B_nn
        _ = 8 * C_B * M₀ := by simp; ring
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hsplitL_le : ∀ C : SpinIndex,
      ‖e1SplitSouthL g E ψ C p‖ ≤ C_E * M₁ + 28 * C_B * M₀ := by
    intro C
    have h5 : ‖(5 : ℂ)‖ = 5 := by norm_num
    unfold e1SplitSouthL
    dsimp only
    have hd := hcov_le C 1 (fun _ => 1)
    have hb0 : ‖(5 : ℂ) * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 *
        e1FieldComp ψ 4 p.1‖ ≤ 5 * C_B * M₀ := by
      rw [norm_mul, norm_mul, h5]
      have h1 : ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1‖ *
          ‖e1FieldComp ψ 4 p.1‖ ≤ C_B * M₀ :=
        mul_le_mul (hB_le C 0 0 1) (hbd _).1 (norm_nonneg _) hC_B_nn
      linarith
    have hb1 : ‖(5 : ℂ) * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 *
        e1FieldComp ψ 4 p.1 * p.2‖ ≤ 15 * C_B * M₀ := by
      rw [norm_mul, norm_mul, norm_mul, h5]
      have h1 : ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1‖ *
          ‖e1FieldComp ψ 4 p.1‖ ≤ C_B * M₀ :=
        mul_le_mul (hB_le C 1 0 1) (hbd _).1 (norm_nonneg _) hC_B_nn
      have h2 : (5 * ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1‖ *
          ‖e1FieldComp ψ 4 p.1‖) * ‖p.2‖ ≤ (5 * (C_B * M₀)) * 3 :=
        mul_le_mul (by linarith) hz3 (norm_nonneg _) (by positivity)
      linarith
    calc ‖(e1FrameCovDeriv g E ψ p.1 C 1 (fun _ => 1) +
            5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ 4 p.1) -
          5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ 4 p.1 * p.2‖
        ≤ ‖e1FrameCovDeriv g E ψ p.1 C 1 (fun _ => 1) +
            5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ 4 p.1‖ +
          ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ 4 p.1 * p.2‖ :=
          norm_sub_le _ _
      _ ≤ (‖e1FrameCovDeriv g E ψ p.1 C 1 (fun _ => 1)‖ +
            ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ 4 p.1‖) +
          ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ 4 p.1 * p.2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ C_E * M₁ + 28 * C_B * M₀ := by linarith
  have hsum : ‖e1SplitNorm g E ψ true A p‖ ≤ 2 * C_inv * (C_E * M₁ + 28 * C_B * M₀) := by
    unfold e1SplitNorm
    calc ‖∑ C : SpinIndex, (e1AlphaFreeMinor E true p)⁻¹ C A *
            e1SplitSouthL g E ψ C p‖
        ≤ ∑ C : SpinIndex, ‖(e1AlphaFreeMinor E true p)⁻¹ C A *
            e1SplitSouthL g E ψ C p‖ := norm_sum_le _ _
      _ ≤ ∑ _C : SpinIndex, C_inv * (C_E * M₁ + 28 * C_B * M₀) := by
          refine Finset.sum_le_sum (fun C _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hinv_le C) (hsplitL_le C) (norm_nonneg _) hC_inv_nn
      _ = 2 * C_inv * (C_E * M₁ + 28 * C_B * M₀) := by simp; ring
  have hle1 : C_E * M₁ + 28 * C_B * M₀ ≤ (C_E + 28 * C_B) * (M₀ + M₁) := by
    have hnn1 : 0 ≤ C_E * M₀ := mul_nonneg hC_E_nn hM₀
    have hnn2 : 0 ≤ 28 * C_B * M₁ :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 28) hC_B_nn) hM₁
    linarith
  have hle2 : 2 * C_inv * (C_E * M₁ + 28 * C_B * M₀) ≤
      (2 * C_inv * (C_E + 28 * C_B)) * (M₀ + M₁) := by
    have := mul_le_mul_of_nonneg_left hle1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC_inv_nn)
    linarith
  exact hsum.trans hle2

private theorem uniform_split {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {W L : Set P} {g : P → MetricField} {E : P → Point → Matrix Index Index ℂ}
    {r₁ R₀ ρ : ℝ} (hL : IsCompact L) (hLW : L ⊆ W) (hr : r₁ < R₀) (hR : R₀ ≤ ρ)
    (hE : ∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ))
    (hB : ∀ m i j, AnalyticOnNhd ℂ (fun q : P × Point =>
      e1PrimedSpinConn (g q.1) (E q.1) q.2 m i j) (W ×ˢ ball (0 : Point) ρ))
    (hI : ∀ i j, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) =>
      (e1AlphaFreeMinor (E q.1) true q.2)⁻¹ i j)
      (W ×ˢ (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4))) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ L,
      ∀ (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (M₀ M₁ : ℝ), 0 ≤ M₀ → 0 ≤ M₁ →
        (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
          ‖ψ x B‖ ≤ M₀ ∧ (‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁ ∨
            ∀ A A', ‖e1FrameCovDeriv (g p) (E p) ψ x A A' B‖ ≤ M₁)) →
        ∀ q ∈ closedBall (0 : Point) r₁ ×ˢ closedBall (0 : ℂ) 3, ∀ A,
          ‖e1SplitNorm (g p) (E p) ψ true A q‖ ≤ C * (M₀ + M₁) := by
  have hX := isCompact_closedBall (0 : Point) r₁
  have hx : L ×ˢ closedBall (0 : Point) r₁ ⊆ W ×ˢ ball (0 : Point) ρ :=
    fun _ h => ⟨hLW h.1, closedBall_subset_ball (hr.trans_le hR) h.2⟩
  obtain ⟨Ci, hi, hCi⟩ := uniform_components
    (hL.prod (hX.prod (isCompact_closedBall (0 : ℂ) 3)))
    (fun q (i : SpinIndex × SpinIndex) => (e1AlphaFreeMinor (E q.1) true q.2)⁻¹ i.1 i.2)
    (fun i => (hI i.1 i.2).continuousOn.mono (fun _ h =>
      ⟨hLW h.1, closedBall_subset_ball hr h.2.1, closedBall_subset_ball (by norm_num) h.2.2⟩))
  obtain ⟨Ce, _, hCe⟩ := uniform_components (hL.prod hX)
    (fun q (i : SpinIndex × SpinIndex) => e1FrameVec (E q.1) q.2 i.1 i.2)
    (fun i q hq => by
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_pi.mpr
      intro m
      simp_rw [e5_frameVec_apply]
      exact (hE m (i.1, i.2) q (hx hq)).continuousAt)
  obtain ⟨Cb, hb, hCb⟩ := uniform_components (hL.prod hX)
    (fun q (i : (SpinIndex × SpinIndex) × SpinIndex × SpinIndex) =>
      e1PrimedSpinConnDir (g q.1) (E q.1) q.2 (e1FrameVec (E q.1) q.2 i.1.1 i.1.2) i.2.1 i.2.2)
    (fun i q hq => by
      apply ContinuousAt.continuousWithinAt
      unfold e1PrimedSpinConnDir
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, e5_frameVec_apply]
      exact e5_continuousAt_finsetSum _ (fun m _ =>
        (hE m i.1 q (hx hq)).continuousAt.mul (hB m i.2.1 i.2.2 q (hx hq)).continuousAt))
  refine ⟨2 * Ci * (max 1 Ce + 28 * Cb), by positivity, ?_⟩
  intro p hp ψ M₀ M₁ hM₀ hM₁ hbd q hq A
  exact split_at (g p) (E p) Ci (max 1 Ce) Cb hi.le (le_max_left _ _) hb.le ψ M₀ M₁ hM₀ hM₁ q
    (mem_closedBall_zero_iff.mp hq.2) A (fun C => hCi (p, q) ⟨hp, hq⟩ (C, A))
    (fun C D => (hCe (p, q.1) ⟨hp, hq.1⟩ (C, D)).trans (le_max_right _ _))
    (fun C D i j => hCb (p, q.1) ⟨hp, hq.1⟩ ((C, D), i, j)) (hbd q.1 hq.1)

private theorem radial_at (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (a : Bool) (q : (Fin 2 → ℂ) × (Fin 3 → ℂ))
    (Ct Cti C_k M₀ M₁ : ℝ) (hCt_pos : 0 < Ct) (hCti_pos : 0 < Cti)
    (hq_t : ‖e1ParallelFactor6 g E Γ a q.1 q.2‖ ≤ Ct)
    (hinv : ∀ s ∈ Icc (0 : ℝ) 1, ‖(e1ParallelFactor6 g E Γ a ((s : ℂ) • q.1) q.2)⁻¹‖ ≤ Cti)
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A,
      ‖e1SplitNorm g E ψ a A (Γ a ((s : ℂ) • q.1) q.2)‖ ≤ C_k * (M₀ + M₁)) :
    ‖e1RadialPrimitive g E Γ ψ a q.1 q.2‖ ≤ 2 * Ct * Cti * C_k * ‖q.1‖ * (M₀ + M₁) := by
  have hint_le : ‖∫ s in (0 : ℝ)..1,
      (e1ParallelFactor6 g E Γ a ((s : ℂ) • q.1) q.2)⁻¹ *
        (q.1 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • q.1) q.2) +
          q.1 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • q.1) q.2))‖ ≤
      Cti * (2 * ‖q.1‖ * (C_k * (M₀ + M₁))) := by
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖(e1ParallelFactor6 g E Γ a ((s : ℂ) • q.1) q.2)⁻¹ *
          (q.1 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • q.1) q.2) +
            q.1 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • q.1) q.2))‖ ≤
        Cti * (2 * ‖q.1‖ * (C_k * (M₀ + M₁))) := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
      have hti := hinv s hs'
      have hk0 := hk s hs' 0
      have hk1 := hk s hs' 1
      have hsum_le : ‖q.1 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • q.1) q.2) +
          q.1 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • q.1) q.2)‖ ≤
          2 * ‖q.1‖ * (C_k * (M₀ + M₁)) := by
        have h0 : ‖q.1 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • q.1) q.2)‖ ≤
            ‖q.1‖ * (C_k * (M₀ + M₁)) := by
          rw [norm_mul]
          exact mul_le_mul (e1p_norm_fin2_le q.1 0) hk0 (norm_nonneg _) (norm_nonneg _)
        have h1 : ‖q.1 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • q.1) q.2)‖ ≤
            ‖q.1‖ * (C_k * (M₀ + M₁)) := by
          rw [norm_mul]
          exact mul_le_mul (e1p_norm_fin2_le q.1 1) hk1 (norm_nonneg _) (norm_nonneg _)
        exact (norm_add_le _ _).trans (by linarith)
      rw [norm_mul]
      exact mul_le_mul hti hsum_le (norm_nonneg _) (le_of_lt hCti_pos)
    have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simpa only [sub_zero, abs_one, mul_one] using hres
  unfold e1RadialPrimitive
  rw [norm_mul]
  have hmul := mul_le_mul hq_t hint_le (norm_nonneg _) (le_of_lt hCt_pos)
  linarith

private theorem representative_at (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (z : Fin 3 → ℂ)
    (r r₁ C_u Cz M₀ M₁ : ℝ) (hCu_pos : 0 < C_u) (hCz_ge1 : 1 ≤ Cz)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hCz_z : ‖(z 2)⁻¹‖ ≤ Cz) (hlam_lt : ‖(![z 0, z 1] : Fin 2 → ℂ)‖ ≤ 2 * r)
    (hsec_in : (e1AlphaSection false z).1 ∈ closedBall (0 : Point) r₁)
    (hbd : ∀ x ∈ closedBall (0 : Point) r₁, ∀ B, ‖ψ x B‖ ≤ M₀)
    (hu1 : ‖e1RadialPrimitive g E Γ ψ true ![z 0, z 1] (φ false true z)‖ ≤
      C_u * ‖(![z 0, z 1] : Fin 2 → ℂ)‖ * (M₀ + M₁)) :
    ‖e1PenroseInverse g E φ Γ ψ z‖ ≤ (5 * Cz ^ 5 + C_u * (2 * r) * Cz ^ 6) * (M₀ + M₁) := by
  have hfive_le : ‖e1FiveTermLift ψ (e1AlphaSection false z)‖ ≤ 5 * Cz ^ 5 * M₀ := by
    unfold e1FiveTermLift
    calc ‖∑ j : Fin 5, e1FieldComp ψ j (e1AlphaSection false z).1 * (z 2) ^ (-((j : ℕ) : ℤ) - 1)‖
        ≤ ∑ j : Fin 5, ‖e1FieldComp ψ j (e1AlphaSection false z).1 * (z 2) ^ (-((j : ℕ) : ℤ) - 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin 5, M₀ * Cz ^ 5 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [norm_mul]
          have hpow : ‖(z 2) ^ (-((j : ℕ) : ℤ) - 1)‖ ≤ Cz ^ 5 := by
            have heq : (-((j : ℕ) : ℤ) - 1 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [heq, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, ← norm_inv]
            calc ‖(z 2)⁻¹‖ ^ ((j : ℕ) + 1) ≤ Cz ^ ((j : ℕ) + 1) :=
                  pow_le_pow_left₀ (norm_nonneg _) hCz_z _
              _ ≤ Cz ^ 5 := pow_le_pow_right₀ hCz_ge1 (Nat.succ_le_of_lt j.isLt)
          exact mul_le_mul (hbd _ hsec_in _) hpow (norm_nonneg _) hM₀
      _ = 5 * Cz ^ 5 * M₀ := by simp; ring
  have hu_le : ‖(z 2) ^ (-6 : ℤ) * e1RadialPrimitive g E Γ ψ true ![z 0, z 1] (φ false true z)‖ ≤
      C_u * (2 * r) * Cz ^ 6 * (M₀ + M₁) := by
    have hpow6 : ‖(z 2) ^ (-6 : ℤ)‖ ≤ Cz ^ 6 := by
      rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, norm_inv, norm_pow,
        ← inv_pow, ← norm_inv]
      exact pow_le_pow_left₀ (norm_nonneg _) hCz_z 6
    rw [norm_mul]
    have h1 : ‖e1RadialPrimitive g E Γ ψ true ![z 0, z 1] (φ false true z)‖ ≤
        C_u * (2 * r) * (M₀ + M₁) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_lt (le_of_lt hCu_pos))
        (add_nonneg hM₀ hM₁)
      exact hu1.trans hm
    have h2 := mul_le_mul hpow6 h1 (norm_nonneg _) (by positivity)
    linarith
  unfold e1PenroseInverse
  have hnn : 0 ≤ 5 * Cz ^ 5 * M₁ := by positivity
  exact (norm_sub_le _ _).trans (by linarith)

private theorem radius_for_paths {X : Type} [TopologicalSpace X] {D : Set X}
    (hD : IsCompact D) (f : X → Point) (hc : ContinuousOn f D) {r R₀ : ℝ}
    (hr : r < R₀) (hf : ∀ q ∈ D, f q ∈ ball (0 : Point) R₀) :
    ∃ r₁ : ℝ, r ≤ r₁ ∧ r₁ < R₀ ∧ ∀ q ∈ D, f q ∈ closedBall (0 : Point) r₁ := by
  by_cases h : D.Nonempty
  · obtain ⟨u, hu, hmax⟩ := hD.exists_isMaxOn h hc.norm
    exact ⟨max r ‖f u‖, le_max_left _ _, max_lt hr (mem_ball_zero_iff.mp (hf u hu)),
      fun _ hq => mem_closedBall_zero_iff.mpr ((hmax hq).trans (le_max_right _ _))⟩
  · exact ⟨r, le_rfl, hr, fun q hq => (h ⟨q, hq⟩).elim⟩

theorem S_e_1_uniform_family_bound_v5_v1
    (hParam : T_e_5_param_core) (hStage3 : T_e_1_penrose_inverse) :
    T_e_1_uniform_family_bound_v5 := by
  intro P _ _ _ W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ hFam K hK hKW Z hZ hZO
  let : ProperSpace P := FiniteDimensional.proper ℂ P
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hFam.1 hKW
  have hP := hParam.1 P W Λ g ρ E R₀ r ε U O U_in O_in φ H Γ hFam
  have hF := hFam.2.2.2.2.2.1
  obtain ⟨p₀, hp₀⟩ := hFam.2.1
  have hBase := (hF p₀ hp₀).2.2.1
  have hr : 0 < r := hBase.2.1.trans hBase.2.2.1
  have hrR : r < R₀ := by linarith [hBase.2.2.2.1]
  have hOver : Z ⊆ O p₀ false true := hZO.trans (hF p₀ hp₀).2.2.2.2.1
  have hsection : ∀ z ∈ Z, (e1AlphaSection false z).1 ∈ ball (0 : Point) r :=
    fun z hz => ((hBase.2.2.2.2.2.1 false).2.2.1 z
      ((hBase.2.2.2.2.1.2.1 false true).2 (hOver hz))).2.1
  have hlam : ∀ z ∈ Z, (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    intro z hz
    rw [mem_ball_zero_iff, ← e1p_alphaFree_section_opp]
    exact (e1p_alphaFree_norm_le true _).trans_lt
      ((mem_ball_zero_iff.mp (hsection z hz)).trans (by linarith))
  have hinv_cont : ContinuousOn (fun z : Fin 3 → ℂ => (z 2)⁻¹) Z := fun z hz =>
    ((continuous_apply (2 : Fin 3)).continuousAt.inv₀
      (hBase.2.2.2.2.2.2.1 false z (hOver hz)).1).continuousWithinAt
  obtain ⟨Cz₀, hCz⟩ := hZ.exists_bound_of_continuousOn hinv_cont
  let Cz := max 1 Cz₀
  have hCz1 : 1 ≤ Cz := le_max_left _ _
  -- The full closed segment, including its endpoint, enters both frame estimates.
  let D := (L ×ˢ Z) ×ˢ Icc (0 : ℝ) 1
  have hD : IsCompact D := (hL.prod hZ).prod isCompact_Icc
  let F : (P × (Fin 3 → ℂ)) × ℝ → P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) :=
    fun q => (q.1.1, (q.2 : ℂ) • (![q.1.2 0, q.1.2 1] : Fin 2 → ℂ), φ q.1.1 false true q.1.2)
  have hFc : ContinuousOn F D := by
    have hc : Continuous (fun z : Fin 3 → ℂ => (![z 0, z 1] : Fin 2 → ℂ)) :=
      continuous_pi (fun i => by fin_cases i <;> exact continuous_apply _)
    have hφ : ContinuousOn (fun q : P × (Fin 3 → ℂ) => φ q.1 false true q.2) (L ×ˢ Z) :=
      hFam.2.2.2.2.2.2.2.2.2.2.1.continuousOn.mono (Set.prod_mono hLW hZO)
    exact (continuous_fst.comp continuous_fst).continuousOn.prodMk
      (((Complex.continuous_ofReal.comp continuous_snd).smul
        (hc.comp (continuous_snd.comp continuous_fst))).continuousOn.prodMk
        (hφ.comp continuous_fst.continuousOn (fun _ h => h.1)))
  have hFs : MapsTo F D (W ×ˢ (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_in true)) := by
    intro q hq
    have hp := hLW hq.1.1
    exact ⟨hp, e1p_smul_mem_ball (hlam q.1.2 hq.1.2) hq.2,
      (hF q.1.1 hp).2.2.2.2.2.1 q.1.2 (hZO hq.1.2)⟩
  let G := fun q : (P × (Fin 3 → ℂ)) × ℝ => Γ (F q).1 true (F q).2.1 (F q).2.2
  have hGc : ContinuousOn G D :=
    (hFam.2.2.2.2.2.2.2.2.2.2.2.2 true).continuousOn.comp hFc hFs
  have hGs : ∀ q ∈ D, (G q).1 ∈ ball (0 : Point) R₀ ∧ (G q).2 ∈ ball (0 : ℂ) 2 := by
    intro q hq
    have hm := hFs hq
    have hdata := hF (F q).1 hm.1
    have h := (hdata.2.2.1.2.2.2.2.2.1 true).2.2.2.1 (F q).2.2
      (hdata.2.2.2.1 true hm.2.2) (F q).2.1 hm.2.1
    exact ⟨h.1, h.2.1⟩
  obtain ⟨r₁, hrr₁, hr₁R, hpath⟩ := radius_for_paths hD (fun q => (G q).1) hGc.fst
    hrR (fun q hq => (hGs q hq).1)
  let T := fun q : (P × (Fin 3 → ℂ)) × ℝ =>
    e1ParallelFactor6 (g (F q).1) (E (F q).1) (Γ (F q).1) true (F q).2.1 (F q).2.2
  have hTc : ContinuousOn T D := (hP.1.1.1 true).2.continuousOn.comp hFc hFs
  have hTi : ContinuousOn (fun q => (T q)⁻¹) D :=
    hTc.inv₀ (fun _ _ => pow_ne_zero 6 (Complex.exp_ne_zero _))
  obtain ⟨t, ht⟩ := hD.exists_bound_of_continuousOn hTc
  obtain ⟨ti, hti⟩ := hD.exists_bound_of_continuousOn hTi
  obtain ⟨Ck, hCk, hk⟩ := uniform_split (g := g) (E := E) hL hLW hr₁R hFam.2.2.1
    hFam.2.2.2.2.2.2.2.2.2.1 hP.1.2.1 (hP.1.2.2 true)
  let Cu := 2 * max 1 t * max 1 ti * Ck
  have hCu : 0 < Cu := by unfold Cu; positivity
  refine ⟨interior L, r₁, 5 * Cz ^ 5 + Cu * (2 * r) * Cz ^ 6, isOpen_interior, hKL,
    interior_subset.trans hLW, hr.trans_le hrr₁, hr₁R, by positivity, ?_⟩
  intro p hp ρ' ψ hlo hhi hψ
  have hpL : p ∈ L := interior_subset hp
  have hb := hF p (hLW hpL)
  have hright := (hStage3 (Λ p) (g p) ρ (E p) R₀ r ε (U p) (O p) (φ p) (H p) (Γ p)
    hb.1 hb.2.1 hFam.2.2.1 hb.2.2.1).2.2.1.2.1 ρ' ψ hlo hhi hψ
  refine ⟨hright.1, hright.2.2, ?_⟩
  intro M₀ M₁ hM₀ hM₁ hbd z hz
  refine representative_at (g p) (E p) (φ p) (Γ p) ψ z r r₁ Cu Cz M₀ M₁ hCu hCz1 hM₀ hM₁
    ((hCz z hz).trans (le_max_right _ _)) (mem_ball_zero_iff.mp (hlam z hz)).le
    (closedBall_subset_closedBall hrr₁ (ball_subset_closedBall (hsection z hz)))
    (fun x hx B => (hbd x hx B).1) ?_
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((p, z), s) ∈ D := fun _ hs => ⟨⟨hpL, hz⟩, hs⟩
  refine radial_at (g p) (E p) (Γ p) ψ true (![z 0, z 1], φ p false true z)
    (max 1 t) (max 1 ti) Ck M₀ M₁ (by positivity) (by positivity) ?_ ?_ ?_
  · have hend := (ht ((p, z), 1) (hseg 1 (right_mem_Icc.mpr zero_le_one))).trans (le_max_right 1 t)
    simpa only [T, F, Complex.ofReal_one, one_smul] using hend
  · exact fun s hs => (hti ((p, z), s) (hseg s hs)).trans (le_max_right _ _)
  · intro s hs
    have hq := hseg s hs
    exact hk p hpL ψ M₀ M₁ hM₀ hM₁ hbd (G ((p, z), s))
      ⟨hpath _ hq, ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)
        (hGs _ hq).2)⟩

end ProjectiveTwistorEinsteinGerms.Cards
