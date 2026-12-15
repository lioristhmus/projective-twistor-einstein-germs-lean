module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_buffered_parallel_transition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_short_leaf_e2_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix
private theorem slb_norm_le_l2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i

private theorem slb_alphaFree_norm_le (a : Bool) (x : Point) :
    ‖alphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  cases a <;> dsimp only [alphaFree, alphaU, alphaV] <;> exact norm_le_pi_norm x _

private theorem slb_diffAt_pow6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    DifferentiableAt ℂ (fun y => f y ^ 6) x := by
  have h2 := hf.mul hf
  have h4 := h2.mul h2
  have h6 := h4.mul h2
  refine h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  change f y ^ 6 = (f y * f y * (f y * f y)) * (f y * f y)
  ring

private theorem buffered_bundle_and_cocycle
    (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (htF_base : ∀ a, ∀ z ∈ U_q a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamQ : IsHoloLineBundle U_q O_q φ_q lam_q)
    (hLamQ_sl : ∀ a, ∀ z ∈ O_q a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ_q a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam_q a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ_q a lam₀ z).1) (φ_q a (!a) z) /
          (tFactor a lam₀ z * (Γ_q a lam₀ z).2))
    (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ))
    (hU'_def : ∀ a, U' a = {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2})
    (hO'_def : ∀ a b, O' a b = {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b})
    (hAtlas' : IsHoloAtlas 3 U' O' φ_q)
    (htF_eq_par1 : ∀ a, ∀ z ∈ U' a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) r,
      tFactor a lam₀ z = e1ParallelFactor1 h E_q Γ_q a lam₀ z)
    (hLamZ_an : AnalyticOnNhd ℂ (e1QuotientLineTrans h E_q φ_q Γ_q) (O' false true))
    (hLamZ_ne : ∀ z ∈ O' false true, e1QuotientLineTrans h E_q φ_q Γ_q z ≠ 0) :
    (∀ a b, ∀ z ∈ O' a b, lam_q a b z = e1TwoChartBundleTrans h E_q φ_q Γ_q a b z) ∧
    (∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O' false true) →
      (∀ i j, DifferentiableOn ℂ (e1TwoChartCocycle h E_q φ_q Γ_q b i j) (O' i j)) ∧
      (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
        e1TwoChartCocycle h E_q φ_q Γ_q b i l z =
          e1TwoChartCocycle h E_q φ_q Γ_q b i j z +
            lam_q i j z ^ 6 * e1TwoChartCocycle h E_q φ_q Γ_q b j l (φ_q i j z))) := by
  have hr_pos : 0 < r := hSLQ.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  have hΓSpec := hSLQ.2.2.2.2.2.2.2.1
  have hU'_mem : ∀ {a z}, z ∈ U' a →
      z ∈ U_q a ∧ ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2 :=
    fun {a z} hz => by rwa [hU'_def a] at hz
  have hO'_mem : ∀ {a b z}, z ∈ O' a b → z ∈ O_q a b ∧ z ∈ U' a ∧ φ_q a b z ∈ U' b :=
    fun {a b z} hz => by rwa [hO'_def a b] at hz
  have hLam_eq_trans : ∀ a b, ∀ z ∈ O' a b,
      lam_q a b z = e1TwoChartBundleTrans h E_q φ_q Γ_q a b z := by
    have hFT : ∀ z ∈ O' false true, lam_q false true z = e1QuotientLineTrans h E_q φ_q Γ_q z := by
      intro z hz
      obtain ⟨hzO, hzU', hφU'⟩ := hO'_mem hz
      obtain ⟨hzU, hz_l2⟩ := hU'_mem hzU'
      have hsec_l2 : ‖(WithLp.toLp 2 (Γ_q false 0 z).1 : EuclideanSpace ℂ Index)‖ < r := by
        rw [((hΓSpec false).2.1 z hzU).1]; linarith
      have hsl := hLamQ_sl false z hzO 0 (mem_ball_self (by linarith)) hsec_l2
      rw [Bool.not_false, ((hΓSpec false).2.1 z hzU).1, (htF_base false z hzU).1, one_mul] at hsl
      have hfree_eq : alphaFree true (alphaSection false z).1 = ![z 0, z 1] := by
        ext A; fin_cases A <;> simp [alphaFree, alphaU, alphaSection, alphaMkPoint]
      have hfree_ball : ![z 0, z 1] ∈ ball (0 : Fin 2 → ℂ) r := by
        rw [mem_ball_zero_iff, ← hfree_eq]
        have h1 := slb_alphaFree_norm_le true (alphaSection false z).1
        have h2 := slb_norm_le_l2 (alphaSection false z).1
        linarith
      rw [hfree_eq, htF_eq_par1 true (φ_q false true z) hφU' ![z 0, z 1] hfree_ball] at hsl
      change lam_q false true z = (z 2)⁻¹ * e1ParallelFactor1 h E_q Γ_q true ![z 0, z 1] (φ_q false true z)
      have hsec2 : (alphaSection false z).2 = z 2 := rfl
      rw [hsl, hsec2, div_eq_inv_mul]
    intro a b z hz
    obtain ⟨hzO, hzU', _⟩ := hO'_mem hz
    cases a <;> cases b
    · simp only [e1TwoChartBundleTrans, ↓reduceIte]; exact hLamQ.2.1 false z (hU'_mem hzU').1
    · simp only [e1TwoChartBundleTrans, Bool.false_eq_true, ↓reduceIte]; exact hFT z hz
    · simp only [e1TwoChartBundleTrans, Bool.true_eq_false, ↓reduceIte]
      have hφ_mem := hAtlas'.2.2.2.2.1 true false hz
      have hcoc := hLamQ.2.2 true false true z hzO (hO'_mem hφ_mem).1
      rw [hLamQ.2.1 true z (hU'_mem hzU').1, hFT _ hφ_mem] at hcoc
      exact eq_inv_of_mul_eq_one_right hcoc
    · simp only [e1TwoChartBundleTrans, ↓reduceIte]; exact hLamQ.2.1 true z (hU'_mem hzU').1
  have hCoc_hol_law : ∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O' false true) →
      (∀ i j, DifferentiableOn ℂ (e1TwoChartCocycle h E_q φ_q Γ_q b i j) (O' i j)) ∧
      (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
        e1TwoChartCocycle h E_q φ_q Γ_q b i l z =
          e1TwoChartCocycle h E_q φ_q Γ_q b i j z +
            lam_q i j z ^ 6 * e1TwoChartCocycle h E_q φ_q Γ_q b j l (φ_q i j z)) := by
    intro b hb
    constructor
    · intro i j
      cases i <;> cases j
      · have heq : e1TwoChartCocycle h E_q φ_q Γ_q b false false = fun _ => (0 : ℂ) :=
          funext fun z => by simp [e1TwoChartCocycle]
        rw [heq]; exact differentiableOn_const (0 : ℂ)
      · have heq : e1TwoChartCocycle h E_q φ_q Γ_q b false true = b :=
          funext fun z => by simp [e1TwoChartCocycle]
        rw [heq]; exact hb
      · have heq : e1TwoChartCocycle h E_q φ_q Γ_q b true false =
            fun w => -(e1QuotientLineTrans h E_q φ_q Γ_q (φ_q true false w) ^ 6)⁻¹ *
              b (φ_q true false w) :=
          funext fun z => by simp [e1TwoChartCocycle]
        rw [heq]
        intro z hz
        have hφ_mem := hAtlas'.2.2.2.2.1 true false hz
        have hφ_diff : DifferentiableAt ℂ (φ_q true false) z :=
          (hAtlas'.2.2.2.1 true false).differentiableAt ((hAtlas'.2.1 true false).1.mem_nhds hz)
        have hlam_diff := (hLamZ_an (φ_q true false z) hφ_mem).differentiableAt
        have hlam_ne := hLamZ_ne (φ_q true false z) hφ_mem
        have hb_diff := hb.differentiableAt ((hAtlas'.2.1 false true).1.mem_nhds hφ_mem)
        have htot : DifferentiableAt ℂ
            (fun w => -(e1QuotientLineTrans h E_q φ_q Γ_q (φ_q true false w) ^ 6)⁻¹ *
              b (φ_q true false w)) z :=
          ((slb_diffAt_pow6 (hlam_diff.comp z hφ_diff)).inv (pow_ne_zero 6 hlam_ne)).neg.mul
            (hb_diff.comp z hφ_diff)
        exact htot.differentiableWithinAt
      · have heq : e1TwoChartCocycle h E_q φ_q Γ_q b true true = fun _ => (0 : ℂ) :=
          funext fun z => by simp [e1TwoChartCocycle]
        rw [heq]; exact differentiableOn_const (0 : ℂ)
    · intro i j l z hij hjl
      rw [hLam_eq_trans i j z hij]
      cases i <;> cases j <;> cases l
      · simp [e1TwoChartCocycle, e1TwoChartBundleTrans]
      · have hφ : φ_q false false z = z := (hAtlas'.2.2.1 false).2 z (hO'_mem hij).2.1
        simp [e1TwoChartCocycle, e1TwoChartBundleTrans, hφ]
      · have hφ_inv : φ_q true false (φ_q false true z) = z := hAtlas'.2.2.2.2.2.1 false true z hij
        have hne : e1QuotientLineTrans h E_q φ_q Γ_q z ≠ 0 := hLamZ_ne z hij
        simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, hφ_inv]
        field_simp [hne]; ring
      · simp [e1TwoChartCocycle, e1TwoChartBundleTrans]
      · simp [e1TwoChartCocycle, e1TwoChartBundleTrans]
      · simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, Bool.true_eq_false, Bool.false_eq_true,
          ↓reduceIte, inv_pow]
        ring
      · have hφ : φ_q true true z = z := (hAtlas'.2.2.1 true).2 z (hO'_mem hij).2.1
        simp [e1TwoChartCocycle, e1TwoChartBundleTrans, hφ]
      · simp [e1TwoChartCocycle, e1TwoChartBundleTrans]
  exact ⟨hLam_eq_trans, hCoc_hol_law⟩

private theorem scale_section (a : Bool) (w : ℂ) (z : Fin 3 → ℂ) :
    (alphaSection a (w • z)).1 = w • (alphaSection a z).1 := by
  funext i
  rcases i with ⟨i,j⟩
  cases a <;> fin_cases i <;> fin_cases j <;> simp [alphaSection, alphaMkPoint]

/-- The smaller transverse domain is balanced. The graph at zero time
gives a witness to membership after multiplication by every scalar of
norm at most one. Continue the factor equality from the central germ. -/
theorem S_7_2_buffered_parallel_transition_v1_v1
    (hBridge : T_7_2_short_leaf_e2_bridge) (hPenrose : T_e_1_penrose_inverse) :
    T_7_2_buffered_parallel_transition_v1 := by
  intro Λ h ρ E_q R₀ r M ε U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
    hhNorm hEqRad hNeg hR₀ hR₀ρ hFlat hSLQ htF_diff htF_base hLamQ hLamQ_sl hτQ_desc hU hΓ
  let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
  let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
  intro _ _ hE2
  have hr := hSLQ.1
  have hAtlasQ := hSLQ.2.2.1
  have hAtlas' : IsHoloAtlas 3 U' O' φ_q := hE2.2.2.2.2.1
  have hFlow := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBal : ∀ a, ∀ z ∈ U' a, ∀ w : ℂ, ‖w‖ ≤ 1 → w • z ∈ U' a := by
    intro a z hz w hw
    have hzB : z ∈ e2BufferedUV1 r M Γ_q a := by rw [← hU]; exact hz.1
    have hwz : ∀ i, ‖(w • z) i‖ ≤ ‖z i‖ := by
      intro i
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hw
    have hs : ‖(WithLp.toLp 2 (alphaSection a (w • z)).1 : EuclideanSpace ℂ Index)‖ < r / 2 := by
      rw [scale_section]
      change ‖w • (WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2
      rw [norm_smul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hw) hz.2
    have hs' : ‖(WithLp.toLp 2 (alphaSection a (w • z)).1 : EuclideanSpace ℂ Index)‖ < r :=
      hs.trans (half_lt_self hr)
    have h2 := (hwz 2).trans_lt hzB.2.2.1
    refine ⟨?_,hs⟩
    rw [hU]
    refine ⟨(hwz 0).trans_lt hzB.1, (hwz 1).trans_lt hzB.2.1, h2, 0,
      mem_ball_self (by linarith), ?_⟩
    have hA : alphaSection a (w • z) ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2 := by
      refine ⟨mem_ball_zero_iff.mpr ((slb_norm_le_l2 _).trans_lt hs'), mem_ball_zero_iff.mpr ?_⟩
      have he : (alphaSection a (w • z)).2 = (w • z) 2 := by cases a <;> rfl
      rw [he]; linarith
    rw [hΓ, (hFlow a).2.1 _ hA]
    exact hs'
  obtain ⟨V, _, _, hV, _, _, hE2V, htloc, _⟩ :=
    hBridge Λ h ρ E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
      hhNorm hEqRad hNeg hR₀ hR₀ρ hFlat hSLQ htF_diff htF_base hLamQ hLamQ_sl hτQ_desc
  have hP := hPenrose Λ h ρ E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q hhNorm hEqRad hR₀ρ hE2
  have htF_eq_par1 : ∀ a, ∀ z ∈ U' a, ∀ y ∈ ball (0 : Fin 2 → ℂ) r,
      tFactor a y z = e1ParallelFactor1 h E_q Γ_q a y z := by
    intro a z hz y hy
    let D := {w : ℂ | w • z ∈ U' a}
    have hD : IsOpen D := (hAtlas'.1 a).preimage (continuous_id.smul continuous_const)
    have hSD : closedBall (0 : ℂ) 1 ⊆ D := fun w hw =>
      hBal a z hz w (by simpa [mem_closedBall] using hw)
    have hmap : Differentiable ℂ (fun w : ℂ => (y, w • z)) :=
      (differentiable_const y).prodMk
        ((show Differentiable ℂ (fun w : ℂ => w) from differentiable_id).smul (differentiable_const z))
    have h1 : DifferentiableOn ℂ (fun w : ℂ => tFactor a y (w • z)) D := by
      intro w hw
      exact (((htF_diff a).differentiableAt
        ((isOpen_ball.prod (hAtlasQ.1 a)).mem_nhds
          ⟨ball_subset_ball (by linarith : r ≤ 2*r) hy, (show w • z ∈ U' a from hw).1⟩)).comp
          w (hmap w)).differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun w : ℂ => e1ParallelFactor1 h E_q Γ_q a y (w • z)) D := by
      intro w hw
      have hy' : y ∈ ball (0 : Fin 2 → ℂ) (2 * (r / 2)) := by rwa [show 2 * (r / 2) = r by ring]
      exact ((((hP.1.1 a).1 (y,w • z) ⟨hy',hw⟩).differentiableAt).comp
        w (hmap w)).differentiableWithinAt
    have hz0 : (0 : Fin 3 → ℂ) ∈ V a := by
      have hzV := (hE2V.2.2.2.2.2.2.2.2.2.1 a 0 (mem_ball_self (by norm_num))).2
      have hzero : (![0,0,0] : Fin 3 → ℂ) = 0 := by funext i; fin_cases i <;> rfl
      rwa [hzero] at hzV
    have hloc : (fun w : ℂ => tFactor a y (w • z)) =ᶠ[𝓝 (0 : ℂ)]
        fun w => e1ParallelFactor1 h E_q Γ_q a y (w • z) := by
      have hcont : Continuous (fun w : ℂ => w • z) := continuous_id.smul continuous_const
      have hopen := (hV a).1.preimage hcont
      filter_upwards [hopen.mem_nhds (x := (0 : ℂ)) (by simpa using hz0)] with w hw
      exact htloc a _ hw y hy
    have heq := ((h1.analyticOnNhd hD).mono hSD).eqOn_of_preconnected_of_eventuallyEq
      ((h2.analyticOnNhd hD).mono hSD) (convex_closedBall (0 : ℂ) 1).isPreconnected
      (mem_closedBall_self zero_le_one) hloc
    simpa using heq (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp [mem_closedBall])
  exact ⟨htF_eq_par1,
    buffered_bundle_and_cocycle h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q hSLQ
      htF_base hLamQ hLamQ_sl U' O' (fun _ => rfl) (fun _ _ => rfl) hAtlas'
      htF_eq_par1 hP.1.2.1 hP.1.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
