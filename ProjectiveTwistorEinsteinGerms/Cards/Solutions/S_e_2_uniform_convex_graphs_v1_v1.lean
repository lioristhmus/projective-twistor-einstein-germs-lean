module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_uniform_convex_graphs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_sublevel_convex_2d
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped BigOperators Matrix Topology

/-! ### Part 1: Coordinate linear maps, calculus wrappers, and norm inequalities -/

private theorem sq_fin2_eq (A : SpinIndex) : A = 0 ∨ A = 1 :=
  match A with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem convex_lip_of_fderiv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} {C : ℝ}
    (hf : ∀ x ∈ s, DifferentiableAt ℂ f x)
    (hC : ∀ x ∈ s, ‖fderiv ℂ f x‖ ≤ C)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  refine hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).restrictScalars ℝ) (fun z hz => ?_) hx hy
  rw [((hf z hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun v => (fderiv ℂ f z).le_opNorm v)).trans (hC z hz)

private def alphaFreeLM (a : Bool) : Point →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun := alphaFree a
  map_add' x y := by cases a <;> rfl
  map_smul' c x := by cases a <;> rfl

private def alphaFreeCLM (a : Bool) : Point →L[ℂ] (Fin 2 → ℂ) :=
  (alphaFreeLM a).toContinuousLinearMap

private def toLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem alphaSection_zero (a : Bool) (ζ : ℂ) :
    alphaSection a ![0, 0, ζ] = ((0 : Point), ζ) := by
  apply Prod.ext
  · ext ⟨A, A'⟩; cases a <;> rcases sq_fin2_eq A with rfl | rfl <;>
      rcases sq_fin2_eq A' with rfl | rfl <;> simp [alphaSection, alphaMkPoint]
  · cases a <;> simp [alphaSection]

private theorem norm_toLp2_le_two_mul (x : Point) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ≤ 2 * ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∑ i : Index, ‖x i‖ ^ 2 ≤ ∑ _i : Index, ‖x‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => by gcongr; exact norm_le_pi_norm x i)
    have hcard : (∑ _i : Index, ‖x‖ ^ 2) = 4 * ‖x‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have h4 : (2 * ‖x‖) ^ 2 = 4 * ‖x‖ ^ 2 := by ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem norm_toLp2_alphaFree_le (a : Bool) (x : Point) :
    ‖(WithLp.toLp 2 (alphaFree a x) : EuclideanSpace ℂ (Fin 2))‖ ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  have hsq : ‖(WithLp.toLp 2 (alphaFree a x) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    cases a
    · simp only [alphaFree, Bool.false_eq_true, ↓reduceIte, alphaV]
      nlinarith [sq_nonneg ‖x (0, 0)‖, sq_nonneg ‖x (1, 0)‖]
    · simp only [alphaFree, ↓reduceIte, alphaU]
      nlinarith [sq_nonneg ‖x (0, 1)‖, sq_nonneg ‖x (1, 1)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem norm_le_norm_toLp2_fin2 (v : Fin 2 → ℂ) :
    ‖v‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2)) i)

private theorem compact_zbox_isCompact (R_w : ℝ) :
    IsCompact {z : Fin 3 → ℂ | ‖z 0‖ ≤ R_w ∧ ‖z 1‖ ≤ R_w ∧ ‖z 2‖ ≤ 2} := by
  have heq : {z : Fin 3 → ℂ | ‖z 0‖ ≤ R_w ∧ ‖z 1‖ ≤ R_w ∧ ‖z 2‖ ≤ 2} =
      Set.pi Set.univ (fun i : Fin 3 => closedBall (0 : ℂ) (if i = 2 then 2 else R_w)) := by
    ext z
    simp only [Set.mem_univ_pi, mem_closedBall_zero_iff]
    constructor
    · intro ⟨h0, h1, h2⟩ i
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
    · intro h; exact ⟨h 0, h 1, h 2⟩
  rw [heq]
  exact isCompact_univ_pi (fun _ => isCompact_closedBall 0 _)

private theorem compact_zbox_convex (R_w : ℝ) :
    Convex ℝ {z : Fin 3 → ℂ | ‖z 0‖ ≤ R_w ∧ ‖z 1‖ ≤ R_w ∧ ‖z 2‖ ≤ 2} := by
  have heq : {z : Fin 3 → ℂ | ‖z 0‖ ≤ R_w ∧ ‖z 1‖ ≤ R_w ∧ ‖z 2‖ ≤ 2} =
      Set.pi Set.univ (fun i : Fin 3 => closedBall (0 : ℂ) (if i = 2 then 2 else R_w)) := by
    ext z
    simp only [Set.mem_univ_pi, mem_closedBall_zero_iff]
    constructor
    · intro ⟨h0, h1, h2⟩ i
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
    · intro h; exact ⟨h 0, h 1, h 2⟩
  rw [heq]
  exact convex_pi (fun _ _ => convex_closedBall 0 _)

private theorem short_leaf_sublevel_convex
    (hConv : T_e_2_sublevel_convex_2d)
    (a : Bool) (r rH r_fl R_w M_Γ C_2 : ℝ)
    (hr_pos : 0 < r) (h2r_le : 2 * r ≤ rH / 2) (hRw_le : R_w ≤ rH / 2) (hrH_lt : rH < r_fl)
    (hMΓ_ge1 : 1 ≤ M_Γ) (hC2_ge1 : 1 ≤ C_2) (h2r_Rw : 2 * r ≤ R_w)
    (hMargin : 2 * (M_Γ * R_w) * C_2 ≤ 1)
    (Γ : (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (hΓAn : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ q.1 q.2)
      (ball (0 : Fin 2 → ℂ) r_fl ×ˢ {z : Fin 3 → ℂ | ‖z 0‖ < r_fl ∧ ‖z 1‖ < r_fl ∧ ‖z 2‖ < 7 / 2}))
    (z : Fin 3 → ℂ) (hz0 : ‖z 0‖ < R_w) (hz1 : ‖z 1‖ < R_w) (hz2 : ‖z 2‖ < 3 / 2)
    (hΓ_lip1 : ∀ lam : Fin 2 → ℂ, ‖lam‖ ≤ rH / 2 →
      ‖(Γ lam z).1‖ ≤ M_Γ * max ‖lam‖ (max ‖z 0‖ ‖z 1‖))
    (hΓ_free : ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), alphaFree a (Γ lam z).1 = lam)
    (hC2_bd : ∀ lam : Fin 2 → ℂ, ‖lam‖ ≤ rH / 2 →
      ‖fderiv ℂ (fderiv ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => toLp2CLM (Γ w.1 w.2).1)) (lam, z)‖ ≤ C_2) :
    Convex ℝ {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
        ‖(WithLp.toLp 2 (Γ lam z).1 : EuclideanSpace ℂ Index)‖ < r} ∧
    IsPreconnected {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
        ‖(WithLp.toLp 2 (Γ lam z).1 : EuclideanSpace ℂ Index)‖ < r} := by
  let U_Γ : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) :=
    ball (0 : Fin 2 → ℂ) r_fl ×ˢ {w : Fin 3 → ℂ | ‖w 0‖ < r_fl ∧ ‖w 1‖ < r_fl ∧ ‖w 2‖ < 7 / 2}
  let G : (Fin 2 → ℂ) → EuclideanSpace ℂ Index := fun lam => toLp2CLM (Γ lam z).1
  let ι₁ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) × (Fin 3 → ℂ) :=
    ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)
  have hIn (mu : Fin 2 → ℂ) : HasFDerivAt (fun x : Fin 2 → ℂ => (x, z)) ι₁ mu :=
    (hasFDerivAt_id (𝕜 := ℂ) mu).prodMk (hasFDerivAt_const (𝕜 := ℂ) z mu)
  have hmemU (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) : (lam, z) ∈ U_Γ :=
    ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam]),
      by linarith, by linarith, by linarith⟩
  have hGAn : AnalyticOnNhd ℂ G (ball (0 : Fin 2 → ℂ) (2 * r)) := by
    intro lam hlam
    have h1 : AnalyticAt ℂ (fun mu : Fin 2 → ℂ => Γ mu z) lam :=
      (hΓAn (lam, z) (hmemU lam hlam)).comp
        (f := fun mu : Fin 2 → ℂ => (mu, z)) (x := lam) (analyticAt_id.prod analyticAt_const)
    exact ((toLp2CLM.comp (ContinuousLinearMap.fst ℂ Point ℂ)).analyticAt (Γ lam z)).comp
      (f := fun mu : Fin 2 → ℂ => Γ mu z) (x := lam) h1
  have hRw_pos : 0 < R_w := by linarith
  refine hConv G (ball (0 : Fin 2 → ℂ) (2 * r)) 1 C_2 (2 * (M_Γ * R_w))
    isOpen_ball (convex_ball 0 (2 * r)) zero_lt_one (by positivity)
    (by simpa only [one_pow] using hMargin) hGAn ?_ r hr_pos
  intro lam hlam
  have hlam' : ‖lam‖ < 2 * r := mem_ball_zero_iff.mp hlam
  have hlam_rH : ‖lam‖ ≤ rH / 2 := by linarith
  have hmax : max ‖lam‖ (max ‖z 0‖ ‖z 1‖) ≤ R_w :=
    max_le (by linarith) (max_le hz0.le hz1.le)
  have hRbd : ‖G lam‖ ≤ 2 * (M_Γ * R_w) := by
    have h1 := norm_toLp2_le_two_mul (Γ lam z).1
    have h2 := hΓ_lip1 lam hlam_rH
    have h3 : M_Γ * max ‖lam‖ (max ‖z 0‖ ‖z 1‖) ≤ M_Γ * R_w :=
      mul_le_mul_of_nonneg_left hmax (by linarith)
    change ‖(WithLp.toLp 2 (Γ lam z).1 : EuclideanSpace ℂ Index)‖ ≤ 2 * (M_Γ * R_w)
    linarith
  have hLower (v : Fin 2 → ℂ) :
      1 * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖fderiv ℂ G lam v‖ := by
    rw [one_mul]
    have hEqFree : (fun mu : Fin 2 → ℂ => alphaFree a (Γ mu z).1) =ᶠ[𝓝 lam] id := by
      filter_upwards [isOpen_ball.mem_nhds hlam] with mu hmu
      exact hΓ_free mu hmu
    have hfdFree : fderiv ℂ (fun mu : Fin 2 → ℂ => alphaFree a (Γ mu z).1) lam =
        ContinuousLinearMap.id ℂ (Fin 2 → ℂ) := by
      simpa only [(hasFDerivAt_id lam).fderiv] using (hEqFree.fderiv (𝕜 := ℂ)).self_of_nhds
    have hDiff0 : DifferentiableAt ℂ (fun mu : Fin 2 → ℂ => Γ mu z) lam := by
      have h0 := (hΓAn (lam, z) (hmemU lam hlam)).differentiableAt.hasFDerivAt.comp lam (hIn lam)
      exact h0.differentiableAt
    have hDiff1 : DifferentiableAt ℂ (fun mu : Fin 2 → ℂ => (Γ mu z).1) lam :=
      ((ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt.comp lam hDiff0.hasFDerivAt).differentiableAt
    have hCompFree := ((alphaFreeCLM a).hasFDerivAt.comp lam hDiff1.hasFDerivAt).fderiv
    have hv_eq : alphaFree a (fderiv ℂ (fun mu : Fin 2 → ℂ => (Γ mu z).1) lam v) = v :=
      congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) => L v) (hCompFree.symm.trans hfdFree)
    have hCompLp := (toLp2CLM.hasFDerivAt.comp lam hDiff1.hasFDerivAt).fderiv
    have hGv : fderiv ℂ G lam v =
        WithLp.toLp 2 (fderiv ℂ (fun mu : Fin 2 → ℂ => (Γ mu z).1) lam v) :=
      congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ Index => L v) hCompLp
    calc ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖
        = ‖(WithLp.toLp 2 (alphaFree a (fderiv ℂ (fun mu : Fin 2 → ℂ => (Γ mu z).1) lam v)) :
            EuclideanSpace ℂ (Fin 2))‖ := by rw [hv_eq]
      _ ≤ ‖(WithLp.toLp 2 (fderiv ℂ (fun mu : Fin 2 → ℂ => (Γ mu z).1) lam v) :
            EuclideanSpace ℂ Index)‖ := norm_toLp2_alphaFree_le a _
      _ = ‖fderiv ℂ G lam v‖ := by rw [hGv]
  have hUpper (v : Fin 2 → ℂ) :
      ‖fderiv ℂ (fderiv ℂ G) lam v v‖ ≤
        C_2 * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ ^ 2 := by
    let GJ : (Fin 2 → ℂ) × (Fin 3 → ℂ) → EuclideanSpace ℂ Index :=
      fun w => toLp2CLM (Γ w.1 w.2).1
    have hGJAn : AnalyticOnNhd ℂ GJ U_Γ := fun w hw =>
      ((toLp2CLM.comp (ContinuousLinearMap.fst ℂ Point ℂ)).analyticAt (Γ w.1 w.2)).comp
        (f := fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ w.1 w.2) (x := w) (hΓAn w hw)
    have hD1_eq : (fderiv ℂ G) =ᶠ[𝓝 lam]
        (fun mu : Fin 2 → ℂ => (fderiv ℂ GJ (mu, z)).comp ι₁) := by
      filter_upwards [isOpen_ball.mem_nhds hlam] with mu hmu
      have hcomp := (hGJAn (mu, z) (hmemU mu hmu)).differentiableAt.hasFDerivAt.comp mu (hIn mu)
      exact hcomp.fderiv
    have hD2 : fderiv ℂ (fderiv ℂ G) lam v v = fderiv ℂ (fderiv ℂ GJ) (lam, z) (v, 0) (v, 0) := by
      have hfd1 := (hD1_eq.fderiv (𝕜 := ℂ)).self_of_nhds
      rw [hfd1]
      let postCLM : ((Fin 2 → ℂ) × (Fin 3 → ℂ) →L[ℂ] EuclideanSpace ℂ Index) →L[ℂ]
          ((Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ Index) :=
        (ContinuousLinearMap.compL ℂ (Fin 2 → ℂ) ((Fin 2 → ℂ) × (Fin 3 → ℂ))
          (EuclideanSpace ℂ Index)).flip ι₁
      have hDF : DifferentiableAt ℂ (fderiv ℂ GJ) (lam, z) :=
        (hGJAn.fderiv (lam, z) (hmemU lam hlam)).differentiableAt
      have hcomp := (postCLM.hasFDerivAt.comp lam (hDF.hasFDerivAt.comp lam (hIn lam))).fderiv
      exact congrArg (fun L => (L v) v) hcomp
    rw [hD2]
    have hCbd : ‖fderiv ℂ (fderiv ℂ GJ) (lam, z)‖ ≤ C_2 := hC2_bd lam hlam_rH
    have hvn : ‖((v, (0 : Fin 3 → ℂ)) : (Fin 2 → ℂ) × (Fin 3 → ℂ))‖ = ‖v‖ := by
      rw [Prod.norm_def]; simp
    have h1 := ((fderiv ℂ (fderiv ℂ GJ) (lam, z)) (v, 0)).le_opNorm (v, 0)
    have h2 := (fderiv ℂ (fderiv ℂ GJ) (lam, z)).le_opNorm (v, 0)
    have h3 : ‖fderiv ℂ (fderiv ℂ GJ) (lam, z) (v, 0) (v, 0)‖ ≤
        ‖fderiv ℂ (fderiv ℂ GJ) (lam, z)‖ * ‖v‖ ^ 2 := by
      rw [hvn] at h1 h2
      calc ‖fderiv ℂ (fderiv ℂ GJ) (lam, z) (v, 0) (v, 0)‖
          ≤ ‖fderiv ℂ (fderiv ℂ GJ) (lam, z) (v, 0)‖ * ‖v‖ := h1
        _ ≤ (‖fderiv ℂ (fderiv ℂ GJ) (lam, z)‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
        _ = ‖fderiv ℂ (fderiv ℂ GJ) (lam, z)‖ * ‖v‖ ^ 2 := by ring
    have hvL2 : ‖v‖ ^ 2 ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ ^ 2 := by
      gcongr; exact norm_le_norm_toLp2_fin2 v
    calc ‖fderiv ℂ (fderiv ℂ GJ) (lam, z) (v, 0) (v, 0)‖
        ≤ ‖fderiv ℂ (fderiv ℂ GJ) (lam, z)‖ * ‖v‖ ^ 2 := h3
      _ ≤ C_2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hCbd (sq_nonneg _)
      _ ≤ C_2 * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hvL2 (by linarith)
  exact ⟨hRbd, hLower, hUpper⟩

/-! ### Differentiating a family on a slice without losing dependence on the parameter -/

private theorem slice_deriv_analytic {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (F : P → X → Y) {T : Set (P × X)}
    (hF : AnalyticOnNhd ℂ (fun q : P × X => F q.1 q.2) T) :
    AnalyticOnNhd ℂ (fun q : P × X => fderiv ℂ (F q.1) q.2) T := by
  let G := fun q : P × X => F q.1 q.2
  let i := ContinuousLinearMap.inr ℂ P X
  let A : (P × X →L[ℂ] Y) →L[ℂ] (X →L[ℂ] Y) :=
    (ContinuousLinearMap.compL ℂ X (P × X) Y).flip i
  intro q hq
  have hG : AnalyticAt ℂ G q := hF q hq
  have ha : AnalyticAt ℂ (fun z => A (fderiv ℂ G z)) q :=
    (A.analyticAt (fderiv ℂ G q)).comp (f := fderiv ℂ G) (x := q) hG.fderiv
  refine ha.congr ?_
  filter_upwards [hG.eventually_analyticAt] with z hz
  have hi : HasFDerivAt (fun x : X => (z.1, x)) i z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hd : HasFDerivAt G (fderiv ℂ G z) (z.1, z.2) := hz.differentiableAt.hasFDerivAt
  exact (hd.comp (f := fun x : X => (z.1, x)) z.2 hi).fderiv.symm

private theorem compact_slice_bound {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {L : Set P} {K : Set X} (hL : IsCompact L) (hK : IsCompact K)
    (F : P → X → Y)
    (hF : AnalyticOnNhd ℂ (fun q : P × X => F q.1 q.2) (L ×ˢ K)) :
    ∃ M : ℝ, ∀ b ∈ L, ∀ x ∈ K, ‖fderiv ℂ (F b) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hL.prod hK).exists_bound_of_continuousOn
    (slice_deriv_analytic F hF).continuousOn
  exact ⟨M, fun b hb x hx => hM (b, x) ⟨hb, hx⟩⟩

set_option maxHeartbeats 700000 in
/-- Bound the first and second derivatives on the product with a compact
parameter neighborhood before choosing the spatial radius. On each slice
the free projection bounds the Euclidean differential from below. -/
theorem S_e_2_uniform_convex_graphs_v1_v1
    (hConv : T_e_2_sublevel_convex_2d) :
    T_e_2_uniform_convex_graphs_v1 := by
  intro P _ _ _ V K r_fl rH Hf Γf hV hK hKV hrH h4 hHA hΓA hHz hΓz
  let : ProperSpace P := FiniteDimensional.proper ℂ P
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  have hrH_lt_rfl : rH < r_fl := by linarith
  let K_H : Set (Point × ℂ) := closedBall (0 : Point) (rH / 2) ×ˢ closedBall (0 : ℂ) 2
  have hK_H_comp : IsCompact K_H := (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
  have hK_H_conv : Convex ℝ K_H := (convex_closedBall 0 _).prod (convex_closedBall 0 _)
  have hK_H_sub : K_H ⊆ ball (0 : Point) rH ×ˢ ball (0 : ℂ) (7 / 2) :=
    prod_mono (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by norm_num))
  have hBoundH (a : Bool) : ∃ M : ℝ, ∀ b ∈ L, ∀ p ∈ K_H, ‖fderiv ℂ (Hf b a) p‖ ≤ M :=
    compact_slice_bound hL hK_H_comp (fun b => Hf b a)
      ((hHA a).mono (prod_mono hLV
        (hK_H_sub.trans (prod_mono (ball_subset_ball hrH_lt_rfl.le) subset_rfl))))
  obtain ⟨MHf, hMHf⟩ := hBoundH false
  obtain ⟨MHt, hMHt⟩ := hBoundH true
  let M_H : ℝ := max 1 (max MHf MHt)
  have hMH_ge1 : 1 ≤ M_H := le_max_left _ _
  let Zbox : Set (Fin 3 → ℂ) := {z : Fin 3 → ℂ | ‖z 0‖ ≤ rH / 2 ∧ ‖z 1‖ ≤ rH / 2 ∧ ‖z 2‖ ≤ 2}
  let K_Γ : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) := closedBall (0 : Fin 2 → ℂ) (rH / 2) ×ˢ Zbox
  have hK_Γ_comp : IsCompact K_Γ := (isCompact_closedBall 0 _).prod (compact_zbox_isCompact _)
  have hK_Γ_conv : Convex ℝ K_Γ := (convex_closedBall 0 _).prod (compact_zbox_convex _)
  let U_Γ : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) :=
    ball (0 : Fin 2 → ℂ) r_fl ×ˢ {z : Fin 3 → ℂ | ‖z 0‖ < r_fl ∧ ‖z 1‖ < r_fl ∧ ‖z 2‖ < 7 / 2}
  have hK_Γ_sub : K_Γ ⊆ U_Γ := by
    rintro ⟨lam, z⟩ ⟨hlam, hz0, hz1, hz2⟩
    exact ⟨mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hlam]),
      by linarith, by linarith, by linarith⟩
  have hBoundΓ (a : Bool) :
      ∃ M₁ M₂ C₂ : ℝ, ∀ b ∈ L, ∀ q ∈ K_Γ,
        ‖fderiv ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γf b a w.1 w.2).1) q‖ ≤ M₁ ∧
        ‖fderiv ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γf b a w.1 w.2).2) q‖ ≤ M₂ ∧
        ‖fderiv ℂ (fderiv ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
          toLp2CLM (Γf b a w.1 w.2).1)) q‖ ≤ C₂ := by
    let G := fun (b : P) (w : (Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γf b a w.1 w.2
    let A := fun (q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ))) => G q.1 q.2
    have ha : AnalyticOnNhd ℂ A (L ×ˢ K_Γ) := (hΓA a).mono (prod_mono hLV hK_Γ_sub)
    have hA1 : AnalyticOnNhd ℂ (fun q => (A q).1) (L ×ˢ K_Γ) :=
      fun q hq => ((ContinuousLinearMap.fst ℂ Point ℂ).analyticAt (A q)).comp
        (f := A) (x := q) (ha q hq)
    have hA2 : AnalyticOnNhd ℂ (fun q => (A q).2) (L ×ˢ K_Γ) :=
      fun q hq => ((ContinuousLinearMap.snd ℂ Point ℂ).analyticAt (A q)).comp
        (f := A) (x := q) (ha q hq)
    have hA3 : AnalyticOnNhd ℂ (fun q => toLp2CLM (A q).1) (L ×ˢ K_Γ) :=
      fun q hq => (toLp2CLM.analyticAt (A q).1).comp
        (f := fun q => (A q).1) (x := q) (hA1 q hq)
    obtain ⟨M₁, hM₁⟩ := compact_slice_bound hL hK_Γ_comp (fun b w => (G b w).1) hA1
    obtain ⟨M₂, hM₂⟩ := compact_slice_bound hL hK_Γ_comp (fun b w => (G b w).2) hA2
    let G₂ := fun b w => toLp2CLM (G b w).1
    obtain ⟨C₂, hC₂⟩ := compact_slice_bound hL hK_Γ_comp (fun b => fderiv ℂ (G₂ b))
      (slice_deriv_analytic G₂ hA3)
    exact ⟨M₁, M₂, C₂, fun b hb q hq => ⟨hM₁ b hb q hq, hM₂ b hb q hq, hC₂ b hb q hq⟩⟩
  obtain ⟨M1f, M2f, C2f, hBf⟩ := hBoundΓ false
  obtain ⟨M1t, M2t, C2t, hBt⟩ := hBoundΓ true
  let M_Γ : ℝ := max 1 (max M1f M1t)
  let M_ang : ℝ := max 1 (max M2f M2t)
  let C_2 : ℝ := max 1 (max C2f C2t)
  have hMΓ_ge1 : 1 ≤ M_Γ := le_max_left _ _
  have hMang_ge1 : 1 ≤ M_ang := le_max_left _ _
  have hC2_ge1 : 1 ≤ C_2 := le_max_left _ _
  let r : ℝ := min (rH / (4 * M_Γ * (M_H + 3)))
    (min (1 / (3 * M_Γ * (M_H + 1) * C_2)) (1 / (40 * max M_ang M_H)))
  have hr_pos : 0 < r := by
    refine lt_min ?_ (lt_min ?_ ?_) <;> positivity
  let R_w : ℝ := (M_H + 1) * r
  have hr_rH_mul : r * (4 * M_Γ * (M_H + 3)) ≤ rH :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h2r_le : 2 * r ≤ rH / 2 := by
    have h1 : 4 ≤ M_Γ * (M_H + 3) := by nlinarith
    have h2 : 16 * r ≤ r * (4 * M_Γ * (M_H + 3)) := by nlinarith
    linarith
  have hRw_le : R_w ≤ rH / 2 := by
    have h1 : 4 * (M_H + 1) ≤ 4 * M_Γ * (M_H + 3) := by nlinarith
    have h2 : 4 * R_w ≤ r * (4 * M_Γ * (M_H + 3)) := by dsimp only [R_w]; nlinarith
    linarith
  have h2r_Rw : 2 * r ≤ R_w := by dsimp only [R_w]; nlinarith
  have hMΓ_Rw : M_Γ * R_w < rH := by
    have h1 : M_Γ * (M_H + 1) < 4 * M_Γ * (M_H + 3) := by nlinarith
    have h2 : r * (M_Γ * (M_H + 1)) < r * (4 * M_Γ * (M_H + 3)) :=
      mul_lt_mul_of_pos_left h1 hr_pos
    have h3 : M_Γ * R_w = r * (M_Γ * (M_H + 1)) := by dsimp only [R_w]; ring
    linarith
  have hConv_margin : 2 * (M_Γ * R_w) * C_2 ≤ 1 := by
    have h1 : r ≤ 1 / (3 * M_Γ * (M_H + 1) * C_2) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r * (3 * M_Γ * (M_H + 1) * C_2) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have heq : 2 * (M_Γ * R_w) * C_2 = (2 / 3) * (r * (3 * M_Γ * (M_H + 1) * C_2)) := by
      dsimp only [R_w]; ring
    linarith
  have hAng_drift : 2 * M_ang * r < 1 / 16 := by
    have h1 : r ≤ 1 / (40 * max M_ang M_H) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r * (40 * max M_ang M_H) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have h3 : M_ang ≤ max M_ang M_H := le_max_left _ _
    have h4 : 40 * M_ang * r ≤ 1 := by nlinarith
    linarith
  have hH_drift : M_H * r < 1 / 16 := by
    have h1 : r ≤ 1 / (40 * max M_ang M_H) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r * (40 * max M_ang M_H) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have h3 : M_H ≤ max M_ang M_H := le_max_right _ _
    have h4 : 40 * M_H * r ≤ 1 := by nlinarith
    linarith
  refine ⟨interior L, r, M_H, isOpen_interior, hKL, interior_subset.trans hLV,
    hr_pos, hMH_ge1, h2r_le, hRw_le, hH_drift, ?_⟩
  intro b hb
  have hbL : b ∈ L := interior_subset hb
  have hbV := hLV hbL
  let H := Hf b
  let Γ := Γf b
  have hH0 : ∀ a, ∀ ζ ∈ ball (0 : ℂ) (7 / 2), H a (0, ζ) = ![0, 0, ζ] := hHz b hbV
  have hHAn_fl (a : Bool) : AnalyticOnNhd ℂ (H a)
      (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) :=
    fun q hq => (hHA a (b,q) ⟨hbV,hq⟩).comp
      (f := fun x : Point × ℂ => (b,x)) (x := q) (analyticAt_const.prod analyticAt_id)
  have hΓAn_U (a : Bool) : AnalyticOnNhd ℂ
      (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) U_Γ :=
    fun q hq => (hΓA a (b,q) ⟨hbV,hq⟩).comp
      (f := fun x : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (b,x)) (x := q)
      (analyticAt_const.prod analyticAt_id)
  specialize hMHf b hbL
  specialize hMHt b hbL
  specialize hBf b hbL
  specialize hBt b hbL
  have hMH_bd (a : Bool) (p : Point × ℂ) (hp : p ∈ K_H) : ‖fderiv ℂ (H a) p‖ ≤ M_H := by
    cases a
    · exact (hMHf p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hMHt p hp).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hH_lip (a : Bool) (x : Point) (hx : ‖x‖ ≤ rH / 2) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) :
      ‖H a (x, ζ) - ![0, 0, ζ]‖ ≤ M_H * ‖x‖ := by
    have hp1 : (x, ζ) ∈ K_H := ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hζ⟩
    have hp0 : ((0 : Point), ζ) ∈ K_H :=
      ⟨mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith), mem_closedBall_zero_iff.mpr hζ⟩
    have hmv := convex_lip_of_fderiv_le hK_H_conv (C := M_H)
      (fun q hq => (hHAn_fl a q ⟨ball_subset_ball hrH_lt_rfl.le (hK_H_sub hq).1, (hK_H_sub hq).2⟩).differentiableAt)
      (hMH_bd a) hp0 hp1
    rw [hH0 a ζ (mem_ball_zero_iff.mpr (by linarith))] at hmv
    have hnorm_sub : ‖((x, ζ) : Point × ℂ) - ((0 : Point), ζ)‖ = ‖x‖ := by
      rw [Prod.norm_def]; simp
    rwa [hnorm_sub] at hmv
  have hΓ_lip1 (a : Bool) (lam : Fin 2 → ℂ) (hlam : ‖lam‖ ≤ rH / 2)
      (z : Fin 3 → ℂ) (hz : z ∈ Zbox) (hza : ‖z 2‖ < 2) :
      ‖(Γ a lam z).1‖ ≤ M_Γ * max ‖lam‖ (max ‖z 0‖ ‖z 1‖) := by
    have hq1 : (lam, z) ∈ K_Γ := ⟨mem_closedBall_zero_iff.mpr hlam, hz⟩
    have hq0 : ((0 : Fin 2 → ℂ), ![0, 0, z 2]) ∈ K_Γ := by
      refine ⟨mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith), ?_, ?_, ?_⟩ <;>
        simp [hz.2.2] <;> linarith
    have hΓ0 : (Γ a 0 ![0, 0, z 2]).1 = 0 := by
      have h0 := (hΓz b hbV a ![0, 0, z 2] (by simpa using hrH)
        (by simpa using hrH) hza).1
      change (Γf b a 0 ![0, 0, z 2]).1 = 0
      rw [h0, alphaSection_zero]
    have hmv := convex_lip_of_fderiv_le hK_Γ_conv (C := M_Γ)
      (f := fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ a w.1 w.2).1)
      (fun w hw => (ContinuousLinearMap.fst ℂ Point ℂ).differentiableAt.comp w
        (hΓAn_U a w (hK_Γ_sub hw)).differentiableAt)
      (fun w hw => by
        cases a
        · exact (hBf w hw).1.trans ((le_max_left M1f M1t).trans (le_max_right 1 _))
        · exact (hBt w hw).1.trans ((le_max_right M1f M1t).trans (le_max_right 1 _)))
      hq0 hq1
    rw [hΓ0, sub_zero] at hmv
    have hnd : ‖(lam, z) - ((0 : Fin 2 → ℂ), ![0, 0, z 2])‖ ≤ max ‖lam‖ (max ‖z 0‖ ‖z 1‖) := by
      rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
      refine max_le (le_max_left _ _) ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_))
      match i with
      | ⟨0, _⟩ =>
        have h0 : (z - ![0, 0, z 2]) 0 = z 0 := by simp
        change ‖(z - ![0, 0, z 2]) 0‖ ≤ max ‖lam‖ (max ‖z 0‖ ‖z 1‖)
        rw [h0]
        exact (le_max_left _ _).trans (le_max_right _ _)
      | ⟨1, _⟩ =>
        have h1 : (z - ![0, 0, z 2]) 1 = z 1 := by simp
        change ‖(z - ![0, 0, z 2]) 1‖ ≤ max ‖lam‖ (max ‖z 0‖ ‖z 1‖)
        rw [h1]
        exact (le_max_right _ _).trans (le_max_right _ _)
      | ⟨2, _⟩ =>
        have h2 : (z - ![0, 0, z 2]) 2 = 0 := by simp
        change ‖(z - ![0, 0, z 2]) 2‖ ≤ max ‖lam‖ (max ‖z 0‖ ‖z 1‖)
        rw [h2, norm_zero]
        exact le_trans (norm_nonneg lam) (le_max_left _ _)
    exact hmv.trans (mul_le_mul_of_nonneg_left hnd (by linarith))
  have hΓ_lip2 (a : Bool) (lam : Fin 2 → ℂ) (hlam : ‖lam‖ ≤ rH / 2)
      (z : Fin 3 → ℂ) (hz : z ∈ Zbox) (hza : ‖z 2‖ < 2) :
      ‖(Γ a lam z).2 - z 2‖ ≤ M_ang * ‖lam‖ := by
    have hq1 : (lam, z) ∈ K_Γ := ⟨mem_closedBall_zero_iff.mpr hlam, hz⟩
    have hq0 : ((0 : Fin 2 → ℂ), z) ∈ K_Γ :=
      ⟨mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith), hz⟩
    have hΓ0 : (Γ a 0 z).2 = z 2 := by
      change (Γf b a 0 z).2 = z 2
      rw [(hΓz b hbV a z (by linarith [hz.1]) (by linarith [hz.2.1]) hza).1]
      cases a <;> rfl
    have hmv := convex_lip_of_fderiv_le hK_Γ_conv (C := M_ang)
      (f := fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ a w.1 w.2).2)
      (fun w hw => (ContinuousLinearMap.snd ℂ Point ℂ).differentiableAt.comp w
        (hΓAn_U a w (hK_Γ_sub hw)).differentiableAt)
      (fun w hw => by
        cases a
        · exact (hBf w hw).2.1.trans ((le_max_left M2f M2t).trans (le_max_right 1 _))
        · exact (hBt w hw).2.1.trans ((le_max_right M2f M2t).trans (le_max_right 1 _)))
      hq0 hq1
    rw [hΓ0] at hmv
    have hnd : ‖(lam, z) - ((0 : Fin 2 → ℂ), z)‖ = ‖lam‖ := by
      rw [Prod.norm_def]; simp
    rwa [hnd] at hmv
  intro a
  refine ⟨hH_lip a, ?_⟩
  intro z hz0 hz1 hz2
  have hz : z ∈ Zbox := ⟨hz0.le.trans hRw_le, hz1.le.trans hRw_le, by linarith⟩
  have hza : ‖z 2‖ < 2 := by linarith
  have hfree := (hΓz b hbV a z (by linarith [hz.1]) (by linarith [hz.2.1]) hza).2
  constructor
  · intro lam hlam
    have hlam' := mem_ball_zero_iff.mp hlam
    have h1 := hΓ_lip1 a lam (by linarith) z hz hza
    have hmax : max ‖lam‖ (max ‖z 0‖ ‖z 1‖) ≤ R_w :=
      max_le (by linarith) (max_le hz0.le hz1.le)
    have h2 := hΓ_lip2 a lam (by linarith) z hz hza
    exact ⟨mem_ball_zero_iff.mpr (h1.trans_lt
      ((mul_le_mul_of_nonneg_left hmax (by linarith)).trans_lt hMΓ_Rw)),
      h2.trans_lt (by nlinarith)⟩
  · exact short_leaf_sublevel_convex hConv a r rH r_fl R_w M_Γ C_2 hr_pos h2r_le hRw_le
      hrH_lt_rfl hMΓ_ge1 hC2_ge1 h2r_Rw hConv_margin (Γ a) (hΓAn_U a) z hz0 hz1 hz2
      (fun lam hlam => hΓ_lip1 a lam hlam z hz hza)
      (fun lam hlam => hfree lam (ball_subset_ball (by linarith) hlam))
      (fun lam hlam => by
        have hqK : (lam, z) ∈ K_Γ := ⟨mem_closedBall_zero_iff.mpr hlam, hz⟩
        cases a
        · exact (hBf (lam, z) hqK).2.2.trans ((le_max_left C2f C2t).trans (le_max_right 1 _))
        · exact (hBt (lam, z) hqK).2.2.trans ((le_max_right C2f C2t).trans (le_max_right 1 _)))

end ProjectiveTwistorEinsteinGerms.Cards
