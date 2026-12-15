module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_short_leaf_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_commuting_flow_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_sublevel_convex_2d
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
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

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private theorem bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact (h1 rfl).elim | exact (h2 rfl).elim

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

private theorem convex_is_const_of_hasFDerivAt_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set E} (hsO : IsOpen s) (hsC : Convex ℝ s) {f : E → F}
    (hf : ∀ x ∈ s, HasFDerivAt f (0 : E →L[ℂ] F) x) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y :=
  hsC.is_const_of_fderivWithin_eq_zero
    (fun z hz => ((hf z hz).restrictScalars ℝ).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [fderivWithin_of_isOpen hsO hz, ((hf z hz).restrictScalars ℝ).fderiv]; rfl)
    hx hy

private def alphaFreeLM (a : Bool) : Point →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun := alphaFree a
  map_add' x y := by cases a <;> rfl
  map_smul' c x := by cases a <;> rfl

private def alphaFreeCLM (a : Bool) : Point →L[ℂ] (Fin 2 → ℂ) :=
  (alphaFreeLM a).toContinuousLinearMap

private def alphaSectionLM (a : Bool) : (Fin 3 → ℂ) →ₗ[ℂ] (Point × ℂ) where
  toFun := alphaSection a
  map_add' z w := by
    cases a <;> apply Prod.ext
    · ext ⟨A, A'⟩; rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
    · ext ⟨A, A'⟩; rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
  map_smul' c z := by
    cases a <;> apply Prod.ext
    · ext ⟨A, A'⟩; rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
    · ext ⟨A, A'⟩; rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]

private def alphaSectionCLM (a : Bool) : (Fin 3 → ℂ) →L[ℂ] (Point × ℂ) :=
  (alphaSectionLM a).toContinuousLinearMap

private def alphaProjLM (a : Bool) : (Point × ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := alphaProj a
  map_add' p q := by
    ext i; fin_cases i <;> cases a <;> simp [alphaProj, alphaTrans, alphaU, alphaV]
  map_smul' c p := by
    ext i; fin_cases i <;> cases a <;> simp [alphaProj, alphaTrans, alphaU, alphaV]

private def alphaProjCLM (a : Bool) : (Point × ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  (alphaProjLM a).toContinuousLinearMap

private def toLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem alphaFree_alphaSection (a : Bool) (z : Fin 3 → ℂ) :
    alphaFree a (alphaSection a z).1 = 0 := by
  ext A; cases a <;> rcases sq_fin2_eq A with rfl | rfl <;>
    simp [alphaFree, alphaSection, alphaMkPoint, alphaU, alphaV]

private theorem alphaProj_alphaSection (a : Bool) (z : Fin 3 → ℂ) :
    alphaProj a (alphaSection a z) = z := by
  ext i; fin_cases i <;> cases a <;>
    simp [alphaProj, alphaSection, alphaTrans, alphaMkPoint, alphaU, alphaV]

private theorem alphaSection_alphaProj_of_free_zero (a : Bool) (p : Point × ℂ)
    (h0 : alphaFree a p.1 = 0) :
    alphaSection a (alphaProj a p) = p := by
  apply Prod.ext
  · ext ⟨A, A'⟩
    have hA : alphaFree a p.1 A = 0 := congrFun h0 A
    cases a <;> rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
      simp_all [alphaSection, alphaProj, alphaFree, alphaTrans, alphaMkPoint, alphaU, alphaV]
  · cases a <;> simp [alphaSection, alphaProj]

private theorem alphaSection_zero (a : Bool) (ζ : ℂ) :
    alphaSection a ![0, 0, ζ] = ((0 : Point), ζ) := by
  apply Prod.ext
  · ext ⟨A, A'⟩; cases a <;> rcases sq_fin2_eq A with rfl | rfl <;>
      rcases sq_fin2_eq A' with rfl | rfl <;> simp [alphaSection, alphaMkPoint]
  · cases a <;> simp [alphaSection]

private theorem alphaProj_zero (a : Bool) (ζ : ℂ) :
    alphaProj a ((0 : Point), ζ) = ![0, 0, ζ] := by
  ext i; fin_cases i <;> cases a <;> simp [alphaProj, alphaTrans, alphaU, alphaV]

private theorem norm_alphaFree_le (a : Bool) (x : Point) : ‖alphaFree a x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun A => ?_)
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem norm_alphaSection_fst_le (a : Bool) (z : Fin 3 → ℂ) :
    ‖(alphaSection a z).1‖ ≤ max ‖z 0‖ ‖z 1‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg (z 0)) (le_max_left _ _))).mpr
    (fun ⟨A, A'⟩ => ?_)
  cases a <;> rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
    simp [alphaSection, alphaMkPoint]

private theorem norm_le_norm_toLp2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i)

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

/-! ### Part 2: `ℙ¹` chart-swap pushforward and central values at `x = 0` -/

private theorem alphaPiLow_swap (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) (A' : SpinIndex) :
    alphaPiLow a ζ A' = ζ * alphaPiLow (!a) ζ⁻¹ A' := by
  cases a <;> rcases sq_fin2_eq A' with rfl | rfl <;>
    simp only [alphaPiLow, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Fin.isValue, one_ne_zero] <;> field_simp

private theorem alphaPiUp_swap (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) (A' : SpinIndex) :
    alphaPiUp a ζ A' = ζ * alphaPiUp (!a) ζ⁻¹ A' := by
  simp only [alphaPiUp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun B' _ => ?_)
  rw [alphaPiLow_swap a ζ hζ B']; ring

private theorem alphaSpaceVec_swap (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex)
    (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    alphaSpaceVec E a A p = p.2 • alphaSpaceVec E (!a) A (alphaChartSwap p) := by
  ext m
  simp only [alphaSpaceVec, alphaChartSwap, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs with h
  · rw [alphaPiUp_swap a p.2 hζ idx.2]; ring
  · ring

private theorem alphaSpinQuad_swap (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ)
    (hζ : ζ ≠ 0) :
    alphaSpinQuad B a ζ = ζ ^ 2 * alphaSpinQuad B (!a) ζ⁻¹ := by
  simp only [alphaSpinQuad, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun A' _ => Finset.sum_congr rfl (fun B' _ => ?_))
  rw [alphaPiLow_swap a ζ hζ A', alphaPiUp_swap a ζ hζ B']; ring

private theorem hasFDerivAt_alphaChartSwap (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    HasFDerivAt alphaChartSwap
      ((ContinuousLinearMap.fst ℂ Point ℂ).prod
        ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ Point ℂ)) p := by
  have h1 : HasFDerivAt (fun q : Point × ℂ => q.1) (ContinuousLinearMap.fst ℂ Point ℂ) p :=
    (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Point × ℂ => q.2⁻¹)
      ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ Point ℂ) p := by
    have hinv := (hasDerivAt_inv hζ).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
    have heq : ((ContinuousLinearMap.toSpanSingleton ℂ (-(p.2 ^ 2)⁻¹)).comp
        (ContinuousLinearMap.snd ℂ Point ℂ)) =
        ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ Point ℂ) := by
      apply ContinuousLinearMap.ext; intro v
      change v.2 • (-(p.2 ^ 2)⁻¹) = (-(p.2 ^ 2)⁻¹) * v.2
      rw [smul_eq_mul, mul_comm]
    change HasFDerivAt (fun q : Point × ℂ => q.2⁻¹) _ p at hinv
    rwa [heq] at hinv
  exact h1.prodMk h2

private theorem fderiv_alphaChartSwap_alphaField (h : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex)
    (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    fderiv ℂ alphaChartSwap p (alphaField h E a A p) =
      p.2 • alphaField h E (!a) A (alphaChartSwap p) := by
  rw [(hasFDerivAt_alphaChartSwap p hζ).fderiv]
  apply Prod.ext
  · exact alphaSpaceVec_swap E a A p hζ
  · change (-(p.2 ^ 2)⁻¹) * (alphaField h E a A p).2 =
      p.2 * (alphaField h E (!a) A (alphaChartSwap p)).2
    simp only [alphaField, alphaHorizLift]
    rw [alphaSpaceVec_swap E a A p hζ]
    have hlin : primedSpinConnDir h E p.1 (p.2 • alphaSpaceVec E (!a) A (alphaChartSwap p)) =
        p.2 • primedSpinConnDir h E p.1 (alphaSpaceVec E (!a) A (alphaChartSwap p)) := by
      ext r c
      simp only [primedSpinConnDir, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply,
        Matrix.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_); ring
    rw [hlin]
    have hquad_smul : ∀ (c : ℂ) (B : Matrix SpinIndex SpinIndex ℂ) (b : Bool) (z : ℂ),
        alphaSpinQuad (c • B) b z = c * alphaSpinQuad B b z := by
      intro c B b z
      simp only [alphaSpinQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun A' _ => Finset.sum_congr rfl (fun B' _ => ?_)); ring
    rw [hquad_smul, alphaSpinQuad_swap _ a p.2 hζ]
    have hsw1 : (alphaChartSwap p).1 = p.1 := rfl
    have hsw2 : (alphaChartSwap p).2 = p.2⁻¹ := rfl
    rw [hsw1, hsw2]
    cases a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      field_simp

private theorem alphaField_eq_linComb_norm (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (hdet : (alphaFreeMinor E a p).det ≠ 0) (C : SpinIndex) :
    alphaField h E a C p = ∑ B : SpinIndex, alphaFreeMinor E a p B C • alphaFieldNorm h E a B p := by
  have hinv : (alphaFreeMinor E a p)⁻¹ * alphaFreeMinor E a p = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  simp only [alphaFieldNorm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm (D : SpinIndex) :
      (∑ B : SpinIndex, (alphaFreeMinor E a p B C * (alphaFreeMinor E a p)⁻¹ D B) •
        alphaField h E a D p) =
      ((1 : Matrix SpinIndex SpinIndex ℂ) D C) • alphaField h E a D p := by
    rw [← Finset.sum_smul]
    congr 1
    have hDC : ((alphaFreeMinor E a p)⁻¹ * alphaFreeMinor E a p) D C =
        (1 : Matrix SpinIndex SpinIndex ℂ) D C := congrFun (congrFun hinv D) C
    rw [← hDC, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun B _ => mul_comm _ _)
  simp_rw [hterm]
  rw [Finset.sum_eq_single C]
  · simp
  · intro D _ hDC; simp [hDC]
  · intro hC; exact (hC (Finset.mem_univ C)).elim

private theorem fderiv_alphaChartSwap_alphaFieldNorm (h : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex)
    (p : Point × ℂ) (hζ : p.2 ≠ 0)
    (hdet : (alphaFreeMinor E (!a) (alphaChartSwap p)).det ≠ 0) :
    ∃ c₀ c₁ : ℂ,
      fderiv ℂ alphaChartSwap p (alphaFieldNorm h E a A p) =
        c₀ • alphaFieldNorm h E (!a) 0 (alphaChartSwap p) +
        c₁ • alphaFieldNorm h E (!a) 1 (alphaChartSwap p) := by
  have h1 : fderiv ℂ alphaChartSwap p (alphaFieldNorm h E a A p) =
      ∑ C : SpinIndex, ((alphaFreeMinor E a p)⁻¹ C A) •
        fderiv ℂ alphaChartSwap p (alphaField h E a C p) := by
    unfold alphaFieldNorm
    rw [map_sum]
    refine Finset.sum_congr rfl (fun C _ => map_smul _ _ _)
  rw [h1]
  simp_rw [fderiv_alphaChartSwap_alphaField h E a _ p hζ,
    alphaField_eq_linComb_norm h E (!a) (alphaChartSwap p) hdet,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Fin.sum_univ_two]
  simp only [← Finset.sum_smul]
  exact ⟨_, _, rfl⟩

private theorem alphaFieldNorm_at_zero (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (hE0 : E 0 = 1) (hB0 : ∀ m : Index, primedSpinConn h E 0 m = 0)
    (a : Bool) (ζ : ℂ) (A : SpinIndex) :
    alphaFieldNorm h E a A ((0 : Point), ζ) =
      (fun idx =>
        if idx.1 = A then
          if a then (if idx.2 = 0 then 1 else -ζ) else (if idx.2 = 0 then -ζ else 1)
        else 0,
       0) := by
  have hPiUp : ∀ A' : SpinIndex, alphaPiUp a ζ A' =
      if a then (if A' = 0 then -1 else ζ) else (if A' = 0 then -ζ else 1) := by
    intro A'
    cases a <;> rcases sq_fin2_eq A' with rfl | rfl <;>
      simp [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two]
  have hX (C : SpinIndex) : alphaSpaceVec E a C ((0 : Point), ζ) =
      fun idx => if idx.1 = C then alphaPiUp a ζ idx.2 else 0 := by
    simp only [alphaSpaceVec, hE0, Matrix.one_mulVec]
  have hMinor : alphaFreeMinor E a ((0 : Point), ζ) = if a then (-1) else (1) := by
    ext B C
    cases a <;> rcases sq_fin2_eq B with rfl | rfl <;> rcases sq_fin2_eq C with rfl | rfl <;>
      simp [alphaFreeMinor, alphaFree, alphaU, alphaV, hX, hPiUp]
  have hInv : (alphaFreeMinor E a ((0 : Point), ζ))⁻¹ = if a then (-1) else (1) := by
    rw [hMinor]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, inv_one]
    · simp only [↓reduceIte]
      have hneg : (-1 : Matrix SpinIndex SpinIndex ℂ) * (-1) = 1 := by simp
      exact Matrix.inv_eq_right_inv hneg
  have hBdir (v : Point) : primedSpinConnDir h E 0 v = 0 := by
    simp only [primedSpinConnDir, hB0, smul_zero, Finset.sum_const_zero]
  have hL2 (C : SpinIndex) : (alphaField h E a C ((0 : Point), ζ)).2 = 0 := by
    simp only [alphaField, alphaHorizLift, hBdir, alphaSpinQuad, Matrix.zero_apply, mul_zero,
      zero_mul, Finset.sum_const_zero]
  apply Prod.ext
  · ext ⟨B, B'⟩
    simp only [alphaFieldNorm, hInv]
    have hL1 (C : SpinIndex) : (alphaField h E a C ((0 : Point), ζ)).1 (B, B') =
        if B = C then alphaPiUp a ζ B' else 0 := by
      simp only [alphaField, alphaHorizLift, hX]
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hL1]
    cases a <;> rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq B with rfl | rfl <;>
      rcases sq_fin2_eq B' with rfl | rfl <;>
      simp [hPiUp]
  · simp only [alphaFieldNorm, Prod.snd_sum, Prod.smul_snd, hL2, smul_zero, Finset.sum_const_zero]

/-! ### Part 3: Free-coordinate linearity, stay radius, and central differential of `H` -/

private theorem free_linearity_on_ball (a : Bool) (r_fl : ℝ) (hr_fl : 0 < r_fl)
    (E₀ E₁ : Point × ℂ → Point × ℂ) (Ψ : (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (p : Point × ℂ)
    (hInit : Ψ 0 p = p)
    (hDeriv : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r_fl,
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ lam p)))
        lam)
    (hFree0 : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r_fl, alphaFree a (E₀ (Ψ lam p)).1 = Pi.single 0 1)
    (hFree1 : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r_fl, alphaFree a (E₁ (Ψ lam p)).1 = Pi.single 1 1)
    (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r_fl) :
    alphaFree a (Ψ lam p).1 = alphaFree a p.1 + lam := by
  let L : Point × ℂ →L[ℂ] (Fin 2 → ℂ) :=
    (alphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ)
  let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun mu => L (Ψ mu p) - mu
  have hfD (mu : Fin 2 → ℂ) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) r_fl) :
      HasFDerivAt f (0 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) mu := by
    have h1 := (L.hasFDerivAt.comp mu (hDeriv mu hmu)).sub (hasFDerivAt_id mu)
    have hzero : L.comp
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ mu p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ mu p))) -
        ContinuousLinearMap.id ℂ (Fin 2 → ℂ) = 0 := by
      apply ContinuousLinearMap.ext; intro v
      change L (v 0 • E₀ (Ψ mu p) + v 1 • E₁ (Ψ mu p)) - v = 0
      rw [map_add, map_smul, map_smul]
      change v 0 • alphaFree a (E₀ (Ψ mu p)).1 + v 1 • alphaFree a (E₁ (Ψ mu p)).1 - v = 0
      rw [hFree0 mu hmu, hFree1 mu hmu]
      ext i; rcases sq_fin2_eq i with rfl | rfl <;> simp
    change HasFDerivAt f _ mu at h1
    rwa [hzero] at h1
  have hconst := convex_is_const_of_hasFDerivAt_zero isOpen_ball (convex_ball (0 : Fin 2 → ℂ) r_fl)
    hfD hlam (mem_ball_self hr_fl)
  have h0 : f 0 = alphaFree a p.1 := by simp [f, L, alphaFreeCLM, alphaFreeLM, hInit]
  have heq : alphaFree a (Ψ lam p).1 - lam = alphaFree a p.1 := hconst.trans h0
  exact eq_add_of_sub_eq heq

private theorem H_deriv_at_zero (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (hE0 : E 0 = 1) (hB0 : ∀ m : Index, primedSpinConn h E 0 m = 0)
    (a : Bool) (r_fl : ℝ) (hr_fl : 0 < r_fl)
    (Ψ : (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (hΨAn : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2)
      (ball (0 : Fin 2 → ℂ) r_fl ×ˢ (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))))
    (hΨInit : ∀ p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2), Ψ 0 p = p)
    (hΨDeriv0 : ∀ p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2),
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 0 p) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 1 p))
        0)
    (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (7 / 2)) (dx : Point) (dζ : ℂ) :
    fderiv ℂ (fun p : Point × ℂ => alphaProj a (Ψ (-alphaFree a p.1) p)) ((0 : Point), ζ) (dx, dζ) =
      ![∑ A', dx (0, A') * alphaPiLow a ζ A', ∑ A', dx (1, A') * alphaPiLow a ζ A', dζ] := by
  let p₀ : Point × ℂ := ((0 : Point), ζ)
  have hp₀ : p₀ ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) := ⟨mem_ball_self hr_fl, hζ⟩
  let gCLM : Point × ℂ →L[ℂ] (Fin 2 → ℂ) × (Point × ℂ) :=
    (-((alphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ))).prod
      (ContinuousLinearMap.id ℂ (Point × ℂ))
  have hΨdiff : DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀) :=
    (hΨAn (0, p₀) ⟨mem_ball_self hr_fl, hp₀⟩).differentiableAt
  have hg0 : gCLM p₀ = (0, p₀) := by
    apply Prod.ext
    · ext A; cases a <;> simp [gCLM, alphaFreeCLM, alphaFreeLM, alphaFree, alphaU, alphaV, p₀]
    · rfl
  have hΨdiff' : HasFDerivAt (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2)
      (fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)) (gCLM p₀) := by
    rw [hg0]; exact hΨdiff.hasFDerivAt
  have hΨcomp : HasFDerivAt (fun p : Point × ℂ => alphaProj a (Ψ (-alphaFree a p.1) p))
      ((alphaProjCLM a).comp ((fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)).comp
        gCLM)) p₀ :=
    (alphaProjCLM a).hasFDerivAt.comp p₀ (hΨdiff'.comp p₀ (gCLM.hasFDerivAt (x := p₀)))
  rw [hΨcomp.fderiv]
  change alphaProj a (fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)
    (-alphaFree a dx, (dx, dζ))) = _
  have hsplit : (-alphaFree a dx, (dx, dζ)) =
      (-alphaFree a dx, ((0 : Point), (0 : ℂ))) + ((0 : Fin 2 → ℂ), (dx, dζ)) := by
    apply Prod.ext <;> simp
  rw [hsplit, map_add]
  have hFirst : fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)
      (-alphaFree a dx, ((0 : Point), (0 : ℂ))) =
      (-alphaFree a dx 0) • alphaFieldNorm h E a 0 p₀ +
      (-alphaFree a dx 1) • alphaFieldNorm h E a 1 p₀ := by
    have hinl : HasFDerivAt (fun mu : Fin 2 → ℂ => (mu, p₀))
        (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Point × ℂ)) 0 :=
      (hasFDerivAt_id (0 : Fin 2 → ℂ)).prodMk (hasFDerivAt_const p₀ 0)
    have hc := (hΨdiff.hasFDerivAt.comp 0 hinl).fderiv
    have hd := (hΨDeriv0 p₀ hp₀).fderiv
    exact congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => L (-alphaFree a dx)) (hc.symm.trans hd)
  have hSecond : fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)
      ((0 : Fin 2 → ℂ), (dx, dζ)) = (dx, dζ) := by
    have hinr : HasFDerivAt (fun p : Point × ℂ => ((0 : Fin 2 → ℂ), p))
        (ContinuousLinearMap.inr ℂ (Fin 2 → ℂ) (Point × ℂ)) p₀ :=
      (hasFDerivAt_const (0 : Fin 2 → ℂ) p₀).prodMk (hasFDerivAt_id p₀)
    have hc := (hΨdiff.hasFDerivAt.comp p₀ hinr).fderiv
    have hEqId : (fun p : Point × ℂ => Ψ 0 p) =ᶠ[𝓝 p₀] id := by
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp₀] with q hq
      exact hΨInit q hq
    have hId : fderiv ℂ (fun p : Point × ℂ => Ψ 0 p) p₀ = ContinuousLinearMap.id ℂ (Point × ℂ) := by
      simpa only [(hasFDerivAt_id p₀).fderiv] using (hEqId.fderiv (𝕜 := ℂ)).self_of_nhds
    exact congrArg (fun L : Point × ℂ →L[ℂ] Point × ℂ => L (dx, dζ)) (hc.symm.trans hId)
  rw [hFirst, hSecond, alphaFieldNorm_at_zero h E hE0 hB0 a ζ 0,
    alphaFieldNorm_at_zero h E hE0 hB0 a ζ 1]
  ext i
  fin_cases i <;> cases a <;>
    simp [alphaProj, alphaTrans, alphaFree, alphaU, alphaV, alphaPiLow, Fin.sum_univ_two] <;> ring

private theorem exists_atlas_stay_radius
    (r_fl : ℝ) (hr_fl : 0 < r_fl)
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (hΨCont : ∀ a, ContinuousOn (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) r_fl ×ˢ (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))))
    (hΨInit : ∀ a, ∀ p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2), Ψ a 0 p = p)
    (hHAn : ∀ a, AnalyticOnNhd ℂ (H a) (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)))
    (hdH0 : ∀ a (ζ : ℂ), ζ ∈ ball (0 : ℂ) (7 / 2) → (fderiv ℂ (H a) ((0 : Point), ζ) (0, 1)) 2 = 1) :
    ∃ rH : ℝ, 0 < rH ∧ 4 * rH ≤ r_fl ∧
      ∀ a : Bool,
        (∀ lam ∈ closedBall (0 : Fin 2 → ℂ) (2 * rH),
          ∀ p ∈ closedBall (0 : Point) rH ×ˢ closedBall (0 : ℂ) 2,
            Ψ a lam p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) ∧
        (∀ p ∈ closedBall (0 : Point) rH ×ˢ closedBall (0 : ℂ) 2,
          ‖(fderiv ℂ (H a) p (0, 1)) 2 - 1‖ < 1 / 2) := by
  let Ω_fl := ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)
  have hΩopen : IsOpen Ω_fl := isOpen_ball.prod isOpen_ball
  have hDomOpen : IsOpen (ball (0 : Fin 2 → ℂ) r_fl ×ˢ Ω_fl) := isOpen_ball.prod hΩopen
  have hLoc (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ closedBall (0 : ℂ) 2) :
      ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ r_fl ∧
        ∀ a : Bool,
          (∀ lam ∈ ball (0 : Fin 2 → ℂ) (3 * δ),
            ∀ p ∈ ball ((0 : Point), ζ₀) (2 * δ), Ψ a lam p ∈ Ω_fl) ∧
          (∀ p ∈ ball ((0 : Point), ζ₀) (2 * δ),
            ‖(fderiv ℂ (H a) p (0, 1)) 2 - 1‖ < 1 / 2) := by
    have hζ₀_lt : ‖ζ₀‖ < 7 / 2 := (mem_closedBall_zero_iff.mp hζ₀).trans_lt (by norm_num)
    have hp₀ : ((0 : Point), ζ₀) ∈ Ω_fl := ⟨mem_ball_self hr_fl, mem_ball_zero_iff.mpr hζ₀_lt⟩
    have hq₀ : ((0 : Fin 2 → ℂ), ((0 : Point), ζ₀)) ∈ ball (0 : Fin 2 → ℂ) r_fl ×ˢ Ω_fl :=
      ⟨mem_ball_self hr_fl, hp₀⟩
    have hOne (a : Bool) :
        ∃ δ : ℝ, 0 < δ ∧
          (∀ lam ∈ ball (0 : Fin 2 → ℂ) (3 * δ),
            ∀ p ∈ ball ((0 : Point), ζ₀) (2 * δ), Ψ a lam p ∈ Ω_fl) ∧
          (∀ p ∈ ball ((0 : Point), ζ₀) (2 * δ),
            ‖(fderiv ℂ (H a) p (0, 1)) 2 - 1‖ < 1 / 2) := by
      have hcΨ : ContinuousAt (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ a q.1 q.2)
          ((0 : Fin 2 → ℂ), ((0 : Point), ζ₀)) :=
        (hΨCont a).continuousAt (hDomOpen.mem_nhds hq₀)
      have hΨv : Ψ a 0 ((0 : Point), ζ₀) = ((0 : Point), ζ₀) := hΨInit a _ hp₀
      have hnΨ : ∀ᶠ q in 𝓝 ((0 : Fin 2 → ℂ), ((0 : Point), ζ₀)), Ψ a q.1 q.2 ∈ Ω_fl :=
        hcΨ (by show Ω_fl ∈ 𝓝 (Ψ a 0 ((0 : Point), ζ₀)); rw [hΨv]; exact hΩopen.mem_nhds hp₀)
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.eventually_nhds_iff.mp hnΨ
      have hcDH : ContinuousAt (fun p : Point × ℂ => (fderiv ℂ (H a) p (0, 1)) 2) ((0 : Point), ζ₀) := by
        have hc1 : ContinuousAt (fderiv ℂ (H a)) ((0 : Point), ζ₀) :=
          ((hHAn a).fderiv.continuousOn).continuousAt (hΩopen.mem_nhds hp₀)
        have hc2 : Continuous (fun L : Point × ℂ →L[ℂ] (Fin 3 → ℂ) => (L ((0 : Point), (1 : ℂ))) 2) :=
          (continuous_apply (2 : Fin 3)).comp
            (ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) ((0 : Point), (1 : ℂ))).continuous
        exact hc2.continuousAt.comp hc1
      have hnv : ∀ᶠ p in 𝓝 ((0 : Point), ζ₀), ‖(fderiv ℂ (H a) p (0, 1)) 2 - 1‖ < 1 / 2 := by
        have hopen : IsOpen {z : ℂ | ‖z - 1‖ < 1 / 2} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        exact hcDH (hopen.mem_nhds (by
          show ‖(fderiv ℂ (H a) ((0 : Point), ζ₀) (0, 1)) 2 - 1‖ < 1 / 2
          rw [hdH0 a ζ₀ (mem_ball_zero_iff.mpr hζ₀_lt), sub_self, norm_zero]; norm_num))
      obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.eventually_nhds_iff.mp hnv
      refine ⟨min (δ₁ / 3) (δ₂ / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
      · intro lam hlam p hp
        exact @hsub₁ (lam, p) (by
          rw [Prod.dist_eq, max_lt_iff]
          have h3 : 3 * min (δ₁ / 3) (δ₂ / 2) ≤ δ₁ := by linarith [min_le_left (δ₁ / 3) (δ₂ / 2)]
          have h2 : 2 * min (δ₁ / 3) (δ₂ / 2) ≤ δ₁ := by linarith [min_le_left (δ₁ / 3) (δ₂ / 2)]
          exact ⟨(mem_ball.mp hlam).trans_le h3, (mem_ball.mp hp).trans_le h2⟩)
      · intro p hp
        exact @hsub₂ p (by
          have h2 : 2 * min (δ₁ / 3) (δ₂ / 2) ≤ δ₂ := by linarith [min_le_right (δ₁ / 3) (δ₂ / 2)]
          exact (mem_ball.mp hp).trans_le h2)
    obtain ⟨δf, hδf, hΨf, hHf⟩ := hOne false
    obtain ⟨δt, hδt, hΨt, hHt⟩ := hOne true
    let δ := min (r_fl / 4) (min δf δt)
    have hδpos : 0 < δ := lt_min (by linarith) (lt_min hδf hδt)
    have hδle_f : δ ≤ δf := (min_le_right _ _).trans (min_le_left _ _)
    have hδle_t : δ ≤ δt := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδpos, by linarith [min_le_left (r_fl / 4) (min δf δt)], fun a => ?_⟩
    cases a
    · exact ⟨fun lam hlam p hp => hΨf lam (ball_subset_ball (by linarith) hlam)
        p (ball_subset_ball (by linarith) hp),
        fun p hp => hHf p (ball_subset_ball (by linarith) hp)⟩
    · exact ⟨fun lam hlam p hp => hΨt lam (ball_subset_ball (by linarith) hlam)
        p (ball_subset_ball (by linarith) hp),
        fun p hp => hHt p (ball_subset_ball (by linarith) hp)⟩
  classical
  let δloc : ℂ → ℝ := fun ζ₀ => if h : ζ₀ ∈ closedBall (0 : ℂ) 2 then (hLoc ζ₀ h).choose else 1
  have hδpos (ζ₀ : ℂ) : 0 < δloc ζ₀ := by
    dsimp only [δloc]; split_ifs with h
    · exact (hLoc ζ₀ h).choose_spec.1
    · exact zero_lt_one
  have hδspec (ζ₀ : ℂ) (h : ζ₀ ∈ closedBall (0 : ℂ) 2) :
      4 * δloc ζ₀ ≤ r_fl ∧
      ∀ a : Bool,
        (∀ lam ∈ ball (0 : Fin 2 → ℂ) (3 * δloc ζ₀),
          ∀ p ∈ ball ((0 : Point), ζ₀) (2 * δloc ζ₀), Ψ a lam p ∈ Ω_fl) ∧
        (∀ p ∈ ball ((0 : Point), ζ₀) (2 * δloc ζ₀),
          ‖(fderiv ℂ (H a) p (0, 1)) 2 - 1‖ < 1 / 2) := by
    dsimp only [δloc]; split_ifs
    exact (hLoc ζ₀ h).choose_spec.2
  obtain ⟨Sset, hSK, hSfin, hScov⟩ := (isCompact_closedBall (0 : ℂ) 2).elim_finite_subcover_image
    (c := fun ζ₀ : ℂ => ball ζ₀ (δloc ζ₀))
    (fun _ _ => isOpen_ball)
    (fun ζ₀ hζ₀ => mem_biUnion hζ₀ (mem_ball_self (hδpos ζ₀)))
  let S : Finset ℂ := hSfin.toFinset
  have hSne : S.Nonempty := by
    have h0U := hScov (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2))
    rw [mem_iUnion₂] at h0U
    obtain ⟨ζ₀, hζ₀, _⟩ := h0U
    exact ⟨ζ₀, hSfin.mem_toFinset.mpr hζ₀⟩
  let rH : ℝ := min (r_fl / 4) (S.inf' hSne δloc)
  have hrH_pos : 0 < rH := lt_min (by linarith) ((Finset.lt_inf'_iff hSne).mpr (fun ζ₀ _ => hδpos ζ₀))
  refine ⟨rH, hrH_pos, by linarith [min_le_left (r_fl / 4) (S.inf' hSne δloc)], fun a => ⟨?_, ?_⟩⟩
  · intro lam hlam p hp
    have hU := hScov hp.2
    rw [mem_iUnion₂] at hU
    obtain ⟨ζ₀, hζ₀, hp2⟩ := hU
    have hrle : rH ≤ δloc ζ₀ :=
      (min_le_right _ _).trans (Finset.inf'_le δloc (hSfin.mem_toFinset.mpr hζ₀))
    have hlamB : lam ∈ ball (0 : Fin 2 → ℂ) (3 * δloc ζ₀) :=
      mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hlam, hδpos ζ₀])
    have hpB : p ∈ ball ((0 : Point), ζ₀) (2 * δloc ζ₀) := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, (mem_ball.mp hp2).trans (by linarith [hδpos ζ₀])⟩
      rw [dist_zero_right]
      linarith [mem_closedBall_zero_iff.mp hp.1, hδpos ζ₀]
    exact ((hδspec ζ₀ (hSK hζ₀)).2 a).1 lam hlamB p hpB
  · intro p hp
    have hU := hScov hp.2
    rw [mem_iUnion₂] at hU
    obtain ⟨ζ₀, hζ₀, hp2⟩ := hU
    have hrle : rH ≤ δloc ζ₀ :=
      (min_le_right _ _).trans (Finset.inf'_le δloc (hSfin.mem_toFinset.mpr hζ₀))
    have hpB : p ∈ ball ((0 : Point), ζ₀) (2 * δloc ζ₀) := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, (mem_ball.mp hp2).trans (by linarith [hδpos ζ₀])⟩
      rw [dist_zero_right]
      linarith [mem_closedBall_zero_iff.mp hp.1, hδpos ζ₀]
    exact ((hδspec ζ₀ (hSK hζ₀)).2 a).2 p hpB

/-! ### Part 4: Compact-parent boxes, sublevel convexity, overlap constancy, and `IsHoloAtlas 3` -/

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

private theorem short_leaf_overlap_const
    (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (R₀ r rH : ℝ) (hrH_le_R₀ : rH ≤ R₀)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : (Fin 2 → ℂ) → Point × ℂ)
    (hHAn : AnalyticOnNhd ℂ (H (!a)) (ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2))
    (hdH_kill : ∀ p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2, ∀ A : SpinIndex,
      fderiv ℂ (H (!a)) p (alphaFieldNorm h E (!a) A p) = 0)
    (hDet : ∀ p : Point × ℂ, p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E (!a) p).det ≠ 0)
    (hΓCont : ContinuousOn Γ (ball (0 : Fin 2 → ℂ) (2 * r)))
    (hΓIn : ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γ lam).1 ∈ ball (0 : Point) rH ∧ (Γ lam).2 ∈ ball (0 : ℂ) 2)
    (hΓAng : ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γ lam).2 ≠ 0 ∧ (Γ lam).2⁻¹ ∈ ball (0 : ℂ) 2)
    (hΓDeriv : ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      HasFDerivAt Γ
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 0 (Γ lam)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 1 (Γ lam))) lam)
    (hConv : Convex ℝ {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
      ‖(WithLp.toLp 2 (Γ lam).1 : EuclideanSpace ℂ Index)‖ < r})
    (lam₁ lam₂ : Fin 2 → ℂ)
    (h1 : lam₁ ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (h1n : ‖(WithLp.toLp 2 (Γ lam₁).1 : EuclideanSpace ℂ Index)‖ < r)
    (h2 : lam₂ ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (h2n : ‖(WithLp.toLp 2 (Γ lam₂).1 : EuclideanSpace ℂ Index)‖ < r) :
    H (!a) (alphaChartSwap (Γ lam₁)) = H (!a) (alphaChartSwap (Γ lam₂)) := by
  let S_a : Set (Fin 2 → ℂ) := {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
    ‖(WithLp.toLp 2 (Γ lam).1 : EuclideanSpace ℂ Index)‖ < r}
  have hSopen : IsOpen S_a := by
    have hcont : ContinuousOn (fun lam : Fin 2 → ℂ =>
        ‖(WithLp.toLp 2 (Γ lam).1 : EuclideanSpace ℂ Index)‖) (ball (0 : Fin 2 → ℂ) (2 * r)) :=
      ((toLp2CLM.continuous.comp continuous_fst).comp_continuousOn hΓCont).norm
    exact hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio
  let F : (Fin 2 → ℂ) → Fin 3 → ℂ := fun lam => H (!a) (alphaChartSwap (Γ lam))
  have hFD (lam : Fin 2 → ℂ) (hlam : lam ∈ S_a) :
      HasFDerivAt F (0 : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ)) lam := by
    have hgin := hΓIn lam hlam.1
    have ⟨hne_l, hinv_l⟩ := hΓAng lam hlam.1
    have hsw_mem : alphaChartSwap (Γ lam) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨hgin.1, hinv_l⟩
    have hDsw := hasFDerivAt_alphaChartSwap (Γ lam) hne_l
    have hDH := (hHAn (alphaChartSwap (Γ lam)) hsw_mem).differentiableAt.hasFDerivAt
    have hcomp := hDH.comp lam (hDsw.comp lam (hΓDeriv lam hlam.1))
    have hdet : (alphaFreeMinor E (!a) (alphaChartSwap (Γ lam))).det ≠ 0 :=
      hDet (alphaChartSwap (Γ lam)) (ball_subset_ball hrH_le_R₀ hsw_mem.1)
        (ball_subset_ball (by norm_num) hsw_mem.2)
    have hzero : (fderiv ℂ (H (!a)) (alphaChartSwap (Γ lam))).comp
        ((fderiv ℂ alphaChartSwap (Γ lam)).comp
          ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (alphaFieldNorm h E a 0 (Γ lam)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (alphaFieldNorm h E a 1 (Γ lam)))) = 0 := by
      apply ContinuousLinearMap.ext; intro v
      change fderiv ℂ (H (!a)) (alphaChartSwap (Γ lam))
        (fderiv ℂ alphaChartSwap (Γ lam)
          (v 0 • alphaFieldNorm h E a 0 (Γ lam) +
            v 1 • alphaFieldNorm h E a 1 (Γ lam))) = 0
      rw [map_add, map_smul, map_smul]
      obtain ⟨c00, c01, hc0⟩ := fderiv_alphaChartSwap_alphaFieldNorm h E a 0 (Γ lam) hne_l hdet
      obtain ⟨c10, c11, hc1⟩ := fderiv_alphaChartSwap_alphaFieldNorm h E a 1 (Γ lam) hne_l hdet
      rw [hc0, hc1, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        map_add, map_smul, map_smul,
        hdH_kill _ hsw_mem 0, hdH_kill _ hsw_mem 1]
      simp
    rw [hDsw.fderiv] at hzero
    change HasFDerivAt F _ lam at hcomp
    rwa [hzero] at hcomp
  exact convex_is_const_of_hasFDerivAt_zero hSopen hConv hFD ⟨h1, h1n⟩ ⟨h2, h2n⟩

private theorem build_short_leaf_holo_atlas
    (r rH : ℝ)
    (U : Bool → Set (Fin 3 → ℂ))
    (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (hU_open : ∀ a, IsOpen (U a))
    (hHAn : ∀ a, AnalyticOnNhd ℂ (H a) (ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2))
    (hΓAn : ∀ a, AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (hΓ_in : ∀ a z, z ∈ U a → ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γ a lam z).1 ∈ ball (0 : Point) rH ∧ (Γ a lam z).2 ∈ ball (0 : ℂ) 2)
    (hH_Gamma : ∀ a z, z ∈ U a → ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), H a (Γ a lam z) = z)
    (hU_nonempty : ∀ a z, z ∈ U a → ∃ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r)
    (hO_diag : ∀ a, O a a = U a)
    (hφ_diag : ∀ a z, φ a a z = z)
    (hO_iff : ∀ a z, z ∈ O a (!a) ↔ z ∈ U a ∧
      ∃ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r ∧
        (Γ a lam z).2 ≠ 0 ∧ (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
        H (!a) (alphaChartSwap (Γ a lam z)) ∈ U (!a))
    (hO_angle : ∀ a z, z ∈ O a (!a) → ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      103 / 200 < ‖(Γ a lam z).2‖ ∧ (Γ a lam z).2 ≠ 0 ∧ (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2)
    (hφ_eq_any : ∀ a z, z ∈ O a (!a) → ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r →
      φ a (!a) z = H (!a) (alphaChartSwap (Γ a lam z)))
    (hO_mem_crit : ∀ a (p : Point × ℂ),
      ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
      p.2 ∈ ball (0 : ℂ) 2 → p.2 ≠ 0 → p.2⁻¹ ∈ ball (0 : ℂ) 2 →
      H a p ∈ U a → H (!a) (alphaChartSwap p) ∈ U (!a) →
      H a p ∈ O a (!a) ∧ φ a (!a) (H a p) = H (!a) (alphaChartSwap p)) :
    IsHoloAtlas 3 U O φ := by
  have hInv (a b : Bool) (z : Fin 3 → ℂ) (hz : z ∈ O a b) : φ b a (φ a b z) = z := by
    by_cases hab : a = b
    · subst hab; rw [hφ_diag, hφ_diag]
    · have hb : b = !a := bool_eq_not_of_ne hab
      subst hb
      obtain ⟨hzU, lam₀, hlam₀, hnorm₀, hne₀, hinv₀, hz'U⟩ := (hO_iff a z).mp hz
      rw [hφ_eq_any a z hz lam₀ hlam₀ hnorm₀]
      have hgin := hΓ_in a z hzU lam₀ hlam₀
      have hswap2 : alphaChartSwap (alphaChartSwap (Γ a lam₀ z)) = Γ a lam₀ z := by
        apply Prod.ext; · rfl
        · exact inv_inv _
      have hcrit := hO_mem_crit (!a) (alphaChartSwap (Γ a lam₀ z)) hnorm₀ hinv₀
        (inv_ne_zero hne₀) (by show (Γ a lam₀ z).2⁻¹⁻¹ ∈ ball 0 2; rw [inv_inv]; exact hgin.2) hz'U
        (by rw [Bool.not_not, hswap2, hH_Gamma a z hzU lam₀ hlam₀]; exact hzU)
      have h2 := hcrit.2
      rw [Bool.not_not, hswap2, hH_Gamma a z hzU lam₀ hlam₀] at h2
      exact h2
  refine ⟨hU_open, ?_, ?_, ?_, ?_, hInv, ?_, ?_⟩
  · -- Clause 2: O a b is open and subset of U a
    intro a b
    by_cases hab : a = b
    · subst hab; rw [hO_diag a]; exact ⟨hU_open a, Subset.rfl⟩
    · have hb : b = !a := bool_eq_not_of_ne hab
      subst hb
      refine ⟨?_, fun z hz => ((hO_iff a z).mp hz).1⟩
      rw [isOpen_iff_mem_nhds]
      intro z hz
      obtain ⟨hzU, lam₀, hlam₀, hnorm₀, hne₀, hinv₀, hz'U⟩ := (hO_iff a z).mp hz
      have hcΓ : ContinuousAt (fun w : Fin 3 → ℂ => Γ a lam₀ w) z :=
        (hΓAn a (lam₀, z) ⟨hlam₀, hzU⟩).continuousAt.comp (f := fun w : Fin 3 → ℂ => (lam₀, w))
          (continuousAt_const.prodMk continuousAt_id)
      have hcSw : ContinuousAt (fun w : Fin 3 → ℂ => alphaChartSwap (Γ a lam₀ w)) z :=
        (hasFDerivAt_alphaChartSwap (Γ a lam₀ z) hne₀).continuousAt.comp
          (f := fun w : Fin 3 → ℂ => Γ a lam₀ w) hcΓ
      have hgin := hΓ_in a z hzU lam₀ hlam₀
      have hsw_mem : alphaChartSwap (Γ a lam₀ z) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨hgin.1, hinv₀⟩
      have hcH : ContinuousAt (fun w : Fin 3 → ℂ => H (!a) (alphaChartSwap (Γ a lam₀ w))) z :=
        (hHAn (!a) (alphaChartSwap (Γ a lam₀ z)) hsw_mem).continuousAt.comp
          (f := fun w : Fin 3 → ℂ => alphaChartSwap (Γ a lam₀ w)) hcSw
      have hn1 := (hU_open a).mem_nhds hzU
      have hn2 := ((toLp2CLM.continuous.comp continuous_fst).continuousAt.comp hcΓ).norm
        (isOpen_Iio.mem_nhds hnorm₀)
      have hn3 := (continuous_snd.continuousAt.comp hcΓ) (isOpen_ne.mem_nhds hne₀)
      have hn4 := (continuous_snd.continuousAt.comp hcSw) (isOpen_ball.mem_nhds hinv₀)
      have hn5 := hcH ((hU_open (!a)).mem_nhds hz'U)
      filter_upwards [hn1, hn2, hn3, hn4, hn5] with w hw1 hw2 hw3 hw4 hw5
      exact (hO_iff a w).mpr ⟨hw1, lam₀, hlam₀, hw2, hw3, hw4, hw5⟩
  · -- Clause 3: diagonal
    intro a; exact ⟨hO_diag a, fun z _ => hφ_diag a z⟩
  · -- Clause 4: DifferentiableOn ℂ (φ a b) (O a b)
    intro a b
    by_cases hab : a = b
    · subst hab
      intro z _
      have heq : φ a a = id := funext (hφ_diag a)
      rw [heq]; exact differentiableAt_id.differentiableWithinAt
    · have hb : b = !a := bool_eq_not_of_ne hab
      subst hb
      intro z hz
      have hzU : z ∈ U a := ((hO_iff a z).mp hz).1
      obtain ⟨lam₀, hlam₀, hnorm₀⟩ := hU_nonempty a z hzU
      have ⟨_, hne₀, hinv₀⟩ := hO_angle a z hz lam₀ hlam₀
      have hgin := hΓ_in a z hzU lam₀ hlam₀
      have hsw_mem : alphaChartSwap (Γ a lam₀ z) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨hgin.1, hinv₀⟩
      have hIn2 : HasFDerivAt (fun w : Fin 3 → ℂ => (lam₀, w))
          (ContinuousLinearMap.inr ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) z :=
        (hasFDerivAt_const (𝕜 := ℂ) lam₀ z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z)
      have hdΓ : DifferentiableAt ℂ (fun w : Fin 3 → ℂ => Γ a lam₀ w) z := by
        have h0 := (hΓAn a (lam₀, z) ⟨hlam₀, hzU⟩).differentiableAt.hasFDerivAt.comp z hIn2
        exact h0.differentiableAt
      have hdSw : DifferentiableAt ℂ (fun w : Fin 3 → ℂ => alphaChartSwap (Γ a lam₀ w)) z :=
        ((hasFDerivAt_alphaChartSwap (Γ a lam₀ z) hne₀).comp z hdΓ.hasFDerivAt).differentiableAt
      have hdH : DifferentiableAt ℂ (fun w : Fin 3 → ℂ => H (!a) (alphaChartSwap (Γ a lam₀ w))) z :=
        ((hHAn (!a) (alphaChartSwap (Γ a lam₀ z)) hsw_mem).differentiableAt.hasFDerivAt.comp z
          hdSw.hasFDerivAt).differentiableAt
      have hnear : ∀ᶠ w in 𝓝[O a (!a)] z, φ a (!a) w = H (!a) (alphaChartSwap (Γ a lam₀ w)) := by
        have hnhd := ((toLp2CLM.continuous.comp continuous_fst).continuousAt.comp hdΓ.continuousAt).norm
          (isOpen_Iio.mem_nhds hnorm₀)
        filter_upwards [nhdsWithin_le_nhds hnhd, self_mem_nhdsWithin] with w hw1 hw2
        exact hφ_eq_any a w hw2 lam₀ hlam₀ hw1
      exact hdH.differentiableWithinAt.congr_of_eventuallyEq hnear
        (hφ_eq_any a z hz lam₀ hlam₀ hnorm₀)
  · -- Clause 5: MapsTo (φ a b) (O a b) (O b a)
    intro a b z hz
    by_cases hab : a = b
    · subst hab; rwa [hφ_diag]
    · have hb : b = !a := bool_eq_not_of_ne hab
      subst hb
      obtain ⟨hzU, lam₀, hlam₀, hnorm₀, hne₀, hinv₀, hz'U⟩ := (hO_iff a z).mp hz
      rw [hφ_eq_any a z hz lam₀ hlam₀ hnorm₀]
      have hgin := hΓ_in a z hzU lam₀ hlam₀
      have hswap2 : alphaChartSwap (alphaChartSwap (Γ a lam₀ z)) = Γ a lam₀ z := by
        apply Prod.ext; · rfl
        · exact inv_inv _
      have hcrit := hO_mem_crit (!a) (alphaChartSwap (Γ a lam₀ z)) hnorm₀ hinv₀
        (inv_ne_zero hne₀) (by show (Γ a lam₀ z).2⁻¹⁻¹ ∈ ball 0 2; rw [inv_inv]; exact hgin.2) hz'U
        (by rw [Bool.not_not, hswap2, hH_Gamma a z hzU lam₀ hlam₀]; exact hzU)
      simpa only [Bool.not_not] using hcrit.1
  · -- Clause 7: Cocycle on triple overlaps
    intro a b c z hz hφz
    by_cases hab : a = b
    · subst hab; rw [hφ_diag] at hφz ⊢; exact ⟨hφz, rfl⟩
    · by_cases hbc : b = c
      · subst hbc; exact ⟨hz, hφ_diag b _⟩
      · have hac : a = c := bool_eq_of_ne_ne hab hbc
        subst hac
        have hb : b = !a := bool_eq_not_of_ne hab
        subst hb
        have hzU : z ∈ U a := ((hO_iff a z).mp hz).1
        refine ⟨by rw [hO_diag a]; exact hzU, ?_⟩
        exact (hInv a (!a) z hz).trans (hφ_diag a z).symm
  · -- Clause 8: Closed-graph Hausdorff condition
    intro a b x hx y hy ⟨s, hs, hsx, hsy⟩
    by_cases hab : a = b
    · subst hab
      have heq : (fun m => φ a a (s m)) = s := funext (fun m => hφ_diag a (s m))
      rw [heq] at hsy
      exact ⟨by rw [hO_diag a]; exact hx, (hφ_diag a x).trans (tendsto_nhds_unique hsx hsy)⟩
    · have hb : b = !a := bool_eq_not_of_ne hab
      subst hb
      obtain ⟨lam₀, hlam₀, hnorm₀⟩ := hU_nonempty a x hx
      have hcΓ : ContinuousAt (fun w : Fin 3 → ℂ => Γ a lam₀ w) x :=
        (hΓAn a (lam₀, x) ⟨hlam₀, hx⟩).continuousAt.comp (f := fun w : Fin 3 → ℂ => (lam₀, w))
          (continuousAt_const.prodMk continuousAt_id)
      have hΓlim : Tendsto (fun m => Γ a lam₀ (s m)) atTop (𝓝 (Γ a lam₀ x)) :=
        hcΓ.tendsto.comp hsx
      have hnormEv : ∀ᶠ m in atTop,
          ‖(WithLp.toLp 2 (Γ a lam₀ (s m)).1 : EuclideanSpace ℂ Index)‖ < r :=
        ((toLp2CLM.continuous.comp continuous_fst).continuousAt.comp hcΓ).norm.tendsto.comp hsx
          (isOpen_Iio.mem_nhds hnorm₀)
      have hAngBound : ∀ᶠ m in atTop, 103 / 200 ≤ ‖(Γ a lam₀ (s m)).2‖ :=
        Eventually.of_forall (fun m => (hO_angle a (s m) (hs m) lam₀ hlam₀).1.le)
      have hAngLim : 103 / 200 ≤ ‖(Γ a lam₀ x).2‖ :=
        ge_of_tendsto ((continuous_snd.continuousAt.norm.tendsto).comp hΓlim) hAngBound
      have hne_x : (Γ a lam₀ x).2 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv_x : (Γ a lam₀ x).2⁻¹ ∈ ball (0 : ℂ) 2 := by
        rw [mem_ball_zero_iff, norm_inv]
        rw [inv_lt_comm₀ (norm_pos_iff.mpr hne_x) (by norm_num)]
        linarith
      have hgin_x := hΓ_in a x hx lam₀ hlam₀
      have hsw_x : alphaChartSwap (Γ a lam₀ x) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨hgin_x.1, hinv_x⟩
      have hcSw : ContinuousAt (fun w : Fin 3 → ℂ => alphaChartSwap (Γ a lam₀ w)) x :=
        (hasFDerivAt_alphaChartSwap (Γ a lam₀ x) hne_x).continuousAt.comp
          (f := fun w : Fin 3 → ℂ => Γ a lam₀ w) hcΓ
      have hcH : ContinuousAt (fun w : Fin 3 → ℂ => H (!a) (alphaChartSwap (Γ a lam₀ w))) x :=
        (hHAn (!a) (alphaChartSwap (Γ a lam₀ x)) hsw_x).continuousAt.comp
          (f := fun w : Fin 3 → ℂ => alphaChartSwap (Γ a lam₀ w)) hcSw
      have hHlim : Tendsto (fun m => H (!a) (alphaChartSwap (Γ a lam₀ (s m)))) atTop
          (𝓝 (H (!a) (alphaChartSwap (Γ a lam₀ x)))) := hcH.tendsto.comp hsx
      have hEqEv : (fun m => φ a (!a) (s m)) =ᶠ[atTop]
          (fun m => H (!a) (alphaChartSwap (Γ a lam₀ (s m)))) := by
        filter_upwards [hnormEv] with m hm
        exact hφ_eq_any a (s m) (hs m) lam₀ hlam₀ hm
      have hHy : H (!a) (alphaChartSwap (Γ a lam₀ x)) = y :=
        tendsto_nhds_unique (hHlim.congr' hEqEv.symm) hsy
      have hxO : x ∈ O a (!a) :=
        (hO_iff a x).mpr ⟨hx, lam₀, hlam₀, hnorm₀, hne_x, hinv_x, hHy.symm ▸ hy⟩
      exact ⟨hxO, (hφ_eq_any a x hxO lam₀ hlam₀ hnorm₀).trans hHy⟩

/-! ### Part 5: Main theorem (`S_e_2_short_leaf_atlas_v1`) -/

set_option maxHeartbeats 600000 in
/-- Main proof of Block SQ part 1 (`T_e_2_short_leaf_atlas`). -/
theorem S_e_2_short_leaf_atlas_v1
    (hInt : T_7_2_alpha_integrable)
    (hFlow : T_holo_commuting_flow_family)
    (hConv : T_e_2_sublevel_convex_2d) :
    T_e_2_short_leaf_atlas := by
  intro Λ h ρ E hNorm hRad hWeyl
  obtain ⟨-, hConn0, -, -, -, R₀, hR₀pos, hR₀ρ, hFields⟩ := hInt Λ h ρ E hNorm hRad hWeyl
  have hB0 : ∀ m : Index, primedSpinConn h E 0 m = 0 := fun m => (hConn0 m).2.1
  have hFlowOne (a : Bool) :=
    hFlow R₀ 4 (7 / 2) (alphaFieldNorm h E a 0) (alphaFieldNorm h E a 1)
      hR₀pos (by norm_num) (by norm_num)
      (fun p hp => ((hFields a p hp.1 hp.2).2.1 0).1)
      (fun p hp => ((hFields a p hp.1 hp.2).2.1 1).1)
      (fun p hp => (hFields a p hp.1 hp.2).2.2.1)
  obtain ⟨rf, Ψf, hrf, hrfR, hΨfAn, hΨfInit, hΨfProp, hΨfGrp⟩ := hFlowOne false
  obtain ⟨rt, Ψt, hrt, hrtR, hΨtAn, hΨtInit, hΨtProp, hΨtGrp⟩ := hFlowOne true
  let r_fl : ℝ := min rf rt
  have hr_fl : 0 < r_fl := lt_min hrf hrt
  have hr_fl_R₀ : r_fl ≤ R₀ := (min_le_left _ _).trans hrfR
  let Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ := fun a => if a then Ψt else Ψf
  have hΨAn (a : Bool) : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) r_fl ×ˢ (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))) := by
    cases a
    · exact hΨfAn.mono (prod_mono (ball_subset_ball (min_le_left _ _))
        (prod_mono (ball_subset_ball (min_le_left _ _)) subset_rfl))
    · exact hΨtAn.mono (prod_mono (ball_subset_ball (min_le_right _ _))
        (prod_mono (ball_subset_ball (min_le_right _ _)) subset_rfl))
  have hΨInit (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) :
      Ψ a 0 p = p := by
    cases a
    · exact hΨfInit p ⟨ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩
    · exact hΨtInit p ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩
  have hΨProp (a : Bool) (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r_fl)
      (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) :
      Ψ a lam p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4 ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ a mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 0 (Ψ a lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 1 (Ψ a lam p)))
        lam := by
    cases a
    · have h1 := hΨfProp lam (ball_subset_ball (min_le_left _ _) hlam) p
        ⟨ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩
      exact ⟨h1.1, h1.2.1⟩
    · have h1 := hΨtProp lam (ball_subset_ball (min_le_right _ _) hlam) p
        ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩
      exact ⟨h1.1, h1.2.1⟩
  have hΨGrp (a : Bool) (lam mu : Fin 2 → ℂ)
      (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r_fl) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) r_fl)
      (hsum : lam + mu ∈ ball (0 : Fin 2 → ℂ) r_fl)
      (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))
      (hΨp : Ψ a lam p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) :
      Ψ a mu (Ψ a lam p) = Ψ a (lam + mu) p := by
    cases a
    · exact hΨfGrp lam mu (ball_subset_ball (min_le_left _ _) hlam)
        (ball_subset_ball (min_le_left _ _) hmu) (ball_subset_ball (min_le_left _ _) hsum)
        p ⟨ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩
        ⟨ball_subset_ball (min_le_left _ _) hΨp.1, hΨp.2⟩
    · exact hΨtGrp lam mu (ball_subset_ball (min_le_right _ _) hlam)
        (ball_subset_ball (min_le_right _ _) hmu) (ball_subset_ball (min_le_right _ _) hsum)
        p ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩
        ⟨ball_subset_ball (min_le_right _ _) hΨp.1, hΨp.2⟩
  have hFreeLin (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))
      (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r_fl) :
      alphaFree a (Ψ a lam p).1 = alphaFree a p.1 + lam :=
    free_linearity_on_ball a r_fl hr_fl (alphaFieldNorm h E a 0) (alphaFieldNorm h E a 1) (Ψ a) p
      (hΨInit a p hp)
      (fun mu hmu => (hΨProp a mu hmu p hp).2)
      (fun mu hmu => ((hFields a _ (hΨProp a mu hmu p hp).1.1 (hΨProp a mu hmu p hp).1.2).2.1 0).2.1)
      (fun mu hmu => ((hFields a _ (hΨProp a mu hmu p hp).1.1 (hΨProp a mu hmu p hp).1.2).2.1 1).2.1)
      lam hlam
  -- Define H and Γ
  let H : Bool → Point × ℂ → Fin 3 → ℂ := fun a p => alphaProj a (Ψ a (-alphaFree a p.1) p)
  let Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ := fun a lam z => Ψ a lam (alphaSection a z)
  have hHAn_fl (a : Bool) : AnalyticOnNhd ℂ (H a) (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) := by
    intro p hp
    let gCLM : Point × ℂ →L[ℂ] (Fin 2 → ℂ) × (Point × ℂ) :=
      (-((alphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ))).prod
        (ContinuousLinearMap.id ℂ (Point × ℂ))
    have hnf : -alphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) r_fl := by
      rw [mem_ball_zero_iff, norm_neg]
      exact (norm_alphaFree_le a p.1).trans_lt (mem_ball_zero_iff.mp hp.1)
    have h1 : AnalyticAt ℂ (fun q : Point × ℂ => Ψ a (-alphaFree a q.1) q) p :=
      (hΨAn a (-alphaFree a p.1, p) ⟨hnf, hp⟩).comp
        (f := fun q : Point × ℂ => (-alphaFree a q.1, q)) (x := p) (gCLM.analyticAt p)
    exact ((alphaProjCLM a).analyticAt (Ψ a (-alphaFree a p.1) p)).comp
      (f := fun q : Point × ℂ => Ψ a (-alphaFree a q.1) q) (x := p) h1
  have hH0 (a : Bool) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (7 / 2)) :
      H a ((0 : Point), ζ) = ![0, 0, ζ] := by
    have hf0 : -alphaFree a (0 : Point) = 0 := by
      ext A; cases a <;> simp [alphaFree, alphaU, alphaV]
    dsimp only [H]
    rw [hf0, hΨInit a ((0 : Point), ζ) ⟨mem_ball_self hr_fl, hζ⟩, alphaProj_zero]
  have hdH0 (a : Bool) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (7 / 2)) (dx : Point) (dζ : ℂ) :
      fderiv ℂ (H a) ((0 : Point), ζ) (dx, dζ) =
        ![∑ A', dx (0, A') * alphaPiLow a ζ A', ∑ A', dx (1, A') * alphaPiLow a ζ A', dζ] :=
    H_deriv_at_zero h E hRad.1 hB0 a r_fl hr_fl (Ψ a) (hΨAn a) (hΨInit a)
      (fun p hp => by
        have h1 := (hΨProp a 0 (mem_ball_self hr_fl) p hp).2
        rwa [hΨInit a p hp] at h1)
      ζ hζ dx dζ
  have hdH0_2 (a : Bool) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (7 / 2)) :
      (fderiv ℂ (H a) ((0 : Point), ζ) (0, 1)) 2 = 1 := by
    rw [hdH0 a ζ hζ 0 1]; simp
  -- Step 1: stay radius rH
  obtain ⟨rH, hrH_pos, h4rH, hStay⟩ := exists_atlas_stay_radius r_fl hr_fl Ψ H
    (fun a => (hΨAn a).continuousOn) hΨInit hHAn_fl hdH0_2
  have hrH_lt_rfl : rH < r_fl := by linarith
  have hrH_le_R₀ : rH ≤ R₀ := hrH_lt_rfl.le.trans hr_fl_R₀
  have hDomH (a : Bool) : ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 ⊆
      ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) :=
    prod_mono (ball_subset_ball hrH_lt_rfl.le) (ball_subset_ball (by norm_num))
  -- Exact properties of H and Γ on ball 0 rH × ball 0 2
  have hH_inv_flow (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2)
      (mu : Fin 2 → ℂ) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) rH) :
      H a (Ψ a mu p) = H a p := by
    have hmu2 : mu ∈ closedBall (0 : Fin 2 → ℂ) (2 * rH) :=
      mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hmu])
    have hpC : p ∈ closedBall (0 : Point) rH ×ˢ closedBall (0 : ℂ) 2 :=
      ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩
    have hΨm : Ψ a mu p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) := (hStay a).1 mu hmu2 p hpC
    have hfp : ‖alphaFree a p.1‖ < rH :=
      (norm_alphaFree_le a p.1).trans_lt (mem_ball_zero_iff.mp hp.1)
    have hlin := hFreeLin a p (hDomH a hp) mu (ball_subset_ball hrH_lt_rfl.le hmu)
    dsimp only [H]
    rw [hlin]
    have hsum_ball : mu + -(alphaFree a p.1 + mu) ∈ ball (0 : Fin 2 → ℂ) r_fl := by
      have heq : mu + -(alphaFree a p.1 + mu) = -alphaFree a p.1 := by abel
      rw [heq, mem_ball_zero_iff, norm_neg]; linarith
    have hneg_ball : -(alphaFree a p.1 + mu) ∈ ball (0 : Fin 2 → ℂ) r_fl := by
      rw [mem_ball_zero_iff, norm_neg]
      have htri := norm_add_le (alphaFree a p.1) mu
      linarith [mem_ball_zero_iff.mp hmu]
    have hgrp := hΨGrp a mu (-(alphaFree a p.1 + mu))
      (ball_subset_ball hrH_lt_rfl.le hmu) hneg_ball hsum_ball p (hDomH a hp) hΨm
    have heq : mu + -(alphaFree a p.1 + mu) = -alphaFree a p.1 := by abel
    rw [hgrp, heq]
  have hdH_kill (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2)
      (A : SpinIndex) :
      fderiv ℂ (H a) p (alphaFieldNorm h E a A p) = 0 := by
    have hconst : (fun mu : Fin 2 → ℂ => H a (Ψ a mu p)) =ᶠ[𝓝 (0 : Fin 2 → ℂ)] (fun _ => H a p) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrH_pos)] with mu hmu
      exact hH_inv_flow a p hp mu hmu
    have hfd0 : fderiv ℂ (fun mu : Fin 2 → ℂ => H a (Ψ a mu p)) 0 = 0 := by
      have h1 := (hconst.fderiv (𝕜 := ℂ)).self_of_nhds
      rw [h1, (hasFDerivAt_const (H a p) (0 : Fin 2 → ℂ)).fderiv]
    have hDΨ := (hΨProp a 0 (mem_ball_self hr_fl) p (hDomH a hp)).2
    rw [hΨInit a p (hDomH a hp)] at hDΨ
    have hDH' : HasFDerivAt (H a) (fderiv ℂ (H a) p) (Ψ a 0 p) := by
      rw [hΨInit a p (hDomH a hp)]
      exact (hHAn_fl a p (hDomH a hp)).differentiableAt.hasFDerivAt
    have hcomp := (hDH'.comp (0 : Fin 2 → ℂ) hDΨ).fderiv
    have hev := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single A (1 : ℂ)))
      (hcomp.symm.trans hfd0)
    change fderiv ℂ (H a) p
      (((Pi.single A (1 : ℂ) : Fin 2 → ℂ) 0) • alphaFieldNorm h E a 0 p +
        ((Pi.single A (1 : ℂ) : Fin 2 → ℂ) 1) • alphaFieldNorm h E a 1 p) = 0 at hev
    rcases sq_fin2_eq A with rfl | rfl <;> simpa using hev
  have hGamma_H (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2) :
      Γ a (alphaFree a p.1) (H a p) = p := by
    have hfp : ‖alphaFree a p.1‖ < rH :=
      (norm_alphaFree_le a p.1).trans_lt (mem_ball_zero_iff.mp hp.1)
    have hneg2 : -alphaFree a p.1 ∈ closedBall (0 : Fin 2 → ℂ) (2 * rH) :=
      mem_closedBall_zero_iff.mpr (by rw [norm_neg]; linarith)
    have hpC : p ∈ closedBall (0 : Point) rH ×ˢ closedBall (0 : ℂ) 2 :=
      ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩
    have hs_mem : Ψ a (-alphaFree a p.1) p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) :=
      (hStay a).1 _ hneg2 p hpC
    have hs_free : alphaFree a (Ψ a (-alphaFree a p.1) p).1 = 0 := by
      rw [hFreeLin a p (hDomH a hp) (-alphaFree a p.1)
        (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))]
      exact add_neg_cancel _
    have hs_eq : alphaSection a (H a p) = Ψ a (-alphaFree a p.1) p :=
      alphaSection_alphaProj_of_free_zero a _ hs_free
    dsimp only [Γ]
    rw [hs_eq]
    have hgrp := hΨGrp a (-alphaFree a p.1) (alphaFree a p.1)
      (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))
      (mem_ball_zero_iff.mpr (by linarith))
      (by rw [neg_add_cancel]; exact mem_ball_self hr_fl)
      p (hDomH a hp) hs_mem
    rw [hgrp, neg_add_cancel, hΨInit a p (hDomH a hp)]
  -- Step 2: Uniform compact-parent derivative bounds on K_H and K_Γ
  let K_H : Set (Point × ℂ) := closedBall (0 : Point) (rH / 2) ×ˢ closedBall (0 : ℂ) 2
  have hK_H_comp : IsCompact K_H := (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
  have hK_H_conv : Convex ℝ K_H := (convex_closedBall 0 _).prod (convex_closedBall 0 _)
  have hK_H_sub : K_H ⊆ ball (0 : Point) rH ×ˢ ball (0 : ℂ) (7 / 2) :=
    prod_mono (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by norm_num))
  have hBoundH (a : Bool) : ∃ M : ℝ, ∀ p ∈ K_H, ‖fderiv ℂ (H a) p‖ ≤ M := by
    have hcont : ContinuousOn (fun p => ‖fderiv ℂ (H a) p‖) K_H :=
      ((hHAn_fl a).fderiv.continuousOn.mono
        (hK_H_sub.trans (prod_mono (ball_subset_ball hrH_lt_rfl.le) subset_rfl))).norm
    obtain ⟨M, hM⟩ := hK_H_comp.exists_bound_of_continuousOn hcont
    exact ⟨M, fun p hp => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM p hp⟩
  obtain ⟨MHf, hMHf⟩ := hBoundH false
  obtain ⟨MHt, hMHt⟩ := hBoundH true
  let M_H : ℝ := max 1 (max MHf MHt)
  have hMH_ge1 : 1 ≤ M_H := le_max_left _ _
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
  have hΓAn_U (a : Bool) : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) U_Γ := by
    intro ⟨lam, z⟩ ⟨hlam, hz0, hz1, hz2⟩
    let inCLM : (Fin 2 → ℂ) × (Fin 3 → ℂ) →L[ℂ] (Fin 2 → ℂ) × (Point × ℂ) :=
      ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) (alphaSectionCLM a)
    have hs1 : (alphaSection a z).1 ∈ ball (0 : Point) r_fl :=
      mem_ball_zero_iff.mpr ((norm_alphaSection_fst_le a z).trans_lt (max_lt hz0 hz1))
    have hs2 : (alphaSection a z).2 ∈ ball (0 : ℂ) (7 / 2) := by
      cases a <;> simpa [alphaSection] using hz2
    exact (hΨAn a (lam, alphaSection a z) ⟨hlam, hs1, hs2⟩).comp
      (f := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (q.1, alphaSection a q.2))
      (x := (lam, z)) (inCLM.analyticAt (lam, z))
  have hBoundΓ (a : Bool) :
      ∃ M₁ M₂ C₂ : ℝ, ∀ q ∈ K_Γ,
        ‖fderiv ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ a w.1 w.2).1) q‖ ≤ M₁ ∧
        ‖fderiv ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ a w.1 w.2).2) q‖ ≤ M₂ ∧
        ‖fderiv ℂ (fderiv ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => toLp2CLM (Γ a w.1 w.2).1)) q‖ ≤ C₂ := by
    have hA1 : AnalyticOnNhd ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ a w.1 w.2).1) U_Γ :=
      fun w hw => ((ContinuousLinearMap.fst ℂ Point ℂ).analyticAt (Γ a w.1 w.2)).comp
        (f := fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a w.1 w.2) (x := w) (hΓAn_U a w hw)
    have hA2 : AnalyticOnNhd ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ a w.1 w.2).2) U_Γ :=
      fun w hw => ((ContinuousLinearMap.snd ℂ Point ℂ).analyticAt (Γ a w.1 w.2)).comp
        (f := fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a w.1 w.2) (x := w) (hΓAn_U a w hw)
    have hA3 : AnalyticOnNhd ℂ (fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => toLp2CLM (Γ a w.1 w.2).1) U_Γ :=
      fun w hw => (toLp2CLM.analyticAt (Γ a w.1 w.2).1).comp
        (f := fun w : (Fin 2 → ℂ) × (Fin 3 → ℂ) => (Γ a w.1 w.2).1) (x := w) (hA1 w hw)
    obtain ⟨M₁, hM₁⟩ := hK_Γ_comp.exists_bound_of_continuousOn
      ((hA1.fderiv.continuousOn.mono hK_Γ_sub).norm)
    obtain ⟨M₂, hM₂⟩ := hK_Γ_comp.exists_bound_of_continuousOn
      ((hA2.fderiv.continuousOn.mono hK_Γ_sub).norm)
    obtain ⟨C₂, hC₂⟩ := hK_Γ_comp.exists_bound_of_continuousOn
      ((hA3.fderiv.fderiv.continuousOn.mono hK_Γ_sub).norm)
    refine ⟨M₁, M₂, C₂, fun q hq => ⟨?_, ?_, ?_⟩⟩
    · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM₁ q hq
    · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM₂ q hq
    · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hC₂ q hq
  obtain ⟨M1f, M2f, C2f, hBf⟩ := hBoundΓ false
  obtain ⟨M1t, M2t, C2t, hBt⟩ := hBoundΓ true
  let M_Γ : ℝ := max 1 (max M1f M1t)
  let M_ang : ℝ := max 1 (max M2f M2t)
  let C_2 : ℝ := max 1 (max C2f C2t)
  have hMΓ_ge1 : 1 ≤ M_Γ := le_max_left _ _
  have hMang_ge1 : 1 ≤ M_ang := le_max_left _ _
  have hC2_ge1 : 1 ≤ C_2 := le_max_left _ _
  have hΓ_lip1 (a : Bool) (lam : Fin 2 → ℂ) (hlam : ‖lam‖ ≤ rH / 2)
      (z : Fin 3 → ℂ) (hz : z ∈ Zbox) :
      ‖(Γ a lam z).1‖ ≤ M_Γ * max ‖lam‖ (max ‖z 0‖ ‖z 1‖) := by
    have hq1 : (lam, z) ∈ K_Γ := ⟨mem_closedBall_zero_iff.mpr hlam, hz⟩
    have hq0 : ((0 : Fin 2 → ℂ), ![0, 0, z 2]) ∈ K_Γ := by
      refine ⟨mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith), ?_, ?_, ?_⟩ <;>
        simp [hz.2.2] <;> linarith
    have hΓ0 : (Γ a 0 ![0, 0, z 2]).1 = 0 := by
      dsimp only [Γ]
      rw [alphaSection_zero, hΨInit a ((0 : Point), z 2)
        ⟨mem_ball_self hr_fl, mem_ball_zero_iff.mpr (by linarith [hz.2.2])⟩]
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
      (z : Fin 3 → ℂ) (hz : z ∈ Zbox) :
      ‖(Γ a lam z).2 - z 2‖ ≤ M_ang * ‖lam‖ := by
    have hq1 : (lam, z) ∈ K_Γ := ⟨mem_closedBall_zero_iff.mpr hlam, hz⟩
    have hq0 : ((0 : Fin 2 → ℂ), z) ∈ K_Γ :=
      ⟨mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith), hz⟩
    have hΓ0 : (Γ a 0 z).2 = z 2 := by
      dsimp only [Γ]
      have hs : alphaSection a z ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) :=
        ⟨mem_ball_zero_iff.mpr ((norm_alphaSection_fst_le a z).trans_lt
          (max_lt (by linarith [hz.1]) (by linarith [hz.2.1]))),
          by cases a <;> simpa [alphaSection] using (by linarith [hz.2.2] : ‖z 2‖ < 7 / 2)⟩
      rw [hΨInit a _ hs]; cases a <;> rfl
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
  -- Step 3: Choose r > 0 and define U, O, φ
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
  let U : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z : Fin 3 → ℂ | ‖z 0‖ < R_w ∧ ‖z 1‖ < R_w ∧ ‖z 2‖ < 3 / 2 ∧
      ∃ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r}
  have hU_Zbox (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) : z ∈ Zbox :=
    ⟨hz.1.le.trans hRw_le, hz.2.1.le.trans hRw_le, by linarith [hz.2.2.1]⟩
  have hU_sec (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) :
      (alphaSection a z).1 ∈ ball (0 : Point) rH ∧ (alphaSection a z).2 ∈ ball (0 : ℂ) 2 := by
    refine ⟨mem_ball_zero_iff.mpr ((norm_alphaSection_fst_le a z).trans_lt
      (max_lt (by linarith [hz.1]) (by linarith [hz.2.1]))), ?_⟩
    cases a <;> simpa [alphaSection] using (by linarith [hz.2.2.1] : ‖z 2‖ < 2)
  have hΓ_in (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam : Fin 2 → ℂ)
      (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      (Γ a lam z).1 ∈ ball (0 : Point) rH ∧ (Γ a lam z).2 ∈ ball (0 : ℂ) 2 := by
    have hlam' : ‖lam‖ < 2 * r := mem_ball_zero_iff.mp hlam
    have h1 := hΓ_lip1 a lam (by linarith) z (hU_Zbox a z hz)
    have hmax : max ‖lam‖ (max ‖z 0‖ ‖z 1‖) ≤ R_w :=
      max_le (by linarith) (max_le hz.1.le hz.2.1.le)
    have h2 := hΓ_lip2 a lam (by linarith) z (hU_Zbox a z hz)
    have hsub := norm_add_le ((Γ a lam z).2 - z 2) (z 2)
    rw [sub_add_cancel] at hsub
    refine ⟨mem_ball_zero_iff.mpr (h1.trans_lt ((mul_le_mul_of_nonneg_left hmax (by linarith)).trans_lt hMΓ_Rw)),
      mem_ball_zero_iff.mpr ?_⟩
    have : M_ang * ‖lam‖ < 1 / 16 := by nlinarith
    linarith [hz.2.2.1]
  have hΓ_free (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam : Fin 2 → ℂ)
      (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      alphaFree a (Γ a lam z).1 = lam := by
    have hs := hU_sec a z hz
    have hlin := hFreeLin a (alphaSection a z) (hDomH a ⟨hs.1, hs.2⟩) lam
      (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam]))
    rw [alphaFree_alphaSection, zero_add] at hlin
    exact hlin
  have hH_Gamma (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam : Fin 2 → ℂ)
      (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      H a (Γ a lam z) = z := by
    have hs := hU_sec a z hz
    have hgin := hΓ_in a z hz lam hlam
    have hfr := hΓ_free a z hz lam hlam
    dsimp only [H, Γ]
    rw [hfr]
    have hlam' : ‖lam‖ < r_fl := by linarith [mem_ball_zero_iff.mp hlam]
    have hgrp := hΨGrp a lam (-lam)
      (mem_ball_zero_iff.mpr hlam')
      (mem_ball_zero_iff.mpr (by rwa [norm_neg]))
      (by rw [add_neg_cancel]; exact mem_ball_self hr_fl)
      (alphaSection a z) (hDomH a ⟨hs.1, hs.2⟩) (hDomH a hgin)
    rw [hgrp, add_neg_cancel, hΨInit a _ (hDomH a ⟨hs.1, hs.2⟩), alphaProj_alphaSection]
  have hU_open (a : Bool) : IsOpen (U a) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨hz0, hz1, hz2, lam₀, hlam₀, hnorm⟩ := hz
    have hopenBox : IsOpen {w : Fin 3 → ℂ | ‖w 0‖ < R_w ∧ ‖w 1‖ < R_w ∧ ‖w 2‖ < 3 / 2} :=
      (isOpen_lt (continuous_apply (0 : Fin 3)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (1 : Fin 3)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (2 : Fin 3)).norm continuous_const))
    have hcont : ContinuousAt (fun w : Fin 3 → ℂ =>
        ‖(WithLp.toLp 2 (Γ a lam₀ w).1 : EuclideanSpace ℂ Index)‖) z := by
      have hU_mem : (lam₀, z) ∈ U_Γ := ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam₀]),
        by linarith, by linarith, by linarith⟩
      have hc1 : ContinuousAt (fun w : Fin 3 → ℂ => Γ a lam₀ w) z :=
        (hΓAn_U a (lam₀, z) hU_mem).continuousAt.comp (f := fun w : Fin 3 → ℂ => (lam₀, w))
          (continuousAt_const.prodMk continuousAt_id)
      exact ((toLp2CLM.continuous.comp continuous_fst).continuousAt.comp hc1).norm
    have hnhd1 := hopenBox.mem_nhds ⟨hz0, hz1, hz2⟩
    have hnhd2 := hcont (isOpen_Iio.mem_nhds hnorm)
    filter_upwards [hnhd1, hnhd2] with w hw1 hw2
    exact ⟨hw1.1, hw1.2.1, hw1.2.2, lam₀, hlam₀, hw2⟩
  have hSublevelConv (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) :
      Convex ℝ {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
        ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r} ∧
      IsPreconnected {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
        ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r} :=
    short_leaf_sublevel_convex hConv a r rH r_fl R_w M_Γ C_2 hr_pos h2r_le hRw_le hrH_lt_rfl
      hMΓ_ge1 hC2_ge1 h2r_Rw hConv_margin (Γ a) (hΓAn_U a) z hz.1 hz.2.1 hz.2.2.1
      (fun lam hlam => hΓ_lip1 a lam hlam z (hU_Zbox a z hz))
      (fun lam hlam => hΓ_free a z hz lam hlam)
      (fun lam hlam => by
        have hqK : (lam, z) ∈ K_Γ := ⟨mem_closedBall_zero_iff.mpr hlam, hU_Zbox a z hz⟩
        cases a
        · exact (hBf (lam, z) hqK).2.2.trans ((le_max_left C2f C2t).trans (le_max_right 1 _))
        · exact (hBt (lam, z) hqK).2.2.trans ((le_max_right C2f C2t).trans (le_max_right 1 _)))
  -- Step 4: Overlap sets O, transition maps φ, and IsHoloAtlas 3
  let O : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    if a = b then U a
    else {z ∈ U a | ∃ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r ∧
      (Γ a lam z).2 ≠ 0 ∧ (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
      H (!a) (alphaChartSwap (Γ a lam z)) ∈ U (!a)}
  have hO_iff (a : Bool) (z : Fin 3 → ℂ) :
      z ∈ O a (!a) ↔ z ∈ U a ∧
        ∃ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
          ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r ∧
          (Γ a lam z).2 ≠ 0 ∧ (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
          H (!a) (alphaChartSwap (Γ a lam z)) ∈ U (!a) := by
    have hne : a ≠ !a := by cases a <;> decide
    dsimp only [O]; simp [hne]
  have hO_angle (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ O a (!a))
      (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      103 / 200 < ‖(Γ a lam z).2‖ ∧ (Γ a lam z).2 ≠ 0 ∧ (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2 := by
    obtain ⟨hzU, lam₀, hlam₀, hnorm₀, hne₀, hinv₀, hz'U⟩ := (hO_iff a z).mp hz
    have hx₀ : ‖(Γ a lam₀ z).1‖ < r := (norm_le_norm_toLp2 _).trans_lt hnorm₀
    have hH_d := hH_lip (!a) (Γ a lam₀ z).1 (by linarith) (Γ a lam₀ z).2⁻¹
      (mem_ball_zero_iff.mp hinv₀).le
    have hH2 : ‖(H (!a) (alphaChartSwap (Γ a lam₀ z))) 2 - (Γ a lam₀ z).2⁻¹‖ ≤ M_H * ‖(Γ a lam₀ z).1‖ :=
      (norm_le_pi_norm (H (!a) (alphaChartSwap (Γ a lam₀ z)) - ![0, 0, (Γ a lam₀ z).2⁻¹]) 2).trans hH_d
    have hinv_lt : ‖(Γ a lam₀ z).2⁻¹‖ < 25 / 16 := by
      have htri := norm_sub_le (H (!a) (alphaChartSwap (Γ a lam₀ z)) 2)
        (H (!a) (alphaChartSwap (Γ a lam₀ z)) 2 - (Γ a lam₀ z).2⁻¹)
      rw [sub_sub_cancel] at htri
      have hMHx : M_H * ‖(Γ a lam₀ z).1‖ < 1 / 16 := by nlinarith
      linarith [hz'U.2.2.1]
    have hpos₀ : 16 / 25 < ‖(Γ a lam₀ z).2‖ := by
      rw [norm_inv] at hinv_lt
      have hpos : 0 < ‖(Γ a lam₀ z).2‖ := norm_pos_iff.mpr hne₀
      rw [inv_lt_comm₀ hpos (by norm_num)] at hinv_lt
      linarith
    have hd1 : ‖(Γ a lam₀ z).2 - z 2‖ < 1 / 16 :=
      (hΓ_lip2 a lam₀ (by linarith [mem_ball_zero_iff.mp hlam₀]) z (hU_Zbox a z hzU)).trans_lt
        (by nlinarith [mem_ball_zero_iff.mp hlam₀])
    have hd2 : ‖(Γ a lam z).2 - z 2‖ < 1 / 16 :=
      (hΓ_lip2 a lam (by linarith [mem_ball_zero_iff.mp hlam]) z (hU_Zbox a z hzU)).trans_lt
        (by nlinarith [mem_ball_zero_iff.mp hlam])
    have htri1 := norm_add_le ((Γ a lam₀ z).2 - z 2) (z 2)
    rw [sub_add_cancel] at htri1
    have htri2 := norm_add_le (z 2 - (Γ a lam z).2) ((Γ a lam z).2)
    rw [sub_add_cancel, norm_sub_rev] at htri2
    have hgt : 103 / 200 < ‖(Γ a lam z).2‖ := by linarith
    have hne_l : (Γ a lam z).2 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hinv_l : (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff, norm_inv]
      rw [inv_lt_comm₀ (norm_pos_iff.mpr hne_l) (by norm_num)]
      linarith
    exact ⟨hgt, hne_l, hinv_l⟩
  have hΓAn_ball (a : Bool) : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) :=
    (hΓAn_U a).mono (fun ⟨lam, z⟩ ⟨hlam, hz⟩ =>
      ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam]),
        by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1]⟩)
  have hOverlapConst (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ O a (!a)) :
      ∀ lam₁ lam₂ : Fin 2 → ℂ,
        lam₁ ∈ ball (0 : Fin 2 → ℂ) (2 * r) → ‖(WithLp.toLp 2 (Γ a lam₁ z).1 : EuclideanSpace ℂ Index)‖ < r →
        lam₂ ∈ ball (0 : Fin 2 → ℂ) (2 * r) → ‖(WithLp.toLp 2 (Γ a lam₂ z).1 : EuclideanSpace ℂ Index)‖ < r →
        H (!a) (alphaChartSwap (Γ a lam₁ z)) = H (!a) (alphaChartSwap (Γ a lam₂ z)) := by
    have hzU : z ∈ U a := ((hO_iff a z).mp hz).1
    exact short_leaf_overlap_const h E a R₀ r rH hrH_le_R₀ H (fun lam => Γ a lam z)
      ((hHAn_fl (!a)).mono (hDomH (!a))) (hdH_kill (!a))
      (fun p hp1 hp2 => (hFields (!a) p hp1 hp2).1)
      (fun lam hlam => ((hΓAn_ball a (lam, z) ⟨hlam, hzU⟩).continuousAt.comp
        (f := fun mu : Fin 2 → ℂ => (mu, z)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
      (fun lam hlam => hΓ_in a z hzU lam hlam)
      (fun lam hlam => ⟨(hO_angle a z hz lam hlam).2.1, (hO_angle a z hz lam hlam).2.2⟩)
      (fun lam hlam => (hΨProp a lam (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam]))
        (alphaSection a z) (hDomH a (hU_sec a z hzU))).2)
      (hSublevelConv a z hzU).1
  classical
  let φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun a b z =>
    if a = b then z
    else if hz : z ∈ U a then H (!a) (alphaChartSwap (Γ a hz.2.2.2.choose z))
    else z
  have hφ_eq_any (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ O a (!a))
      (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r))
      (hnorm : ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r) :
      φ a (!a) z = H (!a) (alphaChartSwap (Γ a lam z)) := by
    have hne : a ≠ !a := by cases a <;> decide
    have hzU : z ∈ U a := ((hO_iff a z).mp hz).1
    dsimp only [φ]
    split_ifs with hEq
    · exact (hne hEq).elim
    · have hch := hzU.2.2.2.choose_spec
      exact hOverlapConst a z hz _ lam hch.1 hch.2 hlam hnorm
  have hO_mem_crit (a : Bool) (p : Point × ℂ)
      (hp1 : ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r)
      (hp2 : p.2 ∈ ball (0 : ℂ) 2) (hne : p.2 ≠ 0) (hinv : p.2⁻¹ ∈ ball (0 : ℂ) 2)
      (hHa : H a p ∈ U a) (hHb : H (!a) (alphaChartSwap p) ∈ U (!a)) :
      H a p ∈ O a (!a) ∧ φ a (!a) (H a p) = H (!a) (alphaChartSwap p) := by
    have hp1' : ‖p.1‖ < r := (norm_le_norm_toLp2 p.1).trans_lt hp1
    have hflam : alphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      mem_ball_zero_iff.mpr ((norm_alphaFree_le a p.1).trans_lt (by linarith))
    have hGH : Γ a (alphaFree a p.1) (H a p) = p :=
      hGamma_H a p ⟨mem_ball_zero_iff.mpr (by linarith), hp2⟩
    have hOmem : H a p ∈ O a (!a) :=
      (hO_iff a (H a p)).mpr ⟨hHa, alphaFree a p.1, hflam, by rw [hGH]; exact hp1,
        by rw [hGH]; exact hne, by rw [hGH]; exact hinv, by rw [hGH]; exact hHb⟩
    refine ⟨hOmem, ?_⟩
    rw [hφ_eq_any a (H a p) hOmem (alphaFree a p.1) hflam (by rw [hGH]; exact hp1), hGH]
  have hH_in_U (a : Bool) (p : Point × ℂ)
      (hp1 : ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r) (hp2 : ‖p.2‖ < 4 / 3) :
      H a p ∈ U a := by
    have hx : ‖p.1‖ < r := (norm_le_norm_toLp2 p.1).trans_lt hp1
    have hlip := hH_lip a p.1 (by linarith) p.2 (by linarith)
    have h0 : ‖(H a p) 0‖ < R_w := by
      have h : ‖(H a p) 0 - 0‖ ≤ M_H * ‖p.1‖ := (norm_le_pi_norm (H a p - ![0, 0, p.2]) 0).trans hlip
      rw [sub_zero] at h
      dsimp only [R_w]; nlinarith
    have h1 : ‖(H a p) 1‖ < R_w := by
      have h : ‖(H a p) 1 - 0‖ ≤ M_H * ‖p.1‖ := (norm_le_pi_norm (H a p - ![0, 0, p.2]) 1).trans hlip
      rw [sub_zero] at h
      dsimp only [R_w]; nlinarith
    have h2 : ‖(H a p) 2‖ < 3 / 2 := by
      have h : ‖(H a p) 2 - p.2‖ ≤ M_H * ‖p.1‖ := (norm_le_pi_norm (H a p - ![0, 0, p.2]) 2).trans hlip
      have htri := norm_add_le ((H a p) 2 - p.2) p.2
      rw [sub_add_cancel] at htri
      nlinarith
    have hflam : alphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      mem_ball_zero_iff.mpr ((norm_alphaFree_le a p.1).trans_lt (by linarith))
    have hGH : Γ a (alphaFree a p.1) (H a p) = p :=
      hGamma_H a p ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩
    exact ⟨h0, h1, h2, alphaFree a p.1, hflam, by rw [hGH]; exact hp1⟩
  have hAtlas : IsHoloAtlas 3 U O φ :=
    build_short_leaf_holo_atlas r rH U O φ H Γ hU_open
      (fun a => (hHAn_fl a).mono (hDomH a)) hΓAn_ball hΓ_in hH_Gamma
      (fun a z hz => hz.2.2.2) (fun a => by simp [O]) (fun a z => by simp [φ])
      hO_iff hO_angle hφ_eq_any hO_mem_crit
  -- Assemble all conclusions of T_e_2_short_leaf_atlas
  refine ⟨R₀, r, rH, U, O, φ, Ψ, H, Γ, hr_pos, by linarith, hrH_le_R₀, hR₀ρ, ?_, hAtlas, ?_, ?_, hO_mem_crit, ?_⟩
  · intro a p hp1 hp2
    have hf := hFields a p hp1 hp2
    exact ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
  · intro a
    refine ⟨(hΨAn a).mono (prod_mono (ball_subset_ball (by linarith)) (hDomH a)),
      fun p hp => hΨInit a p (hDomH a hp),
      (hHAn_fl a).mono (hDomH a), hΓAn_ball a, ?_, hdH_kill a, ?_, hH_in_U a, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hs := hU_sec a z hz
      refine ⟨hs.1, hs.2, hΨInit a (alphaSection a z) (hDomH a hs), ?_⟩
      have h0 := hH_Gamma a z hz 0 (mem_ball_self (by linarith))
      dsimp only [Γ] at h0
      rwa [hΨInit a (alphaSection a z) (hDomH a hs)] at h0
    · intro p hp1 hp2
      have hx : ‖p.1‖ < r := (norm_le_norm_toLp2 p.1).trans_lt hp1
      have hpH : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨mem_ball_zero_iff.mpr (by linarith), hp2⟩
      refine ⟨hGamma_H a p hpH, ?_⟩
      have hvel := (hStay a).2 p ⟨ball_subset_closedBall hpH.1, ball_subset_closedBall hpH.2⟩
      intro hzero
      rw [hzero, zero_sub, norm_neg, norm_one] at hvel
      linarith
    · intro p hp1 hp2 lam hlam
      have hx : ‖p.1‖ < r := (norm_le_norm_toLp2 p.1).trans_lt hp1
      have hpH : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨mem_ball_zero_iff.mpr (by linarith), hp2⟩
      refine ⟨hH_inv_flow a p hpH lam (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam])), ?_⟩
      exact (hΨProp a lam (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam]))
        p (hDomH a hpH)).2
    · intro z hz lam hlam
      have hgin := hΓ_in a z hz lam hlam
      have hs := hU_sec a z hz
      exact ⟨hgin.1, hgin.2, hΓ_free a z hz lam hlam, hH_Gamma a z hz lam hlam,
        (hΨProp a lam (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam]))
          (alphaSection a z) (hDomH a hs)).2⟩
    · intro z hz lam mu hlam hmu hsum _
      have hs := hU_sec a z hz
      have hgin := hΓ_in a z hz lam hlam
      exact hΨGrp a lam mu
        (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam]))
        (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hmu]))
        (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hsum]))
        (alphaSection a z) (hDomH a hs) (hDomH a hgin)
    · intro z hz
      exact ⟨(hSublevelConv a z hz).1, (hSublevelConv a z hz).2, hz.2.2.2⟩
  · intro a z hz
    have hzU : z ∈ U a := ((hO_iff a z).mp hz).1
    refine ⟨fun lam hlam hnorm => ?_, ?_⟩
    · have ⟨_, hne_l, hinv_l⟩ := hO_angle a z hz lam hlam
      exact ⟨hne_l, hinv_l, (hφ_eq_any a z hz lam hlam hnorm).symm⟩
    · obtain ⟨lam₀, hlam₀, hnorm₀⟩ := hzU.2.2.2
      have hgin := hΓ_in a z hzU lam₀ hlam₀
      have ⟨_, hne_l, hinv_l⟩ := hO_angle a z hz lam₀ hlam₀
      exact ⟨Γ a lam₀ z, hnorm₀, hgin.2, hne_l, hinv_l,
        hH_Gamma a z hzU lam₀ hlam₀, (hφ_eq_any a z hz lam₀ hlam₀ hnorm₀).symm⟩
  · intro a ζ hζ
    have hζ' : ζ ∈ ball (0 : ℂ) (7 / 2) := ball_subset_ball (by norm_num) hζ
    exact ⟨hH0 a ζ hζ', hdH0 a ζ hζ'⟩

end ProjectiveTwistorEinsteinGerms.Cards
