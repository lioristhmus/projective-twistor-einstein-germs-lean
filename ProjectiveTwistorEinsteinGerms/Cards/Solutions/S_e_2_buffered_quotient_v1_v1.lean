module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_buffered_quotient_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_fixed_atlas_to_quotient_v1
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

private def toLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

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
    (lam₁ lam₂ : Fin 2 → ℂ)
    (h1 : lam₁ ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (h2 : lam₂ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
    H (!a) (alphaChartSwap (Γ lam₁)) = H (!a) (alphaChartSwap (Γ lam₂)) := by
  let S_a := ball (0 : Fin 2 → ℂ) (2 * r)
  have hSopen : IsOpen S_a := isOpen_ball
  have hConv : Convex ℝ S_a := convex_ball _ _
  let F : (Fin 2 → ℂ) → Fin 3 → ℂ := fun lam => H (!a) (alphaChartSwap (Γ lam))
  have hFD (lam : Fin 2 → ℂ) (hlam : lam ∈ S_a) :
      HasFDerivAt F (0 : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ)) lam := by
    have hgin := hΓIn lam hlam
    have ⟨hne_l, hinv_l⟩ := hΓAng lam hlam
    have hsw_mem : alphaChartSwap (Γ lam) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨hgin.1, hinv_l⟩
    have hDsw := hasFDerivAt_alphaChartSwap (Γ lam) hne_l
    have hDH := (hHAn (alphaChartSwap (Γ lam)) hsw_mem).differentiableAt.hasFDerivAt
    have hcomp := hDH.comp lam (hDsw.comp lam (hΓDeriv lam hlam))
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
  exact convex_is_const_of_hasFDerivAt_zero hSopen hConv hFD h1 h2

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

set_option maxHeartbeats 700000 in
/-- The normalized fields are carried to the opposite chart span by inversion.
Because the angular margin holds on the whole free-coordinate parent, the
opposite hit has zero derivative there, including at the initial section. -/
theorem S_e_2_buffered_quotient_v1_v1
    (hQuot : T_e_2_fixed_atlas_to_quotient_v1) :
    T_e_2_buffered_quotient_v1 := by
  intro h E R₀ r_fl rH r M_H Ψ H Γ hrH h4 hr_fl_R hr_pos hMH_ge1 h2r_le hRw_le hH_drift
    hOrtho hFields hdefΓ hΨAn hHAn_fl hΓAn_U hFlow hB
  have hrH_le_R₀ : rH ≤ R₀ := by linarith
  let R_w := (M_H + 1) * r
  let U := e2BufferedUV1 r M_H Γ
  let O := e2BufferedOV1 r M_H H Γ
  let φ := e2BufferedPhiV1 H
  let U_Γ : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) :=
    ball (0 : Fin 2 → ℂ) r_fl ×ˢ {z : Fin 3 → ℂ | ‖z 0‖ < r_fl ∧ ‖z 1‖ < r_fl ∧ ‖z 2‖ < 7 / 2}
  have hDomH (_a : Bool) : ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 ⊆
      ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) :=
    prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by norm_num))
  have hΨInit := fun a => (hFlow a).1
  have hΨProp := fun a y hy p hp => ((hFlow a).2.1 y hy p hp).2.1
  have hΨGrp := fun a => (hFlow a).2.2.1
  have hCtr := fun a => (hFlow a).2.2.2.1
  have hHit := fun a => (hFlow a).2.2.2.2.1
  have hSec := fun a => (hFlow a).2.2.2.2.2
  have hGamma_H := fun a p hp => (hHit a p hp).1
  have hdH_kill := fun a p hp => (hHit a p hp).2.2.1
  have hH_inv_flow := fun a p hp => (hHit a p hp).2.2.2
  have hH_lip := fun a => (hB a).1
  have hZ (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) :=
    hSec a z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2.1])
  have hBound (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) := (hB a).2 z hz.1 hz.2.1 hz.2.2.1
  have hU_sec (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) :
      (alphaSection a z).1 ∈ ball (0 : Point) rH ∧ (alphaSection a z).2 ∈ ball (0 : ℂ) 2 := by
    refine ⟨mem_ball_zero_iff.mpr ((norm_alphaSection_fst_le a z).trans_lt
      (max_lt (by linarith [hz.1]) (by linarith [hz.2.1]))), ?_⟩
    cases a <;> simpa [alphaSection] using (by linarith [hz.2.2.1] : ‖z 2‖ < 2)
  have hΓ_in (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam : Fin 2 → ℂ)
      (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      (Γ a lam z).1 ∈ ball (0 : Point) rH ∧ (Γ a lam z).2 ∈ ball (0 : ℂ) 2 := by
    obtain ⟨hx, hd⟩ := (hBound a z hz).1 lam hlam
    have hsub := norm_add_le ((Γ a lam z).2 - z 2) (z 2)
    rw [sub_add_cancel] at hsub
    exact ⟨hx, mem_ball_zero_iff.mpr (by linarith [hz.2.2.1])⟩
  have hΓ_free (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam : Fin 2 → ℂ)
      (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      alphaFree a (Γ a lam z).1 = lam := by
    exact ((hZ a z hz).2.2 lam (ball_subset_ball (by linarith) hlam)).1
  have hH_Gamma (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam : Fin 2 → ℂ)
      (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      H a (Γ a lam z) = z := by
    exact ((hZ a z hz).2.2 lam (ball_subset_ball (by linarith) hlam)).2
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
    (hBound a z hz).2
  have hO_iff (a : Bool) (z : Fin 3 → ℂ) :
      z ∈ O a (!a) ↔ z ∈ U a ∧
        ∃ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
          ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r ∧
          (Γ a lam z).2 ≠ 0 ∧ (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
          H (!a) (alphaChartSwap (Γ a lam z)) ∈ U (!a) := by
    have hne : a ≠ !a := by cases a <;> decide
    simp [O, U, e2BufferedOV1, hne]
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
      ((hBound a z hzU).1 lam₀ hlam₀).2
    have hd2 : ‖(Γ a lam z).2 - z 2‖ < 1 / 16 :=
      ((hBound a z hzU).1 lam hlam).2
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
  have hφ_all (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ O a (!a))
      (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      φ a (!a) z = H (!a) (alphaChartSwap (Γ a lam z)) := by
    have hne : a ≠ !a := by cases a <;> decide
    have hzU : z ∈ U a := ((hO_iff a z).mp hz).1
    change e2BufferedPhiV1 H a (!a) z = _
    rw [e2BufferedPhiV1, ite_eq_right hne, ← (hZ a z hzU).1]
    apply short_leaf_overlap_const h E a R₀ r rH hrH_le_R₀ H (fun mu => Γ a mu z)
      ((hHAn_fl (!a)).mono (hDomH (!a))) (hdH_kill (!a)) (hFields (!a))
      (fun mu hmu => hΓ_in a z hzU mu hmu)
      (fun mu hmu => ⟨(hO_angle a z hz mu hmu).2.1, (hO_angle a z hz mu hmu).2.2⟩)
      _ 0 lam (mem_ball_self (by linarith)) hlam
    intro mu hmu
    have hd := hΨProp a mu (ball_subset_ball (by linarith) hmu)
      (alphaSection a z) (hDomH a (hU_sec a z hzU))
    simpa only [hdefΓ] using hd
  have hφ_eq_any := fun a z hz lam hlam
    (_hnorm : ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r) =>
      hφ_all a z hz lam hlam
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
      (fun a z hz => hz.2.2.2) (fun a => by simp [O, U, e2BufferedOV1]) (fun a z => by simp [φ, e2BufferedPhiV1])
      hO_iff hO_angle hφ_eq_any hO_mem_crit
  refine ⟨hQuot h E R₀ r rH U O φ Ψ H Γ hr_pos (by linarith) hrH_le_R₀ hOrtho hFields
    ⟨hAtlas, ?_, ?_, hO_mem_crit, ?_⟩, ?_⟩
  · intro a
    refine ⟨(hΨAn a).mono (prod_mono (ball_subset_ball (by linarith)) (hDomH a)),
      fun p hp => hΨInit a p (hDomH a hp),
      (hHAn_fl a).mono (hDomH a), hΓAn_ball a, ?_, hdH_kill a, ?_, hH_in_U a, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hs := hU_sec a z hz
      exact ⟨hs.1, hs.2, (hZ a z hz).1, (hZ a z hz).2.1⟩
    · intro p hp1 hp2
      have hx : ‖p.1‖ < r := (norm_le_norm_toLp2 p.1).trans_lt hp1
      have hpH : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨mem_ball_zero_iff.mpr (by linarith), hp2⟩
      exact ⟨hGamma_H a p hpH, (hHit a p hpH).2.1⟩
    · intro p hp1 hp2 lam hlam
      have hx : ‖p.1‖ < r := (norm_le_norm_toLp2 p.1).trans_lt hp1
      have hpH : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨mem_ball_zero_iff.mpr (by linarith), hp2⟩
      refine ⟨hH_inv_flow a p hpH lam (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam])), ?_⟩
      exact (hΨProp a lam (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hlam]))
        p (hDomH a hpH))
    · intro z hz lam hlam
      have hgin := hΓ_in a z hz lam hlam
      have hs := hU_sec a z hz
      refine ⟨hgin.1, hgin.2, hΓ_free a z hz lam hlam, hH_Gamma a z hz lam hlam, ?_⟩
      have hd := hΨProp a lam (ball_subset_ball (by linarith) hlam)
        (alphaSection a z) (hDomH a hs)
      simpa only [hdefΓ] using hd
    · intro z hz lam mu hlam hmu hsum _
      have hs := hU_sec a z hz
      have hgin := hΓ_in a z hz lam hlam
      simp only [hdefΓ] at hgin ⊢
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
    exact hCtr a ζ hζ'
  · intro a z hz lam hlam
    obtain ⟨hd, hn, hi⟩ := hO_angle a z hz lam hlam
    exact ⟨hd, hn, hi, hφ_all a z hz lam hlam⟩

end ProjectiveTwistorEinsteinGerms.Cards
