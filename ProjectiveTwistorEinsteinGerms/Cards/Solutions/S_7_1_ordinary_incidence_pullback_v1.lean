module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_incidence_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_incidence_north
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Solution for `T_7_1_ordinary_incidence_pullback`

From `T_7_1_ordinary_incidence_north` (north-chart identities, primed spin-connection
trace-freeness, and continuity), extends the first three incidence pullback identities to the
south chart (`a = true`) via the `ℙ¹` chart swap `ξ ↦ ξ⁻¹` and continuity at `ξ = 0`, and proves
the fourth (`alphaThreeForm`) pullback identity uniformly in both charts `a = false, true`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

private abbrev IP2 := Point × ℂ

private def ip2Det3 (v₀ v₁ v₂ : Fin 3 → ℂ) : ℂ :=
  (Matrix.of ![v₀, v₁, v₂]).det

private theorem ip2_det3_shear_general (s : ℂ) (v₀ v₁ v₂ : Fin 3 → ℂ) (t₁ t₂ : ℂ) :
    ip2Det3 (s • v₀) (v₁ + t₁ • v₀) (v₂ + t₂ • v₀) = ip2Det3 (s • v₀) v₁ v₂ := by
  simp only [ip2Det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem ip2_traceFree_11 {M : SpinConnectionAlgebra.SpinMatrix}
    (h : SpinConnectionAlgebra.TraceFree M) : M 1 1 = -M 0 0 := by
  unfold SpinConnectionAlgebra.TraceFree at h
  rw [Fin.sum_univ_two] at h
  linear_combination h

private theorem ip2_primedSpinConnDir_smul (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (c : ℂ) (v : Point) :
    primedSpinConnDir g E x (c • v) = c • primedSpinConnDir g E x v := by
  ext p q
  simp only [primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _; ring

private theorem ip2_alphaSpinQuad_smul (c : ℂ) (M : SpinConnectionAlgebra.SpinMatrix)
    (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (c • M) a ζ = c * alphaSpinQuad M a ζ := by
  unfold alphaSpinQuad
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro B' _
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

private theorem ip2_alphaSpaceVec_eval (E : Point → Matrix Index Index ℂ) (a : Bool)
    (C : SpinIndex) (p : IP2) (m : Index) :
    alphaSpaceVec E a C p m =
      if a then -E p.1 m (C, 0) + p.2 * E p.1 m (C, 1)
      else -p.2 * E p.1 m (C, 0) + E p.1 m (C, 1) := by
  unfold alphaSpaceVec
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.isValue, zero_ne_one, one_ne_zero]
  cases a <;> match C with
  | 0 => simp only [Bool.false_eq_true, ↓reduceIte, one_ne_zero, mul_zero, add_zero]; ring
  | 1 => simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, mul_zero, add_zero, zero_add]; ring

private theorem ip2_pureSpinVec_eval (E : Matrix Index Index ℂ) (a : Bool)
    (D : SpinIndex) (m : Index) :
    E.mulVec (alphaPureSpinVec D (alphaDualSpinor a)) m =
      if a then E m (D, 1) else E m (D, 0) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    alphaPureSpinVec, alphaDualSpinor, Fin.isValue]
  cases a <;> match D with
  | 0 =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, add_zero, zero_add]
  | 1 =>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, add_zero, zero_add]

private theorem ip2_alphaSpaceVec_true_eq_smul (E : Point → Matrix Index Index ℂ)
    (C : SpinIndex) (x : Point) (ξ : ℂ) (hξ : ξ ≠ 0) :
    alphaSpaceVec E true C (x, ξ) = ξ • alphaSpaceVec E false C (x, ξ⁻¹) := by
  funext m
  rw [Pi.smul_apply, smul_eq_mul, ip2_alphaSpaceVec_eval, ip2_alphaSpaceVec_eval]
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp [hξ]

private theorem ip2_alphaSpinQuad_true_eq (M : SpinConnectionAlgebra.SpinMatrix)
    (ξ : ℂ) (hξ : ξ ≠ 0) :
    alphaSpinQuad M true ξ = ξ ^ 2 * alphaSpinQuad M false ξ⁻¹ := by
  simp only [alphaSpinQuad, alphaPiLow, alphaPiUp, epsilonUpper, epsilonLower,
    Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  field_simp [hξ]

private theorem ip2_alphaLineAlpha_true_swap (M : SpinConnectionAlgebra.SpinMatrix)
    (hTr : SpinConnectionAlgebra.TraceFree M) (ξ : ℂ) (hξ : ξ ≠ 0) :
    -ξ ^ 2 * alphaSpinQuad M false ξ⁻¹ + ξ * alphaLineAlpha M false ξ⁻¹ =
      alphaLineAlpha (ξ • M) true ξ := by
  have h11 : M 1 1 = -M 0 0 := ip2_traceFree_11 hTr
  simp only [alphaSpinQuad, alphaLineAlpha, alphaPiLow, alphaPiUp, epsilonUpper, epsilonLower,
    Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
    Matrix.smul_apply, smul_eq_mul, h11]
  field_simp [hξ]; ring

private theorem ip2_atlasSame_inChart_and_coord {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hAtlas : IsHoloAtlas 3 U O φ) {p₁ p₂ : ι × (Fin 3 → ℂ)} {i : ι}
    (hsame : AtlasSame O φ p₁ p₂) (hin : AtlasInChart O p₁ i) :
    AtlasInChart O p₂ i ∧ atlasCoord φ p₁ i = atlasCoord φ p₂ i := by
  rcases hsame with ⟨h12, hφ12⟩
  have h21 : p₂.2 ∈ O p₂.1 p₁.1 := by rw [← hφ12]; exact hAtlas.2.2.2.2.1 p₁.1 p₂.1 h12
  have hback : φ p₂.1 p₁.1 p₂.2 = p₁.2 := by rw [← hφ12]; exact hAtlas.2.2.2.2.2.1 p₁.1 p₂.1 _ h12
  have hcoc := hAtlas.2.2.2.2.2.2.1 p₂.1 p₁.1 i p₂.2 h21 (by rwa [hback])
  refine ⟨hcoc.1, ?_⟩
  have h2 := hcoc.2
  rw [hback] at h2
  exact h2

private theorem ip2_open_chart_nbhd_at (hOsgood : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {r₀ : ℝ} (hAtlas : IsHoloAtlas 3 U O φ) (a : Bool)
    (hHol : IsAtlasHolOn O φ (ball (0 : Point) r₀ ×ˢ Set.univ) (fun q : IP2 => ℓ q.1 a q.2))
    {x₀ : Point} (hx₀ : x₀ ∈ ball (0 : Point) r₀) (ζ₀ : ℂ) {i : ι}
    (hi₀ : AtlasInChart O (ℓ x₀ a ζ₀) i) :
    ∃ W₀ : Set IP2,
      IsOpen W₀ ∧ (x₀, ζ₀) ∈ W₀ ∧ W₀ ⊆ ball (0 : Point) r₀ ×ˢ Set.univ ∧
      (∀ q ∈ W₀, AtlasInChart O (ℓ q.1 a q.2) i ∧ atlasCoord φ (ℓ q.1 a q.2) i ∈ U i) ∧
      (∀ c : Fin 3, AnalyticOnNhd ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i c) W₀) := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol (x₀, ζ₀) ⟨hx₀, Set.mem_univ _⟩
  have hmem_ji : atlasCoord φ (ℓ x₀ a ζ₀) j ∈ O j i := by
    have hj0 := hj_in.self_of_nhds
    have hji := hAtlas.2.2.2.2.1 (ℓ x₀ a ζ₀).1 j hj0
    have hback := hAtlas.2.2.2.2.2.1 (ℓ x₀ a ζ₀).1 j _ hj0
    exact (hAtlas.2.2.2.2.2.2.1 j (ℓ x₀ a ζ₀).1 i _ hji (by rwa [hback])).1
  have hcont_j : ContinuousAt (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) j) (x₀, ζ₀) :=
    hj_diff.continuousAt
  have hpre_Oji : ∀ᶠ q in 𝓝 (x₀, ζ₀), atlasCoord φ (ℓ q.1 a q.2) j ∈ O j i :=
    hcont_j.preimage_mem_nhds ((hAtlas.2.1 j i).1.mem_nhds hmem_ji)
  have hi_ev : ∀ᶠ q in 𝓝 (x₀, ζ₀), AtlasInChart O (ℓ q.1 a q.2) i := by
    filter_upwards [hj_in, hpre_Oji] with q hqj hqji
    exact (hAtlas.2.2.2.2.2.2.1 (ℓ q.1 a q.2).1 j i (ℓ q.1 a q.2).2 hqj hqji).1
  obtain ⟨W₁, hW₁_sub, hW₁_open, hq₀W₁⟩ := _root_.mem_nhds_iff.mp hi_ev
  let W₀ : Set IP2 := W₁ ∩ (ball (0 : Point) r₀ ×ˢ Set.univ)
  have hW₀_open : IsOpen W₀ := hW₁_open.inter (isOpen_ball.prod isOpen_univ)
  have hq₀W₀ : (x₀, ζ₀) ∈ W₀ := ⟨hq₀W₁, hx₀, Set.mem_univ _⟩
  have hIn : ∀ q ∈ W₀, AtlasInChart O (ℓ q.1 a q.2) i := fun q hq => hW₁_sub hq.1
  have hInU : ∀ q ∈ W₀, atlasCoord φ (ℓ q.1 a q.2) i ∈ U i := fun q hq =>
    (hAtlas.2.1 i (ℓ q.1 a q.2).1).2
      (hAtlas.2.2.2.2.1 (ℓ q.1 a q.2).1 i (hIn q hq))
  have hDiffOn : DifferentiableOn ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) W₀ := by
    intro q hq
    obtain ⟨j', hj'_in, hj'_diff⟩ := hHol q hq.2
    have hj'0 := hj'_in.self_of_nhds
    have hmem' : atlasCoord φ (ℓ q.1 a q.2) j' ∈ O j' i := by
      have h1 := hAtlas.2.2.2.2.1 (ℓ q.1 a q.2).1 j' hj'0
      have hb := hAtlas.2.2.2.2.2.1 (ℓ q.1 a q.2).1 j' _ hj'0
      exact (hAtlas.2.2.2.2.2.2.1 j' (ℓ q.1 a q.2).1 i _ h1 (by rw [hb]; exact hIn q hq)).1
    have hpre' : ∀ᶠ q' in 𝓝 q, atlasCoord φ (ℓ q'.1 a q'.2) j' ∈ O j' i :=
      hj'_diff.continuousAt.preimage_mem_nhds ((hAtlas.2.1 j' i).1.mem_nhds hmem')
    have hev : (fun q' : IP2 => atlasCoord φ (ℓ q'.1 a q'.2) i) =ᶠ[𝓝 q]
        (fun q' : IP2 => φ j' i (atlasCoord φ (ℓ q'.1 a q'.2) j')) := by
      filter_upwards [hj'_in, hpre'] with q' hq'j hq'ji
      exact (hAtlas.2.2.2.2.2.2.1 (ℓ q'.1 a q'.2).1 j' i (ℓ q'.1 a q'.2).2 hq'j hq'ji).2.symm
    have hcomp : DifferentiableAt ℂ (fun q' : IP2 => φ j' i (atlasCoord φ (ℓ q'.1 a q'.2) j')) q :=
      ((hAtlas.2.2.2.1 j' i).differentiableAt ((hAtlas.2.1 j' i).1.mem_nhds hmem')).comp q hj'_diff
    exact (hcomp.congr_of_eventuallyEq hev).differentiableWithinAt
  refine ⟨W₀, hW₀_open, hq₀W₀, Set.inter_subset_right, fun q hq => ⟨hIn q hq, hInU q hq⟩, fun c => ?_⟩
  exact hOsgood IP2 W₀ (fun q => atlasCoord φ (ℓ q.1 a q.2) i c) hW₀_open fun q hq =>
    ((differentiableWithinAt_pi.mp (hDiffOn q hq)) c)

/-! ### 5×5 determinant helpers for the `alphaThreeForm` pullback identity -/

private def ip2IdxEquiv : Fin 4 ≃ Index where
  toFun := ![((0 : SpinIndex), (0 : SpinIndex)), (0, 1), (1, 0), (1, 1)]
  invFun := fun p => match p with
    | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl

private def ip2BlockE (E : Matrix Index Index ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 0 => E (0, 0) (0, 0) | 0, 1 => E (0, 1) (0, 0)
    | 0, 2 => E (1, 0) (0, 0) | 0, 3 => E (1, 1) (0, 0)
    | 1, 0 => E (0, 0) (0, 1) | 1, 1 => E (0, 1) (0, 1)
    | 1, 2 => E (1, 0) (0, 1) | 1, 3 => E (1, 1) (0, 1)
    | 2, 0 => E (0, 0) (1, 0) | 2, 1 => E (0, 1) (1, 0)
    | 2, 2 => E (1, 0) (1, 0) | 2, 3 => E (1, 1) (1, 0)
    | 3, 0 => E (0, 0) (1, 1) | 3, 1 => E (0, 1) (1, 1)
    | 3, 2 => E (1, 0) (1, 1) | 3, 3 => E (1, 1) (1, 1)
    | 4, 4 => 1
    | _, _ => 0

private def ip2Cmat (a : Bool) (ζ γ₀ γ₁ : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  if a then
    Matrix.of ![
      ![-1, ζ, 0, 0, γ₀],
      ![0, 0, -1, ζ, γ₁],
      ![0, 0, 0, 0, 1],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0]]
  else
    Matrix.of ![
      ![-ζ, 1, 0, 0, γ₀],
      ![0, 0, -ζ, 1, γ₁],
      ![0, 0, 0, 0, -1],
      ![1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0]]

private theorem ip2_det5_upper_id (D : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 3) (Fin 2) ℂ) :
    let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j =>
      match i with
      | 0 => if j = 0 then 1 else 0
      | 1 => if j = 1 then 1 else 0
      | 2 => match j with | 0 => C 0 0 | 1 => C 0 1 | 2 => D 0 0 | 3 => D 0 1 | 4 => D 0 2
      | 3 => match j with | 0 => C 1 0 | 1 => C 1 1 | 2 => D 1 0 | 3 => D 1 1 | 4 => D 1 2
      | 4 => match j with | 0 => C 2 0 | 1 => C 2 1 | 2 => D 2 0 | 3 => D 2 1 | 4 => D 2 2
    M.det = D.det := by
  intro M
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have h00 : M 0 0 = 1 := rfl
  have h01 : M 0 1 = 0 := rfl
  have h02 : M 0 2 = 0 := rfl
  have h03 : M 0 3 = 0 := rfl
  have h04 : M 0 4 = 0 := rfl
  simp only [h00, h01, h02, h03, h04, Fin.val_zero, pow_zero, one_mul, zero_mul, mul_zero,
    add_zero]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h10 : M.submatrix Fin.succ (Fin.succAbove 0) 0 0 = 1 := rfl
  have h11 : M.submatrix Fin.succ (Fin.succAbove 0) 0 1 = 0 := rfl
  have h12 : M.submatrix Fin.succ (Fin.succAbove 0) 0 2 = 0 := rfl
  have h13 : M.submatrix Fin.succ (Fin.succAbove 0) 0 3 = 0 := rfl
  simp only [h10, h11, h12, h13, Fin.val_zero, pow_zero, one_mul, zero_mul, mul_zero, add_zero]
  have hsub : (M.submatrix Fin.succ (Fin.succAbove 0)).submatrix Fin.succ (Fin.succAbove 0) = D := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub]

private theorem ip2_det5_blockE (E : Matrix Index Index ℂ) :
    (ip2BlockE E).det = E.det := by
  rw [Matrix.det_succ_row (ip2BlockE E) 4, Fin.sum_univ_five]
  have h40 : ip2BlockE E 4 0 = 0 := rfl
  have h41 : ip2BlockE E 4 1 = 0 := rfl
  have h42 : ip2BlockE E 4 2 = 0 := rfl
  have h43 : ip2BlockE E 4 3 = 0 := rfl
  have h44 : ip2BlockE E 4 4 = 1 := rfl
  simp only [h40, h41, h42, h43, h44, mul_zero, zero_mul, zero_add, add_zero, mul_one]
  norm_num
  have hsub : (ip2BlockE E).submatrix (Fin.succAbove 4) (Fin.succAbove 4) =
      Eᵀ.submatrix ip2IdxEquiv ip2IdxEquiv := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

private theorem ip2_det5_Cmat (a : Bool) (ζ γ₀ γ₁ : ℂ) :
    (ip2Cmat a ζ γ₀ γ₁).det = if a then -1 else 1 := by
  cases a
  · let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![
      ![-ζ, 1, 0, 0, γ₀], ![0, 0, -ζ, 1, γ₁], ![0, 0, 0, 0, -1],
      ![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0]]
    change M.det = 1
    rw [Matrix.det_succ_row M 2, Fin.sum_univ_five]
    have r20 : M 2 0 = 0 := rfl
    have r21 : M 2 1 = 0 := rfl
    have r22 : M 2 2 = 0 := rfl
    have r23 : M 2 3 = 0 := rfl
    have r24 : M 2 4 = -1 := rfl
    simp only [r20, r21, r22, r23, r24, mul_zero, zero_mul, zero_add]
    let M4 : Matrix (Fin 4) (Fin 4) ℂ := M.submatrix (Fin.succAbove 2) (Fin.succAbove 4)
    change (-1 : ℂ) ^ (2 + 4) * (-1) * M4.det = 1
    rw [Matrix.det_succ_row M4 2, Fin.sum_univ_four]
    have s20 : M4 2 0 = 1 := rfl
    have s21 : M4 2 1 = 0 := rfl
    have s22 : M4 2 2 = 0 := rfl
    have s23 : M4 2 3 = 0 := rfl
    simp only [s20, s21, s22, s23, mul_zero, zero_mul, add_zero]
    have h3 : M4.submatrix (Fin.succAbove 2) (Fin.succAbove 0) =
        Matrix.of ![![1, 0, 0], ![0, -ζ, 1], ![0, 1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h3, Matrix.det_fin_three]
    change (-1 : ℂ) ^ (2 + 4) * (-1) * ((-1 : ℂ) ^ (2 + 0) * 1 * _) = 1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![
      ![-1, ζ, 0, 0, γ₀], ![0, 0, -1, ζ, γ₁], ![0, 0, 0, 0, 1],
      ![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0]]
    change M.det = -1
    rw [Matrix.det_succ_row M 2, Fin.sum_univ_five]
    have r20 : M 2 0 = 0 := rfl
    have r21 : M 2 1 = 0 := rfl
    have r22 : M 2 2 = 0 := rfl
    have r23 : M 2 3 = 0 := rfl
    have r24 : M 2 4 = 1 := rfl
    simp only [r20, r21, r22, r23, r24, mul_zero, zero_mul, zero_add]
    let M4 : Matrix (Fin 4) (Fin 4) ℂ := M.submatrix (Fin.succAbove 2) (Fin.succAbove 4)
    change (-1 : ℂ) ^ (2 + 4) * 1 * M4.det = -1
    rw [Matrix.det_succ_row M4 2, Fin.sum_univ_four]
    have s20 : M4 2 0 = 0 := rfl
    have s21 : M4 2 1 = 1 := rfl
    have s22 : M4 2 2 = 0 := rfl
    have s23 : M4 2 3 = 0 := rfl
    simp only [s20, s21, s22, s23, mul_zero, zero_mul, zero_add, add_zero]
    have h3 : M4.submatrix (Fin.succAbove 2) (Fin.succAbove 1) =
        Matrix.of ![![-1, 0, 0], ![0, -1, ζ], ![0, 0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h3, Matrix.det_fin_three]
    change (-1 : ℂ) ^ (2 + 4) * 1 * ((-1 : ℂ) ^ (2 + 1) * 1 * _) = -1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

private theorem ip2_Bmat_eq_Cmat_blockE (E : Matrix Index Index ℂ) (a : Bool) (ζ γ₀ γ₁ : ℂ)
    (L0 L1 : IP2)
    (hL0 : L0.1 = fun m => if a then -E m ((0 : SpinIndex), 0) + ζ * E m (0, 1)
      else -ζ * E m (0, 0) + E m (0, 1))
    (hL1 : L1.1 = fun m => if a then -E m ((1 : SpinIndex), 0) + ζ * E m (1, 1)
      else -ζ * E m (1, 0) + E m (1, 1))
    (hL0_2 : L0.2 = γ₀) (hL1_2 : L1.2 = γ₁) :
    Matrix.of ![alphaVec5 L0, alphaVec5 L1,
      alphaVec5 ((0 : Point), if a then (1 : ℂ) else -1),
      alphaVec5 (E.mulVec (alphaPureSpinVec 0 (alphaDualSpinor a)), (0 : ℂ)),
      alphaVec5 (E.mulVec (alphaPureSpinVec 1 (alphaDualSpinor a)), (0 : ℂ))] =
      ip2Cmat a ζ γ₀ γ₁ * ip2BlockE E := by
  have hV1 : E.mulVec (alphaPureSpinVec 0 (alphaDualSpinor a)) =
      fun m => if a then E m (0, 1) else E m (0, 0) :=
    funext fun m => ip2_pureSpinVec_eval E a 0 m
  have hV2 : E.mulVec (alphaPureSpinVec 1 (alphaDualSpinor a)) =
      fun m => if a then E m (1, 1) else E m (1, 0) :=
    funext fun m => ip2_pureSpinVec_eval E a 1 m
  rcases L0 with ⟨l0, g0⟩
  rcases L1 with ⟨l1, g1⟩
  dsimp only at hL0 hL1 hL0_2 hL1_2
  subst hL0; subst hL1; subst hL0_2; subst hL1_2
  rw [hV1, hV2]
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let C := ip2Cmat false ζ g0 g1
    change _ = C * ip2BlockE E
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    match r with
    | 0 =>
      have c0 : C 0 0 = -ζ := rfl; have c1 : C 0 1 = 1 := rfl; have c2 : C 0 2 = 0 := rfl
      have c3 : C 0 3 = 0 := rfl; have c4 : C 0 4 = g0 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, one_mul, add_zero]
      match c with
      | 0 => change -ζ * E (0, 0) (0, 0) + E (0, 0) (0, 1) = -ζ * E (0, 0) (0, 0) + E (0, 0) (0, 1) + g0 * 0; ring
      | 1 => change -ζ * E (0, 1) (0, 0) + E (0, 1) (0, 1) = -ζ * E (0, 1) (0, 0) + E (0, 1) (0, 1) + g0 * 0; ring
      | 2 => change -ζ * E (1, 0) (0, 0) + E (1, 0) (0, 1) = -ζ * E (1, 0) (0, 0) + E (1, 0) (0, 1) + g0 * 0; ring
      | 3 => change -ζ * E (1, 1) (0, 0) + E (1, 1) (0, 1) = -ζ * E (1, 1) (0, 0) + E (1, 1) (0, 1) + g0 * 0; ring
      | 4 => change g0 = -ζ * 0 + 0 + g0 * 1; ring
    | 1 =>
      have c0 : C 1 0 = 0 := rfl; have c1 : C 1 1 = 0 := rfl; have c2 : C 1 2 = -ζ := rfl
      have c3 : C 1 3 = 1 := rfl; have c4 : C 1 4 = g1 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, one_mul, zero_add]
      match c with
      | 0 => change -ζ * E (0, 0) (1, 0) + E (0, 0) (1, 1) = -ζ * E (0, 0) (1, 0) + E (0, 0) (1, 1) + g1 * 0; ring
      | 1 => change -ζ * E (0, 1) (1, 0) + E (0, 1) (1, 1) = -ζ * E (0, 1) (1, 0) + E (0, 1) (1, 1) + g1 * 0; ring
      | 2 => change -ζ * E (1, 0) (1, 0) + E (1, 0) (1, 1) = -ζ * E (1, 0) (1, 0) + E (1, 0) (1, 1) + g1 * 0; ring
      | 3 => change -ζ * E (1, 1) (1, 0) + E (1, 1) (1, 1) = -ζ * E (1, 1) (1, 0) + E (1, 1) (1, 1) + g1 * 0; ring
      | 4 => change g1 = -ζ * 0 + 0 + g1 * 1; ring
    | 2 =>
      have c0 : C 2 0 = 0 := rfl; have c1 : C 2 1 = 0 := rfl; have c2 : C 2 2 = 0 := rfl
      have c3 : C 2 3 = 0 := rfl; have c4 : C 2 4 = -1 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, zero_add]
      match c with
      | 0 => change (0 : ℂ) = (-1) * 0; ring
      | 1 => change (0 : ℂ) = (-1) * 0; ring
      | 2 => change (0 : ℂ) = (-1) * 0; ring
      | 3 => change (0 : ℂ) = (-1) * 0; ring
      | 4 => change (-1 : ℂ) = (-1) * 1; ring
    | 3 =>
      have c0 : C 3 0 = 1 := rfl; have c1 : C 3 1 = 0 := rfl; have c2 : C 3 2 = 0 := rfl
      have c3 : C 3 3 = 0 := rfl; have c4 : C 3 4 = 0 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, one_mul, add_zero]
      fin_cases c <;> rfl
    | 4 =>
      have c0 : C 4 0 = 0 := rfl; have c1 : C 4 1 = 0 := rfl; have c2 : C 4 2 = 1 := rfl
      have c3 : C 4 3 = 0 := rfl; have c4 : C 4 4 = 0 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, one_mul, zero_add, add_zero]
      fin_cases c <;> rfl
  · simp only [↓reduceIte]
    let C := ip2Cmat true ζ g0 g1
    change _ = C * ip2BlockE E
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    match r with
    | 0 =>
      have c0 : C 0 0 = -1 := rfl; have c1 : C 0 1 = ζ := rfl; have c2 : C 0 2 = 0 := rfl
      have c3 : C 0 3 = 0 := rfl; have c4 : C 0 4 = g0 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, add_zero]
      match c with
      | 0 => change -E (0, 0) (0, 0) + ζ * E (0, 0) (0, 1) = (-1) * E (0, 0) (0, 0) + ζ * E (0, 0) (0, 1) + g0 * 0; ring
      | 1 => change -E (0, 1) (0, 0) + ζ * E (0, 1) (0, 1) = (-1) * E (0, 1) (0, 0) + ζ * E (0, 1) (0, 1) + g0 * 0; ring
      | 2 => change -E (1, 0) (0, 0) + ζ * E (1, 0) (0, 1) = (-1) * E (1, 0) (0, 0) + ζ * E (1, 0) (0, 1) + g0 * 0; ring
      | 3 => change -E (1, 1) (0, 0) + ζ * E (1, 1) (0, 1) = (-1) * E (1, 1) (0, 0) + ζ * E (1, 1) (0, 1) + g0 * 0; ring
      | 4 => change g0 = (-1) * 0 + ζ * 0 + g0 * 1; ring
    | 1 =>
      have c0 : C 1 0 = 0 := rfl; have c1 : C 1 1 = 0 := rfl; have c2 : C 1 2 = -1 := rfl
      have c3 : C 1 3 = ζ := rfl; have c4 : C 1 4 = g1 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, zero_add]
      match c with
      | 0 => change -E (0, 0) (1, 0) + ζ * E (0, 0) (1, 1) = (-1) * E (0, 0) (1, 0) + ζ * E (0, 0) (1, 1) + g1 * 0; ring
      | 1 => change -E (0, 1) (1, 0) + ζ * E (0, 1) (1, 1) = (-1) * E (0, 1) (1, 0) + ζ * E (0, 1) (1, 1) + g1 * 0; ring
      | 2 => change -E (1, 0) (1, 0) + ζ * E (1, 0) (1, 1) = (-1) * E (1, 0) (1, 0) + ζ * E (1, 0) (1, 1) + g1 * 0; ring
      | 3 => change -E (1, 1) (1, 0) + ζ * E (1, 1) (1, 1) = (-1) * E (1, 1) (1, 0) + ζ * E (1, 1) (1, 1) + g1 * 0; ring
      | 4 => change g1 = (-1) * 0 + ζ * 0 + g1 * 1; ring
    | 2 =>
      have c0 : C 2 0 = 0 := rfl; have c1 : C 2 1 = 0 := rfl; have c2 : C 2 2 = 0 := rfl
      have c3 : C 2 3 = 0 := rfl; have c4 : C 2 4 = 1 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, one_mul, zero_add]
      fin_cases c <;> rfl
    | 3 =>
      have c0 : C 3 0 = 0 := rfl; have c1 : C 3 1 = 1 := rfl; have c2 : C 3 2 = 0 := rfl
      have c3 : C 3 3 = 0 := rfl; have c4 : C 3 4 = 0 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, one_mul, zero_add, add_zero]
      fin_cases c <;> rfl
    | 4 =>
      have c0 : C 4 0 = 0 := rfl; have c1 : C 4 1 = 0 := rfl; have c2 : C 4 2 = 0 := rfl
      have c3 : C 4 3 = 1 := rfl; have c4 : C 4 4 = 0 := rfl
      rw [c0, c1, c2, c3, c4]; simp only [zero_mul, one_mul, zero_add, add_zero]
      fin_cases c <;> rfl

private theorem ip2_continuousAt_sum {E : Type*} [TopologicalSpace E] {ι' : Type*}
    (s : Finset ι') {f : ι' → E → ℂ} {p : E} (h : ∀ i ∈ s, ContinuousAt (f i) p) :
    ContinuousAt (fun q => ∑ i ∈ s, f i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    have heq : (fun q => ∑ i ∈ insert a s, f i q) = fun q => f a q + ∑ i ∈ s, f i q := by
      funext q; exact Finset.sum_insert ha
    rw [heq]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem ip2_alphaVec5_injective : Function.Injective alphaVec5 := by
  intro W₁ W₂ h
  refine Prod.ext ?_ (congrFun h 4)
  funext ⟨a, b⟩
  match a, b with
  | 0, 0 => exact congrFun h 0
  | 0, 1 => exact congrFun h 1
  | 1, 0 => exact congrFun h 2
  | 1, 1 => exact congrFun h 3

private theorem ip2_alphaVec5_add (W₁ W₂ : IP2) :
    alphaVec5 (W₁ + W₂) = alphaVec5 W₁ + alphaVec5 W₂ := by
  funext i; fin_cases i <;> rfl

private theorem ip2_alphaVec5_smul (c : ℂ) (W : IP2) :
    alphaVec5 (c • W) = c • alphaVec5 W := by
  funext i; fin_cases i <;> rfl

/-! ### Standalone 4th (`alphaThreeForm`) pullback identity -/

private theorem ip2_alphaThreeForm_identity
    {ι : Type} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {g : MetricField}
    {E : MPt → Matrix Index Index ℂ}
    {u : MPt → SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)}
    {k : MPt → Bool → ℂ → ι → ℂ}
    {a : Bool} {p : IP2} {i : ι}
    (hi : AtlasInChart O (ℓ p.1 a p.2) i)
    (hE_det : (E p.1).det ≠ 0)
    (hMark : IsOrdinaryMarking O φ (fun y => ℓ (p.1 + (E p.1).mulVec y)) (u p.1))
    (hRoot : IsOrdinaryRootCalibration O φ (fun y => ℓ (p.1 + (E p.1).mulVec y)) aK (k p.1) (u p.1))
    (hHa_diff : DifferentiableAt ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) p)
    (hker : ∀ C : SpinIndex,
      fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) p (alphaField g E a C p) = 0)
    (W₀ W₁ W₂ : IP2) :
    aK i (atlasCoord φ (ℓ p.1 a p.2) i) * k p.1 a p.2 i ^ 4 *
      (Matrix.of ![
        fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) p W₀,
        fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) p W₁,
        fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) p W₂]).det =
      alphaThreeForm g E a p W₀ W₁ W₂ := by
  let H_a : IP2 → (Fin 3 → ℂ) := fun q => atlasCoord φ (ℓ q.1 a q.2) i
  let L0 : IP2 := alphaField g E a 0 p
  let L1 : IP2 := alphaField g E a 1 p
  let V0 : IP2 := ((0 : Point), if a then (1 : ℂ) else -1)
  let V1 : IP2 := ((E p.1).mulVec (alphaPureSpinVec 0 (alphaDualSpinor a)), (0 : ℂ))
  let V2 : IP2 := ((E p.1).mulVec (alphaPureSpinVec 1 (alphaDualSpinor a)), (0 : ℂ))
  have hdV0 : fderiv ℂ H_a p V0 = (if a then (1 : ℂ) else -1) • curveVel φ (ℓ p.1) a p.2 i := by
    have hcurve : HasDerivAt (fun ζ' : ℂ => (p.1, ζ')) ((0 : Point), (1 : ℂ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hZ : fderiv ℂ H_a p ((0 : Point), (1 : ℂ)) = curveVel φ (ℓ p.1) a p.2 i :=
      (hHa_diff.hasFDerivAt.comp_hasDerivAt p.2 hcurve).deriv.symm
    have hV0_eq : V0 = (if a then (1 : ℂ) else -1) • ((0 : Point), (1 : ℂ)) := by
      cases a <;> simp [V0]
    rw [hV0_eq, map_smul, hZ]
  have hdVD : ∀ D : SpinIndex, ∃ t : ℂ,
      fderiv ℂ H_a p ((E p.1).mulVec (alphaPureSpinVec D (alphaDualSpinor a)), (0 : ℂ)) =
        u p.1 D a p.2 i + t • curveVel φ (ℓ p.1) a p.2 i := by
    intro D
    let v : MPt := alphaPureSpinVec D (alphaDualSpinor a)
    have hM := hMark.2.2 v a p.2 i (by simpa only [Matrix.mulVec_zero, add_zero] using hi)
    rcases hM with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have haff : HasDerivAt (fun s : ℂ => p.1 + s • (E p.1).mulVec v) ((E p.1).mulVec v) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℂ)).smul_const ((E p.1).mulVec v)).const_add p.1
    have hline : HasDerivAt (fun s : ℂ => (p.1 + s • (E p.1).mulVec v, p.2))
        ((E p.1).mulVec v, (0 : ℂ)) 0 := haff.prodMk (hasDerivAt_const (0 : ℂ) p.2)
    have hcomp : HasDerivAt (fun s : ℂ => H_a (p.1 + s • (E p.1).mulVec v, p.2))
        (fderiv ℂ H_a p ((E p.1).mulVec v, (0 : ℂ))) 0 :=
      hHa_diff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)
    have hfun : (fun s : ℂ => H_a (p.1 + s • (E p.1).mulVec v, p.2)) =
        (fun s : ℂ => atlasCoord φ (ℓ (p.1 + (E p.1).mulVec (s • v)) a p.2) i) := by
      funext s; simp only [H_a, Matrix.mulVec_smul]
    rw [hfun] at hcomp
    have hsum : (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff a p.2 A') •
        u p.1 A a p.2 i) = u p.1 D a p.2 i := by
      rw [Finset.sum_eq_single D]
      · cases a <;>
          simp only [v, alphaPureSpinVec, alphaDualSpinor, p1LinearCoeff, Fin.sum_univ_two,
            Bool.false_eq_true, ↓reduceIte, Fin.isValue, one_ne_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
            add_zero, zero_add, one_smul]
      · intro A _ hAD
        have hz : (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff a p.2 A') = 0 := by
          apply Finset.sum_eq_zero; intro A' _; simp [v, alphaPureSpinVec, hAD]
        rw [hz, zero_smul]
      · intro h; exact absurd (Finset.mem_univ D) h
    have hcv : curveVel φ (ℓ (p.1 + (E p.1).mulVec 0)) a p.2 i =
        curveVel φ (ℓ p.1) a p.2 i := by simp only [Matrix.mulVec_zero, add_zero]
    dsimp only at ht
    rw [hcomp.deriv, hsum, hcv] at ht
    exact eq_add_of_sub_eq' ht
  obtain ⟨t1, ht1⟩ := hdVD 0
  obtain ⟨t2, ht2⟩ := hdVD 1
  have hroot_V : aK i (H_a p) * k p.1 a p.2 i ^ 4 *
      (Matrix.of ![fderiv ℂ H_a p V0, fderiv ℂ H_a p V1, fderiv ℂ H_a p V2]).det = 1 := by
    have hR := hRoot a p.2 i (by simpa only [Matrix.mulVec_zero, add_zero] using hi)
    simp only [Matrix.mulVec_zero, add_zero] at hR
    rw [hdV0, ht1, ht2]
    have hsh := ip2_det3_shear_general (if a then (1 : ℂ) else -1) (curveVel φ (ℓ p.1) a p.2 i)
      (u p.1 0 a p.2 i) (u p.1 1 a p.2 i) t1 t2
    unfold ip2Det3 at hsh
    rw [hsh]; exact hR
  let Bmat : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.of ![alphaVec5 L0, alphaVec5 L1, alphaVec5 V0, alphaVec5 V1, alphaVec5 V2]
  have hBmat_eq : Bmat = ip2Cmat a p.2 L0.2 L1.2 * ip2BlockE (E p.1) :=
    ip2_Bmat_eq_Cmat_blockE (E p.1) a p.2 L0.2 L1.2 L0 L1
      (funext fun m => ip2_alphaSpaceVec_eval E a 0 p m)
      (funext fun m => ip2_alphaSpaceVec_eval E a 1 p m) rfl rfl
  have hBmat_det : Bmat.det = (if a then (-1 : ℂ) else 1) * (E p.1).det := by
    rw [hBmat_eq, Matrix.det_mul, ip2_det5_Cmat a p.2 L0.2 L1.2, ip2_det5_blockE (E p.1)]
  have hBmat_ne : Bmat.det ≠ 0 := by
    rw [hBmat_det]; refine mul_ne_zero ?_ hE_det; cases a <;> norm_num
  have hBmat_t_inv : Bmatᵀ * (Bmatᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hBmat_ne))
  let coeff : IP2 → Fin 5 → ℂ := fun W => (Bmatᵀ)⁻¹.mulVec (alphaVec5 W)
  have hW_expand : ∀ W : IP2,
      W = coeff W 0 • L0 + coeff W 1 • L1 + coeff W 2 • V0 + coeff W 3 • V1 + coeff W 4 • V2 := by
    intro W
    apply ip2_alphaVec5_injective
    have hmul : Bmatᵀ.mulVec (coeff W) = alphaVec5 W := by
      dsimp only [coeff]; rw [Matrix.mulVec_mulVec, hBmat_t_inv, Matrix.one_mulVec]
    rw [← hmul]
    simp only [ip2_alphaVec5_add, ip2_alphaVec5_smul]
    funext c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_five,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Bmat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    ring
  let Wvec : Fin 3 → IP2 := ![W₀, W₁, W₂]
  let D3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r c =>
    match c with | 0 => coeff (Wvec r) 2 | 1 => coeff (Wvec r) 3 | 2 => coeff (Wvec r) 4
  let C32 : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun r c =>
    match c with | 0 => coeff (Wvec r) 0 | 1 => coeff (Wvec r) 1
  let M5 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun r c =>
    match r with
    | 0 => if c = 0 then 1 else 0
    | 1 => if c = 1 then 1 else 0
    | 2 => match c with | 0 => C32 0 0 | 1 => C32 0 1 | 2 => D3 0 0 | 3 => D3 0 1 | 4 => D3 0 2
    | 3 => match c with | 0 => C32 1 0 | 1 => C32 1 1 | 2 => D3 1 0 | 3 => D3 1 1 | 4 => D3 1 2
    | 4 => match c with | 0 => C32 2 0 | 1 => C32 2 1 | 2 => D3 2 0 | 3 => D3 2 1 | 4 => D3 2 2
  have hM5_mul : Matrix.of ![alphaVec5 L0, alphaVec5 L1, alphaVec5 W₀, alphaVec5 W₁, alphaVec5 W₂] =
      M5 * Bmat := by
    have hrow : ∀ (W : IP2) (c : Fin 5),
        alphaVec5 W c = coeff W 0 * alphaVec5 L0 c + coeff W 1 * alphaVec5 L1 c +
          coeff W 2 * alphaVec5 V0 c + coeff W 3 * alphaVec5 V1 c + coeff W 4 * alphaVec5 V2 c := by
      intro W c
      conv_lhs => rw [hW_expand W]
      simp only [ip2_alphaVec5_add, ip2_alphaVec5_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ext r c
    match r with
    | 0 => simp [M5, Bmat, Matrix.mul_apply]
    | 1 => simp [M5, Bmat, Matrix.mul_apply]
    | 2 =>
      simpa only [M5, Bmat, D3, C32, Wvec, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] using hrow W₀ c
    | 3 =>
      simpa only [M5, Bmat, D3, C32, Wvec, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] using hrow W₁ c
    | 4 =>
      simpa only [M5, Bmat, D3, C32, Wvec, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] using hrow W₂ c
  have hRHS_eq : alphaThreeForm g E a p W₀ W₁ W₂ = D3.det := by
    unfold alphaThreeForm
    rw [show alphaField g E a 0 p = L0 from rfl, show alphaField g E a 1 p = L1 from rfl,
      hM5_mul, Matrix.det_mul, ip2_det5_upper_id D3 C32, hBmat_det, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    cases a <;> (simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hE_det])
  have hH_mul : Matrix.of ![fderiv ℂ H_a p W₀, fderiv ℂ H_a p W₁, fderiv ℂ H_a p W₂] =
      D3 * Matrix.of ![fderiv ℂ H_a p V0, fderiv ℂ H_a p V1, fderiv ℂ H_a p V2] := by
    have hker0 : fderiv ℂ H_a p L0 = 0 := hker 0
    have hker1 : fderiv ℂ H_a p L1 = 0 := hker 1
    have hdW : ∀ W : IP2, fderiv ℂ H_a p W =
        coeff W 2 • fderiv ℂ H_a p V0 + coeff W 3 • fderiv ℂ H_a p V1 +
          coeff W 4 • fderiv ℂ H_a p V2 := by
      intro W
      conv_lhs => rw [hW_expand W]
      simp only [map_add, map_smul, hker0, hker1, smul_zero, zero_add]
    ext r c
    match r with
    | 0 =>
      have h := congrFun (hdW W₀) c
      simpa only [D3, Wvec, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    | 1 =>
      have h := congrFun (hdW W₁) c
      simpa only [D3, Wvec, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    | 2 =>
      have h := congrFun (hdW W₂) c
      simpa only [D3, Wvec, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  rw [hRHS_eq, hH_mul, Matrix.det_mul]
  calc aK i (H_a p) * k p.1 a p.2 i ^ 4 *
        (D3.det * (Matrix.of ![fderiv ℂ H_a p V0, fderiv ℂ H_a p V1, fderiv ℂ H_a p V2]).det)
      = D3.det * (aK i (H_a p) * k p.1 a p.2 i ^ 4 *
          (Matrix.of ![fderiv ℂ H_a p V0, fderiv ℂ H_a p V1, fderiv ℂ H_a p V2]).det) := by ring
    _ = D3.det := by rw [hroot_V, mul_one]

/-! ### Main Theorem -/

theorem S_7_1_ordinary_incidence_pullback_v1
    (hNorthThm : T_7_1_ordinary_incidence_north)
    (hOsgood : T_holo_osgood) :
    T_7_1_ordinary_incidence_pullback := by
  intro ι U O φ ℓ lam aK τ β_coc κ hU
  obtain ⟨r, g, E, u, k, hr, hHol, hg_an, hg_sym, hg0, hE_an, hE0, hE_orth, hAt, hk0,
    hk_diff, hu_diff, hB_tr, hprimed_cont, hNorth⟩ := hNorthThm hU
  have hAtlas : IsHoloAtlas 3 U O φ := hU.1.1
  have hτ_diff : ∀ i', DifferentiableOn ℂ (τ i') (U i') := hU.1.2.2.2.2.2.2.2.1
  have hE_det : ∀ x ∈ ball (0 : Point) r, (E x).det ≠ 0 :=
    fun x hx => isUnit_iff_ne_zero.mp (hE_orth x hx).1
  -- South chart (`a = true`) for `ξ ≠ 0` via `swap`
  have hSouth_ne : ∀ (p : IP2) (i : ι), p.1 ∈ ball (0 : Point) r → p.2 ≠ 0 →
      AtlasInChart O (ℓ p.1 true p.2) i →
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 true q.2) i) p (alphaField g E true C p) = 0) ∧
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : IP2 => k q.1 true q.2 i) p (alphaField g E true C p) =
          alphaLineAlpha (primedSpinConnDir g E p.1 (alphaSpaceVec E true C p)) true p.2 *
            k p.1 true p.2 i) ∧
      (∀ W : IP2,
        k p.1 true p.2 i ^ 2 *
          τ i (atlasCoord φ (ℓ p.1 true p.2) i)
            (fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 true q.2) i) p W) =
          alphaThetaForm g E true p W) := by
    intro p i hx hξ hi
    let swap : IP2 → IP2 := fun q => (q.1, q.2⁻¹)
    obtain ⟨W_t, hWt_open, hpWt, hWt_sub, hWt_inU, _⟩ :=
      ip2_open_chart_nbhd_at hOsgood hAtlas true (hHol true) hx p.2 hi
    have hsame_ev : ∀ᶠ q in 𝓝 p,
        q.1 ∈ ball (0 : Point) r ∧ q.2 ≠ 0 ∧
        AtlasInChart O (ℓ q.1 true q.2) i ∧
        AtlasInChart O (ℓ q.1 false q.2⁻¹) i ∧
        atlasCoord φ (ℓ q.1 true q.2) i = atlasCoord φ (ℓ q.1 false q.2⁻¹) i ∧
        k q.1 true q.2 i = q.2 * k q.1 false q.2⁻¹ i := by
      have hne_ev : ∀ᶠ q : IP2 in 𝓝 p, q.2 ≠ 0 :=
        continuousAt_snd.preimage_mem_nhds (isOpen_ne.mem_nhds hξ)
      filter_upwards [hWt_open.mem_nhds hpWt, hne_ev] with q hq hqne
      have hqB : q.1 ∈ ball (0 : Point) r := (hWt_sub hq).1
      have hqi := (hWt_inU q hq).1
      have hsame : AtlasSame O φ (ℓ q.1 true q.2) (ℓ q.1 false q.2⁻¹) :=
        (hAt q.1 hqB).1.1 true q.2 false q.2⁻¹ (Or.inr ⟨by decide, hqne, rfl⟩)
      obtain ⟨hqi_f, hcoord_eq⟩ := ip2_atlasSame_inChart_and_coord hAtlas hsame hqi
      have hk_rel : k q.1 false q.2⁻¹ i = q.2⁻¹ * k q.1 true (q.2⁻¹)⁻¹ i :=
        (hAt q.1 hqB).2.2.1.2.2.1 q.2⁻¹ i (inv_ne_zero hqne) hqi_f (by rwa [inv_inv])
      rw [inv_inv] at hk_rel
      have hk_eq : k q.1 true q.2 i = q.2 * k q.1 false q.2⁻¹ i := by
        rw [hk_rel]; field_simp [hqne]
      exact ⟨hqB, hqne, hqi, hqi_f, hcoord_eq, hk_eq⟩
    have hp_self := hsame_ev.self_of_nhds
    have hp_in_f : AtlasInChart O (ℓ p.1 false p.2⁻¹) i := hp_self.2.2.2.1
    obtain ⟨W_f, hWf_open, hspWf, hWf_sub, hWf_inU, hHf_an⟩ :=
      ip2_open_chart_nbhd_at hOsgood hAtlas false (hHol false) hx p.2⁻¹ hp_in_f
    have hswap_df : HasFDerivAt swap
        ((ContinuousLinearMap.fst ℂ Point ℂ).prod ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ Point ℂ)) p := by
      have hinv_d : HasDerivAt (fun z : ℂ => z⁻¹) (-(p.2 ^ 2)⁻¹) p.2 := hasDerivAt_inv hξ
      have hsnd_inv : HasFDerivAt (fun q : IP2 => q.2⁻¹)
          ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ Point ℂ) p := by
        have h1 := hinv_d.hasFDerivAt.comp p hasFDerivAt_snd
        have hclm : (ContinuousLinearMap.toSpanSingleton ℂ (-(p.2 ^ 2)⁻¹)).comp
            (ContinuousLinearMap.snd ℂ Point ℂ) =
            (-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ Point ℂ :=
          ContinuousLinearMap.ext fun W => by simp [smul_eq_mul, mul_comm]
        rwa [hclm] at h1
      exact hasFDerivAt_fst.prodMk hsnd_inv
    have hswap_apply : ∀ W : IP2, fderiv ℂ swap p W = (W.1, -((p.2 ^ 2)⁻¹) * W.2) := by
      intro W; rw [hswap_df.fderiv]; rfl
    have hHf_diff : DifferentiableAt ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 false q.2) i) (swap p) :=
      differentiableAt_pi.mpr fun c => (hHf_an c (swap p) hspWf).differentiableAt
    have hkf_diff : DifferentiableAt ℂ (fun q : IP2 => k q.1 false q.2 i) (swap p) :=
      (hk_diff false i).differentiableAt
        (Filter.mem_of_superset (hWf_open.mem_nhds hspWf) fun q hq => ⟨(hWf_sub hq).1, (hWf_inU q hq).1⟩)
    have hH_chain : ∀ W : IP2,
        fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 true q.2) i) p W =
          fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 false q.2) i) (swap p) (fderiv ℂ swap p W) := by
      intro W
      have hev : (fun q : IP2 => atlasCoord φ (ℓ q.1 true q.2) i) =ᶠ[𝓝 p]
          (fun q : IP2 => atlasCoord φ (ℓ (swap q).1 false (swap q).2) i) :=
        hsame_ev.mono fun q hq => hq.2.2.2.2.1
      rw [hev.fderiv_eq]
      change fderiv ℂ ((fun q : IP2 => atlasCoord φ (ℓ q.1 false q.2) i) ∘ swap) p W = _
      rw [(hHf_diff.hasFDerivAt.comp p hswap_df).fderiv, hswap_df.fderiv]; rfl
    have hk_chain : ∀ W : IP2,
        fderiv ℂ (fun q : IP2 => k q.1 true q.2 i) p W =
          W.2 * k p.1 false p.2⁻¹ i +
            p.2 * fderiv ℂ (fun q : IP2 => k q.1 false q.2 i) (swap p) (fderiv ℂ swap p W) := by
      intro W
      have hev : (fun q : IP2 => k q.1 true q.2 i) =ᶠ[𝓝 p]
          (fun q : IP2 => q.2 * k (swap q).1 false (swap q).2 i) :=
        hsame_ev.mono fun q hq => hq.2.2.2.2.2
      rw [hev.fderiv_eq]
      have hkc : HasFDerivAt (fun q : IP2 => k (swap q).1 false (swap q).2 i)
          ((fderiv ℂ (fun q : IP2 => k q.1 false q.2 i) (swap p)).comp (fderiv ℂ swap p)) p := by
        rw [hswap_df.fderiv]
        exact hkf_diff.hasFDerivAt.comp p hswap_df
      have hprod := hasFDerivAt_snd.fun_mul hkc
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        show (ContinuousLinearMap.snd ℂ Point ℂ) W = W.2 from rfl]
      ring
    have hL_swap : ∀ C : SpinIndex,
        fderiv ℂ swap p (alphaField g E true C p) = p.2 • alphaField g E false C (swap p) := by
      intro C
      rw [hswap_apply]
      refine Prod.ext ?_ ?_
      · simp only [alphaField, alphaHorizLift, Prod.smul_fst]
        exact ip2_alphaSpaceVec_true_eq_smul E C p.1 p.2 hξ
      · simp only [alphaField, alphaHorizLift, Bool.false_eq_true, ↓reduceIte, Prod.smul_snd,
          smul_eq_mul, one_mul, neg_one_mul]
        rw [ip2_alphaSpaceVec_true_eq_smul E C p.1 p.2 hξ, ip2_primedSpinConnDir_smul,
          ip2_alphaSpinQuad_smul, ip2_alphaSpinQuad_true_eq _ p.2 hξ]
        dsimp only [swap]
        field_simp [hξ]
    obtain ⟨hN1, hN2, hN3⟩ := hNorth (swap p) i hx hp_in_f
    refine ⟨?_, ?_, ?_⟩
    · intro C
      rw [hH_chain, hL_swap C, map_smul, hN1 C, smul_zero]
    · intro C
      rw [hk_chain, hL_swap C, map_smul, smul_eq_mul, hN2 C]
      have hkf : k p.1 true p.2 i = p.2 * k p.1 false p.2⁻¹ i := hp_self.2.2.2.2.2
      have hsp_eq := ip2_alphaSpaceVec_true_eq_smul E C p.1 p.2 hξ
      have hB_eq : primedSpinConnDir g E p.1 (alphaSpaceVec E true C p) =
          p.2 • primedSpinConnDir g E p.1 (alphaSpaceVec E false C (swap p)) := by
        rw [hsp_eq, ip2_primedSpinConnDir_smul]
      have hL2 : (alphaField g E true C p).2 =
          -(p.2 ^ 3 * alphaSpinQuad (primedSpinConnDir g E p.1 (alphaSpaceVec E false C (swap p))) false p.2⁻¹) := by
        simp only [alphaField, alphaHorizLift, ↓reduceIte, neg_one_mul]
        rw [hB_eq, ip2_alphaSpinQuad_smul, ip2_alphaSpinQuad_true_eq _ p.2 hξ]; ring
      rw [hL2, hB_eq, hkf]
      have htr := hB_tr p.1 hx (alphaSpaceVec E false C (swap p))
      have halg := ip2_alphaLineAlpha_true_swap _ htr p.2 hξ
      linear_combination (p.2 * k p.1 false p.2⁻¹ i) * halg
    · intro W
      rw [hH_chain, hp_self.2.2.2.2.2, hp_self.2.2.2.2.1]
      have h3 := hN3 (fderiv ℂ swap p W)
      have hstep : (p.2 * k p.1 false p.2⁻¹ i) ^ 2 *
            τ i (atlasCoord φ (ℓ p.1 false p.2⁻¹) i)
              (fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 false q.2) i) (swap p) (fderiv ℂ swap p W)) =
          p.2 ^ 2 * alphaThetaForm g E false (swap p) (fderiv ℂ swap p W) := by
        linear_combination p.2 ^ 2 * h3
      rw [hstep, hswap_apply]
      simp only [alphaThetaForm, swap, Bool.false_eq_true, ↓reduceIte]
      rw [ip2_alphaSpinQuad_true_eq _ p.2 hξ]
      field_simp [hξ]
  -- South chart (`a = true`) for ALL `ξ` (including `ξ = 0` by continuity)
  have hSouth : ∀ (p : IP2) (i : ι), p.1 ∈ ball (0 : Point) r → AtlasInChart O (ℓ p.1 true p.2) i →
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 true q.2) i) p (alphaField g E true C p) = 0) ∧
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : IP2 => k q.1 true q.2 i) p (alphaField g E true C p) =
          alphaLineAlpha (primedSpinConnDir g E p.1 (alphaSpaceVec E true C p)) true p.2 *
            k p.1 true p.2 i) ∧
      (∀ W : IP2,
        k p.1 true p.2 i ^ 2 *
          τ i (atlasCoord φ (ℓ p.1 true p.2) i)
            (fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 true q.2) i) p W) =
          alphaThetaForm g E true p W) := by
    intro p i hx hi
    by_cases hξ : p.2 ≠ 0
    · exact hSouth_ne p i hx hξ hi
    · push Not at hξ
      obtain ⟨W_t, hWt_open, hpWt, hWt_sub, hWt_inU, hHt_an⟩ :=
        ip2_open_chart_nbhd_at hOsgood hAtlas true (hHol true) hx p.2 hi
      let H_t : IP2 → (Fin 3 → ℂ) := fun q => atlasCoord φ (ℓ q.1 true q.2) i
      let k_t : IP2 → ℂ := fun q => k q.1 true q.2 i
      have hHt_an_p : AnalyticAt ℂ H_t p := AnalyticAt.pi fun c => hHt_an c p hpWt
      have hkt_an : AnalyticOnNhd ℂ k_t W_t :=
        hOsgood IP2 W_t k_t hWt_open fun q hq =>
          (hk_diff true i q ⟨(hWt_sub hq).1, (hWt_inU q hq).1⟩).mono
            fun q' hq' => ⟨(hWt_sub hq').1, (hWt_inU q' hq').1⟩
      have hkt_an_p : AnalyticAt ℂ k_t p := hkt_an p hpWt
      let seq : ℕ → IP2 := fun n => (p.1, ((n + 1 : ℕ) : ℂ)⁻¹)
      have hseq_tend : Tendsto seq atTop (𝓝 p) := by
        have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
          simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
            Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
        have hp_eq : p = (p.1, (0 : ℂ)) := Prod.ext rfl hξ
        rw [hp_eq]
        exact tendsto_const_nhds.prodMk_nhds h2
      have hseq_ev : ∀ᶠ n in atTop, seq n ∈ W_t ∧ (seq n).2 ≠ 0 := by
        filter_upwards [hseq_tend (hWt_open.mem_nhds hpWt)] with n hn
        refine ⟨hn, inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩
      have hBdir_cont : ∀ (v : IP2 → Point), (∀ m, ContinuousAt (fun q => v q m) p) →
          ∀ p' q', ContinuousAt (fun q => primedSpinConnDir g E q.1 (v q) p' q') p := by
        intro v hv p' q'
        change ContinuousAt (fun q => ∑ m : Index, v q m * primedSpinConn g E q.1 m p' q') p
        exact ip2_continuousAt_sum Finset.univ fun m _ =>
          (hv m).mul ((hprimed_cont m p' q' p.1 hx).comp continuousAt_fst)
      have hspace_cont : ∀ C : SpinIndex, ∀ m : Index,
          ContinuousAt (fun q => alphaSpaceVec E true C q m) p := by
        intro C m
        have heq : (fun q : IP2 => alphaSpaceVec E true C q m) =
            fun q => -E q.1 m (C, 0) + q.2 * E q.1 m (C, 1) := by
          funext q; simpa only [↓reduceIte] using ip2_alphaSpaceVec_eval E true C q m
        rw [heq]
        exact ((hE_an m (C, 0) p.1 hx).continuousAt.comp continuousAt_fst).neg.add
          (continuousAt_snd.mul ((hE_an m (C, 1) p.1 hx).continuousAt.comp continuousAt_fst))
      have hquad_cont : ∀ (M : IP2 → SpinConnectionAlgebra.SpinMatrix),
          (∀ p' q', ContinuousAt (fun q => M q p' q') p) →
          ContinuousAt (fun q => alphaSpinQuad (M q) true q.2) p := by
        intro M hM
        unfold alphaSpinQuad
        refine ip2_continuousAt_sum Finset.univ fun A' _ =>
          ip2_continuousAt_sum Finset.univ fun B' _ => ?_
        have hlow : ContinuousAt (fun q : IP2 => alphaPiLow true q.2 A') p := by
          simp only [alphaPiLow, ↓reduceIte]
          split_ifs
          · exact continuousAt_snd
          · exact continuousAt_const
        have hup : ContinuousAt (fun q : IP2 => alphaPiUp true q.2 B') p := by
          unfold alphaPiUp
          refine ip2_continuousAt_sum Finset.univ fun C' _ => continuousAt_const.mul ?_
          simp only [alphaPiLow, ↓reduceIte]
          split_ifs
          · exact continuousAt_snd
          · exact continuousAt_const
        exact (hlow.mul (hM A' B')).mul hup
      have hL_cont : ∀ C : SpinIndex, ContinuousAt (alphaField g E true C) p := by
        intro C
        refine ContinuousAt.prodMk ?_ ?_
        · exact continuousAt_pi.mpr (hspace_cont C)
        · exact continuousAt_const.mul (hquad_cont _ (hBdir_cont _ (hspace_cont C)))
      refine ⟨?_, ?_, ?_⟩
      · intro C
        have hc : ContinuousAt (fun q => fderiv ℂ H_t q (alphaField g E true C q)) p :=
          hHt_an_p.fderiv.continuousAt.clm_apply (hL_cont C)
        have hev : ∀ᶠ n in atTop, fderiv ℂ H_t (seq n) (alphaField g E true C (seq n)) = 0 :=
          hseq_ev.mono fun n ⟨hnW, hne⟩ =>
            (hSouth_ne (seq n) i (hWt_sub hnW).1 hne (hWt_inU _ hnW).1).1 C
        exact tendsto_nhds_unique (hc.tendsto.comp hseq_tend)
          (tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm))
      · intro C
        have hcL : ContinuousAt (fun q => fderiv ℂ k_t q (alphaField g E true C q)) p :=
          hkt_an_p.fderiv.continuousAt.clm_apply (hL_cont C)
        have hcR : ContinuousAt (fun q =>
            alphaLineAlpha (primedSpinConnDir g E q.1 (alphaSpaceVec E true C q)) true q.2 * k_t q) p := by
          have hB := hBdir_cont _ (hspace_cont C)
          have ha : ContinuousAt (fun q =>
              alphaLineAlpha (primedSpinConnDir g E q.1 (alphaSpaceVec E true C q)) true q.2) p := by
            simp only [alphaLineAlpha, ↓reduceIte]
            exact (hB 0 0).sub ((hB 0 1).mul continuousAt_snd)
          exact ha.mul hkt_an_p.continuousAt
        have hev : ∀ᶠ n in atTop,
            fderiv ℂ k_t (seq n) (alphaField g E true C (seq n)) =
              alphaLineAlpha (primedSpinConnDir g E (seq n).1 (alphaSpaceVec E true C (seq n))) true (seq n).2 *
                k_t (seq n) :=
          hseq_ev.mono fun n ⟨hnW, hne⟩ =>
            (hSouth_ne (seq n) i (hWt_sub hnW).1 hne (hWt_inU _ hnW).1).2.1 C
        exact tendsto_nhds_unique (hcL.tendsto.comp hseq_tend)
          ((hcR.tendsto.comp hseq_tend).congr' (hev.mono fun n hn => hn.symm))
      · intro W
        have hτ_cont : ContinuousAt (fun q => τ i (H_t q)) p :=
          ContinuousAt.comp (f := H_t) (g := τ i)
            ((hτ_diff i).differentiableAt ((hAtlas.1 i).mem_nhds (hWt_inU p hpWt).2)).continuousAt
            hHt_an_p.continuousAt
        have hcL : ContinuousAt (fun q => k_t q ^ 2 * τ i (H_t q) (fderiv ℂ H_t q W)) p :=
          (hkt_an_p.continuousAt.pow 2).mul
            (hτ_cont.clm_apply (hHt_an_p.fderiv.continuousAt.clm_apply continuousAt_const))
        have hcR : ContinuousAt (fun q => alphaThetaForm g E true q W) p := by
          simp only [alphaThetaForm, ↓reduceIte]
          exact continuousAt_const.add
            (hquad_cont _ (hBdir_cont (fun _ => W.1) fun _ => continuousAt_const))
        have hev : ∀ᶠ n in atTop,
            k_t (seq n) ^ 2 * τ i (H_t (seq n)) (fderiv ℂ H_t (seq n) W) =
              alphaThetaForm g E true (seq n) W :=
          hseq_ev.mono fun n ⟨hnW, hne⟩ =>
            (hSouth_ne (seq n) i (hWt_sub hnW).1 hne (hWt_inU _ hnW).1).2.2 W
        exact tendsto_nhds_unique (hcL.tendsto.comp hseq_tend)
          ((hcR.tendsto.comp hseq_tend).congr' (hev.mono fun n hn => hn.symm))
  -- Combine both charts and invoke standalone `ip2_alphaThreeForm_identity`
  refine ⟨r, g, E, u, k, hr, hHol, hg_an, hg_sym, hg0, hE_an, hE0, hE_orth, hAt, hk0, hk_diff, hu_diff, ?_⟩
  intro a p i hx hi
  have h123 :
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) p (alphaField g E a C p) = 0) ∧
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : IP2 => k q.1 a q.2 i) p (alphaField g E a C p) =
          alphaLineAlpha (primedSpinConnDir g E p.1 (alphaSpaceVec E a C p)) a p.2 *
            k p.1 a p.2 i) ∧
      (∀ W : IP2,
        k p.1 a p.2 i ^ 2 *
          τ i (atlasCoord φ (ℓ p.1 a p.2) i)
            (fderiv ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) p W) =
          alphaThetaForm g E a p W) := by
    cases a
    · exact hNorth p i hx hi
    · exact hSouth p i hx hi
  refine ⟨h123.1, h123.2.1, h123.2.2, ?_⟩
  intro W₀ W₁ W₂
  obtain ⟨W_a, _, hpWa, _, _, hHa_an⟩ :=
    ip2_open_chart_nbhd_at hOsgood hAtlas a (hHol a) hx p.2 hi
  have hHa_diff : DifferentiableAt ℂ (fun q : IP2 => atlasCoord φ (ℓ q.1 a q.2) i) p :=
    differentiableAt_pi.mpr fun c => (hHa_an c p hpWa).differentiableAt
  exact ip2_alphaThreeForm_identity hi (hE_det p.1 hx) (hAt p.1 hx).2.1 (hAt p.1 hx).2.2.2
    hHa_diff h123.1 W₀ W₁ W₂

end ProjectiveTwistorEinsteinGerms.Cards
