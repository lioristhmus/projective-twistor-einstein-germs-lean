module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_short_leaf_quotient_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_short_leaf_atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped BigOperators Matrix Topology

/-! ### Part 1: Basic algebraic, coordinate, and chart-swap helpers -/

private theorem q_fin2_eq (A : SpinIndex) : A = 0 ∨ A = 1 :=
  match A with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem q_bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private theorem q_hasDerivAt_prodMk {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w : ℂ => (f w, g w)) (f', g') z := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h := hf.hasFDerivAt.prodMk hg.hasFDerivAt
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ f').prod
      (ContinuousLinearMap.toSpanSingleton ℂ g') =
      ContinuousLinearMap.toSpanSingleton ℂ (f', g') := by
    apply ContinuousLinearMap.ext; intro w; apply Prod.ext <;> simp
  rwa [heq] at h

private def qAlphaFreeLM (a : Bool) : Point →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun := alphaFree a
  map_add' x y := by cases a <;> rfl
  map_smul' c x := by cases a <;> rfl

private def qAlphaFreeCLM (a : Bool) : Point →L[ℂ] (Fin 2 → ℂ) :=
  (qAlphaFreeLM a).toContinuousLinearMap

private def qToLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem q_norm_alphaFree_le (a : Bool) (x : Point) : ‖alphaFree a x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun A => ?_)
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem q_norm_le_norm_toLp2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i)

private theorem q_alphaPiLow_swap (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) (A' : SpinIndex) :
    alphaPiLow a ζ A' = ζ * alphaPiLow (!a) ζ⁻¹ A' := by
  cases a <;> rcases q_fin2_eq A' with rfl | rfl <;>
    simp only [alphaPiLow, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Fin.isValue, one_ne_zero] <;> field_simp

private theorem q_alphaPiUp_swap (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) (A' : SpinIndex) :
    alphaPiUp a ζ A' = ζ * alphaPiUp (!a) ζ⁻¹ A' := by
  simp only [alphaPiUp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun B' _ => ?_)
  rw [q_alphaPiLow_swap a ζ hζ B']; ring

private theorem q_alphaSpaceVec_swap (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex)
    (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    alphaSpaceVec E a A p = p.2 • alphaSpaceVec E (!a) A (alphaChartSwap p) := by
  ext m
  simp only [alphaSpaceVec, alphaChartSwap, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs with h
  · rw [q_alphaPiUp_swap a p.2 hζ idx.2]; ring
  · ring

private theorem q_alphaSpinQuad_swap (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ)
    (hζ : ζ ≠ 0) :
    alphaSpinQuad B a ζ = ζ ^ 2 * alphaSpinQuad B (!a) ζ⁻¹ := by
  simp only [alphaSpinQuad, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun A' _ => Finset.sum_congr rfl (fun B' _ => ?_))
  rw [q_alphaPiLow_swap a ζ hζ A', q_alphaPiUp_swap a ζ hζ B']; ring

private theorem q_hasFDerivAt_alphaChartSwap (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    HasFDerivAt alphaChartSwap
      ((ContinuousLinearMap.fst ℂ Point ℂ).prod
        ((-((p.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℂ Point ℂ)) p := by
  have h1 : HasFDerivAt (fun q : Point × ℂ => q.1) (ContinuousLinearMap.fst ℂ Point ℂ) p :=
    (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Point × ℂ => q.2⁻¹)
      ((-((p.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℂ Point ℂ) p := by
    have hinv := (hasDerivAt_inv hζ).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
    have heq : ((ContinuousLinearMap.toSpanSingleton ℂ (-((p.2 ^ 2)⁻¹))).comp
        (ContinuousLinearMap.snd ℂ Point ℂ)) =
        ((-((p.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℂ Point ℂ) := by
      apply ContinuousLinearMap.ext; intro v
      change v.2 • (-((p.2 ^ 2)⁻¹)) = (-((p.2 ^ 2)⁻¹)) * v.2
      rw [smul_eq_mul, mul_comm]
    change HasFDerivAt (fun q : Point × ℂ => q.2⁻¹) _ p at hinv
    rwa [heq] at hinv
  exact h1.prodMk h2

private theorem q_fderiv_alphaChartSwap_alphaField (h : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex)
    (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    fderiv ℂ alphaChartSwap p (alphaField h E a A p) =
      p.2 • alphaField h E (!a) A (alphaChartSwap p) := by
  rw [(q_hasFDerivAt_alphaChartSwap p hζ).fderiv]
  apply Prod.ext
  · exact q_alphaSpaceVec_swap E a A p hζ
  · change (-((p.2 ^ 2)⁻¹)) * (alphaField h E a A p).2 =
      p.2 * (alphaField h E (!a) A (alphaChartSwap p)).2
    simp only [alphaField, alphaHorizLift]
    rw [q_alphaSpaceVec_swap E a A p hζ]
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
    rw [hquad_smul, q_alphaSpinQuad_swap _ a p.2 hζ]
    have hsw1 : (alphaChartSwap p).1 = p.1 := rfl
    have hsw2 : (alphaChartSwap p).2 = p.2⁻¹ := rfl
    rw [hsw1, hsw2]
    cases a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      field_simp

private theorem q_alphaField_eq_linComb_norm (h : MetricField) (E : Point → Matrix Index Index ℂ)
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

private theorem q_fderiv_alphaChartSwap_alphaFieldNorm (h : MetricField)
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
  simp_rw [q_fderiv_alphaChartSwap_alphaField h E a _ p hζ,
    q_alphaField_eq_linComb_norm h E (!a) (alphaChartSwap p) hdet,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Fin.sum_univ_two]
  simp only [← Finset.sum_smul]
  exact ⟨_, _, rfl⟩

/-! ### Part 2: Atlas equivalence, chart-change injectivity, and null alpha planes -/

private theorem atlasSame_refl {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) (p : ι × (Fin n → ℂ)) (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem atlasSame_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem atlasSame_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q s : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqs : AtlasSame O φ q s) : AtlasSame O φ p s := by
  have hc := hA.2.2.2.2.2.2.1 p.1 q.1 s.1 p.2 hpq.1 (by rw [hpq.2]; exact hqs.1)
  exact ⟨hc.1, hc.2.symm.trans (by rw [hpq.2]; exact hqs.2)⟩

private theorem atlasCoord_chart_change {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ (i, atlasCoord φ p i) p :=
    atlasSame_symm hA ⟨hi, rfl⟩
  have h2 : AtlasSame O φ p (j, atlasCoord φ p j) := ⟨hj, rfl⟩
  exact atlasSame_trans hA h1 h2

private theorem fderiv_phi_inj {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) (i j : ι) (z : Fin n → ℂ) (hz : z ∈ O i j) :
    Function.Injective (fderiv ℂ (φ i j) z) := by
  have hDiff1 : DifferentiableAt ℂ (φ i j) z :=
    (hA.2.2.2.1 i j).differentiableAt ((hA.2.1 i j).1.mem_nhds hz)
  have hDiff2 : DifferentiableAt ℂ (φ j i) (φ i j z) :=
    (hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds (hA.2.2.2.2.1 i j hz))
  have hEq : (fun w => φ j i (φ i j w)) =ᶠ[𝓝 z] id := by
    filter_upwards [(hA.2.1 i j).1.mem_nhds hz] with w hw
    exact hA.2.2.2.2.2.1 i j w hw
  have hComp : (fderiv ℂ (φ j i) (φ i j z)).comp (fderiv ℂ (φ i j) z) =
      ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
    have h1 := (hDiff2.hasFDerivAt.comp z hDiff1.hasFDerivAt).fderiv
    have h2 : fderiv ℂ (fun w => φ j i (φ i j w)) z = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
      simpa only [(hasFDerivAt_id z).fderiv] using (hEq.fderiv (𝕜 := ℂ)).self_of_nhds
    exact h1.symm.trans h2
  intro u v huv
  have h3 := congrArg (fun L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => L u) hComp
  have h4 := congrArg (fun L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => L v) hComp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3 h4
  rw [← h3, ← h4, huv]

private theorem deriv_atlasCoord_chart_change {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) (f : ℂ → ι × (Fin n → ℂ)) (z₀ : ℂ) (i j : ι)
    (hi : IsAtlasHolAt O φ f z₀ i) (hj : AtlasInChart O (f z₀) j) :
    deriv (fun z => atlasCoord φ (f z) j) z₀ =
      fderiv ℂ (φ i j) (atlasCoord φ (f z₀) i) (deriv (fun z => atlasCoord φ (f z) i) z₀) := by
  have hch₀ := atlasCoord_chart_change hA hi.1.self_of_nhds hj
  have hDiffφ : DifferentiableAt ℂ (φ i j) (atlasCoord φ (f z₀) i) :=
    (hA.2.2.2.1 i j).differentiableAt ((hA.2.1 i j).1.mem_nhds hch₀.1)
  have hNearInO : ∀ᶠ z in 𝓝 z₀, atlasCoord φ (f z) i ∈ O i j :=
    hi.2.continuousAt ((hA.2.1 i j).1.mem_nhds hch₀.1)
  have hEq : (fun z => atlasCoord φ (f z) j) =ᶠ[𝓝 z₀]
      (fun z => φ i j (atlasCoord φ (f z) i)) := by
    filter_upwards [hi.1, hNearInO] with z hzi hzo
    have hc := hA.2.2.2.2.2.2.1 (f z).1 i j (f z).2 hzi hzo
    exact hc.2.symm
  rw [hEq.deriv_eq]
  exact (hDiffφ.hasFDerivAt.comp_hasDerivAt z₀ hi.2.hasDerivAt).deriv

private theorem alphaSpaceVec_null (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hO : (E x)ᵀ * h x * E x = metric)
    (a : Bool) (ζ : ℂ) (A B : SpinIndex) :
    dotProduct (alphaSpaceVec E a A (x, ζ)) ((h x).mulVec (alphaSpaceVec E a B (x, ζ))) = 0 := by
  let u : Point := fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0
  let v : Point := fun idx => if idx.1 = B then alphaPiUp a ζ idx.2 else 0
  change dotProduct ((E x).mulVec u) ((h x).mulVec ((E x).mulVec v)) = 0
  have hpull : dotProduct ((E x).mulVec u) ((h x).mulVec ((E x).mulVec v)) =
      dotProduct u (((E x)ᵀ * h x * E x).mulVec v) := by
    calc dotProduct ((E x).mulVec u) ((h x).mulVec ((E x).mulVec v))
        = dotProduct (Matrix.vecMul u (E x)ᵀ) ((h x * E x).mulVec v) := by
            rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct u ((E x)ᵀ.mulVec ((h x * E x).mulVec v)) :=
            (Matrix.dotProduct_mulVec u (E x)ᵀ ((h x * E x).mulVec v)).symm
      _ = dotProduct u (((E x)ᵀ * h x * E x).mulVec v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hpull, hO]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, u, v, metric,
    epsilonLower]
  rcases q_fin2_eq A with rfl | rfl <;> rcases q_fin2_eq B with rfl | rfl <;>
    simp <;> ring

private theorem ker_fderiv_H_eq_span (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (r : ℝ)
    (U : Set (Fin 3 → ℂ)) (H : Point × ℂ → Fin 3 → ℂ)
    (Γ : (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (hΓAn : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U))
    (hHdiff : ∀ p : Point × ℂ, ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
      p.2 ∈ ball (0 : ℂ) 2 → DifferentiableAt ℂ H p)
    (hΓH : ∀ p : Point × ℂ, ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
      p.2 ∈ ball (0 : ℂ) 2 → Γ (alphaFree a p.1) (H p) = p)
    (hΓDeriv : ∀ z ∈ U, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      HasFDerivAt (fun mu : Fin 2 → ℂ => Γ mu z)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 0 (Γ lam z)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 1 (Γ lam z))) lam)
    (p : Point × ℂ) (hp1 : ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r)
    (hp2 : p.2 ∈ ball (0 : ℂ) 2) (hHpU : H p ∈ U)
    (W : Point × ℂ) (hker : fderiv ℂ H p W = 0) :
    W = (alphaFree a W.1 0) • alphaFieldNorm h E a 0 p +
        (alphaFree a W.1 1) • alphaFieldNorm h E a 1 p := by
  have hDomOpen : IsOpen {q : Point × ℂ |
      ‖(WithLp.toLp 2 q.1 : EuclideanSpace ℂ Index)‖ < r ∧ q.2 ∈ ball (0 : ℂ) 2} :=
    (isOpen_lt (qToLp2CLM.continuous.comp continuous_fst).norm continuous_const).inter
      (isOpen_ball.preimage continuous_snd)
  have hEq : (fun q : Point × ℂ => Γ (alphaFree a q.1) (H q)) =ᶠ[𝓝 p] id := by
    filter_upwards [hDomOpen.mem_nhds ⟨hp1, hp2⟩] with q hq
    exact hΓH q hq.1 hq.2
  have hflam : alphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff]
    have h1 := (q_norm_alphaFree_le a p.1).trans (q_norm_le_norm_toLp2 p.1)
    linarith [norm_nonneg (WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)]
  have hΓdiff : DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ q.1 q.2)
      (alphaFree a p.1, H p) := (hΓAn (alphaFree a p.1, H p) ⟨hflam, hHpU⟩).differentiableAt
  have hGderiv : HasFDerivAt (fun q : Point × ℂ => (alphaFree a q.1, H q))
      (((qAlphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ)).prod (fderiv ℂ H p)) p :=
    ((qAlphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.prodMk
      (hHdiff p hp1 hp2).hasFDerivAt
  have hComp := (hΓdiff.hasFDerivAt.comp p hGderiv).fderiv
  have hId : fderiv ℂ (fun q : Point × ℂ => Γ (alphaFree a q.1) (H q)) p =
      ContinuousLinearMap.id ℂ (Point × ℂ) := by
    simpa only [(hasFDerivAt_id p).fderiv] using (hEq.fderiv (𝕜 := ℂ)).self_of_nhds
  have hW1 : W = fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ q.1 q.2)
      (alphaFree a p.1, H p) (alphaFree a W.1, (0 : Fin 3 → ℂ)) := by
    have hev := congrArg (fun L : Point × ℂ →L[ℂ] Point × ℂ => L W) (hId.symm.trans hComp)
    change W = fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ q.1 q.2)
      (alphaFree a p.1, H p) (alphaFree a W.1, fderiv ℂ H p W) at hev
    rwa [hker] at hev
  have hinl : HasFDerivAt (fun mu : Fin 2 → ℂ => (mu, H p))
      (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) (alphaFree a p.1) :=
    (hasFDerivAt_id (𝕜 := ℂ) (alphaFree a p.1)).prodMk (hasFDerivAt_const (𝕜 := ℂ) (H p) (alphaFree a p.1))
  have hSlice := (hΓdiff.hasFDerivAt.comp (alphaFree a p.1) hinl).fderiv
  have hD := (hΓDeriv (H p) hHpU (alphaFree a p.1) hflam).fderiv
  have hW2 : fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ q.1 q.2)
      (alphaFree a p.1, H p) (alphaFree a W.1, (0 : Fin 3 → ℂ)) =
      (alphaFree a W.1 0) • alphaFieldNorm h E a 0 p +
      (alphaFree a W.1 1) • alphaFieldNorm h E a 1 p := by
    have h0 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => L (alphaFree a W.1))
      (hSlice.symm.trans hD)
    have hGH : Γ (alphaFree a p.1) (H p) = p := hΓH p hp1 hp2
    rw [hGH] at h0
    exact h0
  exact hW1.trans hW2

/-! ### Part 3: Open quotient map of `ℙ¹`, short-leaf step invariance, and Hausdorffness -/

private theorem isOpenQuotientMap_alphaP1 :
    IsOpenQuotientMap (Quotient.mk alphaP1Setoid) := by
  let : Setoid (Bool × ℂ) := alphaP1Setoid
  refine ⟨Quotient.mk'_surjective, continuous_quotient_mk', ?_⟩
  intro V hV
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have hEq : Quotient.mk alphaP1Setoid ⁻¹' (Quotient.mk alphaP1Setoid '' V) =
      V ∪ {p : Bool × ℂ | p.2 ≠ 0 ∧ (!p.1, p.2⁻¹) ∈ V} := by
    ext ⟨a, ζ⟩
    simp only [mem_preimage, mem_image, mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨b, η⟩, hmem, heq⟩
      have hrel : P1Same b η a ζ := Quotient.exact heq
      rcases hrel with ⟨rfl, rfl⟩ | ⟨hne, hη0, rfl⟩
      · exact Or.inl hmem
      · right
        have hb : b = !a := q_bool_eq_not_of_ne hne.symm
        refine ⟨inv_ne_zero hη0, ?_⟩
        rw [inv_inv, ← hb]; exact hmem
    · rintro (hmem | ⟨hζ0, hmem⟩)
      · exact ⟨(a, ζ), hmem, rfl⟩
      · refine ⟨(!a, ζ⁻¹), hmem, Quotient.sound (Or.inr ⟨?_, inv_ne_zero hζ0, (inv_inv ζ).symm⟩)⟩
        cases a <;> exact Bool.noConfusion
  change IsOpen (Quotient.mk alphaP1Setoid ⁻¹' (Quotient.mk alphaP1Setoid '' V))
  rw [hEq]
  refine hV.union (isOpen_iff_mem_nhds.mpr ?_)
  rintro ⟨a, ζ⟩ ⟨hζ0, hmem⟩
  have hcont : ContinuousAt (fun q : Bool × ℂ => (!q.1, q.2⁻¹)) (a, ζ) :=
    (continuous_of_discreteTopology.comp continuous_fst).continuousAt.prodMk
      ((continuousAt_inv₀ hζ0).comp (f := Prod.snd) continuous_snd.continuousAt)
  have hn1 : ∀ᶠ q : Bool × ℂ in 𝓝 (a, ζ), q.2 ≠ 0 :=
    continuous_snd.continuousAt (isOpen_ne.mem_nhds hζ0)
  have hn2 : ∀ᶠ q : Bool × ℂ in 𝓝 (a, ζ), (!q.1, q.2⁻¹) ∈ V := hcont (hV.mem_nhds hmem)
  filter_upwards [hn1, hn2] with q hq1 hq2
  exact ⟨hq1, hq2⟩

private theorem shortAlphaStep_implies_atlasSame
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r rH : ℝ)
    (hrH_le_R₀ : rH ≤ R₀) (h2r_rH : 2 * r < rH)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hDet : ∀ a (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0)
    (hΨAn : ∀ a, AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ (ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2)))
    (hΨInit : ∀ a, ∀ p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2, Ψ a 0 p = p)
    (hHAn : ∀ a, AnalyticOnNhd ℂ (H a) (ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2))
    (hdH_kill : ∀ a, ∀ p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2, ∀ A : SpinIndex,
      fderiv ℂ (H a) p (alphaFieldNorm h E a A p) = 0)
    (hΨFlow : ∀ a (p : Point × ℂ), ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
      p.2 ∈ ball (0 : ℂ) 2 → ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      H a (Ψ a lam p) = H a p ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ a mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 0 (Ψ a lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 1 (Ψ a lam p))) lam)
    (hEll_in : ∀ (x : Point) (a : Bool) (ζ : ℂ),
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r → ‖ζ‖ < 4 / 3 →
      H a (x, ζ) ∈ U a ∧ AtlasInChart O (ℓ x a ζ) a ∧ atlasCoord φ (ℓ x a ζ) a = H a (x, ζ))
    (hEll_out : ∀ (x : Point) (a : Bool) (ζ : ℂ),
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r → 3 / 4 < ‖ζ‖ →
      H (!a) (x, ζ⁻¹) ∈ U (!a) ∧ AtlasInChart O (ℓ x a ζ) (!a) ∧
        atlasCoord φ (ℓ x a ζ) (!a) = H (!a) (x, ζ⁻¹))
    (hEll_compat : ∀ (x : Point), ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
      ∀ a ζ a' ζ', P1Same a ζ a' ζ' → AtlasSame O φ (ℓ x a ζ) (ℓ x a' ζ'))
    {p₁ p₂ : AlphaShortDomain r} (hstep : shortAlphaStep Ψ r p₁ p₂)
    (a₁ : Bool) (ζ₁ : ℂ) (a₂ : Bool) (ζ₂ : ℂ)
    (hp₁ : p₁.2 = Quotient.mk alphaP1Setoid (a₁, ζ₁))
    (hp₂ : p₂.2 = Quotient.mk alphaP1Setoid (a₂, ζ₂)) :
    AtlasSame O φ (ℓ p₁.1.1 a₁ ζ₁) (ℓ p₂.1.1 a₂ ζ₂) := by
  obtain ⟨a, η₁, η₂, lam, hq₁, hq₂, hη₁, hη₂, hlam, hEnd, hPath⟩ := hstep
  have hP1 : P1Same a₁ ζ₁ a η₁ := Quotient.exact (hp₁.symm.trans hq₁)
  have hP2 : P1Same a η₂ a₂ ζ₂ := Quotient.exact (hq₂.symm.trans hp₂)
  suffices hMain : AtlasSame O φ (ℓ p₁.1.1 a η₁) (ℓ p₂.1.1 a η₂) by
    exact atlasSame_trans hAtlas (hEll_compat p₁.1.1 p₁.1.2 a₁ ζ₁ a η₁ hP1)
      (atlasSame_trans hAtlas hMain (hEll_compat p₂.1.1 p₂.1.2 a η₂ a₂ ζ₂ hP2))
  let γ : ℝ → Point × ℂ := fun t => Ψ a ((t : ℂ) • lam) (p₁.1.1, η₁)
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hlam' : ‖lam‖ < 2 * r := mem_ball_zero_iff.mp hlam
    nlinarith [ht.2, norm_nonneg lam]
  have hp₁H : (p₁.1.1, η₁) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 := by
    have h1 := (q_norm_le_norm_toLp2 p₁.1.1).trans_lt p₁.1.2
    exact ⟨mem_ball_zero_iff.mpr (by show ‖p₁.1.1‖ < rH; linarith [norm_nonneg p₁.1.1]), hη₁⟩
  have hγ0 : γ 0 = (p₁.1.1, η₁) := by
    dsimp only [γ]; rw [Complex.ofReal_zero, zero_smul, hΨInit a _ hp₁H]
  have hγ1 : γ 1 = (p₂.1.1, η₂) := by
    dsimp only [γ]; rw [Complex.ofReal_one, one_smul, hEnd]
  have hγCont (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt γ t := by
    have h1 : ContinuousAt (fun u : ℝ => ((u : ℂ) • lam, (p₁.1.1, η₁))) t :=
      ((Complex.continuous_ofReal.smul continuous_const).continuousAt).prodMk continuousAt_const
    exact (hΨAn a ((t : ℂ) • lam, (p₁.1.1, η₁)) ⟨hseg t ht, hp₁H⟩).continuousAt.comp
      (f := fun u : ℝ => ((u : ℂ) • lam, (p₁.1.1, η₁))) h1
  let P : ℝ → Prop := fun t => AtlasSame O φ (ℓ p₁.1.1 a η₁) (ℓ (γ t).1 a (γ t).2)
  have hP0 : P 0 := by
    dsimp only [P]; rw [hγ0]
    exact hEll_compat p₁.1.1 p₁.1.2 a η₁ a η₁ (Or.inl ⟨rfl, rfl⟩)
  have hLoc (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
      ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ,
        AtlasSame O φ (ℓ (γ t₀).1 a (γ t₀).2) (ℓ (γ t).1 a (γ t).2) := by
    by_cases hlt : ‖(γ t₀).2‖ < 4 / 3
    · have hn : ∀ᶠ t in 𝓝 t₀, ‖(γ t).2‖ < 4 / 3 :=
        ((continuous_snd.continuousAt.comp (f := γ) (hγCont t₀ ht₀)).norm) (isOpen_Iio.mem_nhds hlt)
      obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hn
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have ht_lt : ‖(γ t).2‖ < 4 / 3 := hsub (mem_ball.mp ht.2)
      have h0 := hEll_in (γ t₀).1 a (γ t₀).2 (hPath t₀ ht₀).1 hlt
      have h1 := hEll_in (γ t).1 a (γ t).2 (hPath t ht.1).1 ht_lt
      have hHeq : H a (γ t₀) = H a (γ t) := by
        have e0 := (hΨFlow a (p₁.1.1, η₁) p₁.1.2 hη₁ _ (hseg t₀ ht₀)).1
        have e1 := (hΨFlow a (p₁.1.1, η₁) p₁.1.2 hη₁ _ (hseg t ht.1)).1
        exact e0.trans e1.symm
      have hs0 : AtlasSame O φ (ℓ (γ t₀).1 a (γ t₀).2) (a, H a (γ t₀)) := ⟨h0.2.1, h0.2.2⟩
      have hs1 : AtlasSame O φ (a, H a (γ t)) (ℓ (γ t).1 a (γ t).2) :=
        atlasSame_symm hAtlas ⟨h1.2.1, h1.2.2⟩
      rw [hHeq] at hs0
      exact atlasSame_trans hAtlas hs0 hs1
    · have hgt : 3 / 4 < ‖(γ t₀).2‖ := by linarith
      have hn : ∀ᶠ t in 𝓝 t₀, 3 / 4 < ‖(γ t).2‖ :=
        ((continuous_snd.continuousAt.comp (f := γ) (hγCont t₀ ht₀)).norm) (isOpen_Ioi.mem_nhds hgt)
      obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hn
      refine ⟨δ, hδ, fun t ht => ?_⟩
      let J : Set ℝ := Icc (0 : ℝ) 1 ∩ ball t₀ δ
      have hJconv : Convex ℝ J := (convex_Icc 0 1).inter (convex_ball t₀ δ)
      let g : ℝ → Fin 3 → ℂ := fun u => H (!a) (alphaChartSwap (γ u))
      have hgD (u : ℝ) (hu : u ∈ J) : HasDerivAt g (0 : Fin 3 → ℂ) u := by
        have hu_gt : 3 / 4 < ‖(γ u).2‖ := hsub (mem_ball.mp hu.2)
        have hne : (γ u).2 ≠ 0 := norm_pos_iff.mp (by linarith)
        have hinv : (γ u).2⁻¹ ∈ ball (0 : ℂ) 2 := by
          rw [mem_ball_zero_iff, norm_inv]
          rw [inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]
          linarith
        have hu_x : (γ u).1 ∈ ball (0 : Point) rH := by
          have hx := (q_norm_le_norm_toLp2 (γ u).1).trans_lt (hPath u hu.1).1
          exact mem_ball_zero_iff.mpr (by linarith [norm_nonneg (γ u).1])
        have hsw_mem : alphaChartSwap (γ u) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
          ⟨hu_x, hinv⟩
        have hray : HasDerivAt (fun s : ℝ => (s : ℂ) • lam) lam u := by
          have h1 := (hasDerivAt_id u).smul_const lam
          convert h1 using 1
          · funext s; ext i; simp [Complex.real_smul]
          · ext i; simp
        have hDΨ := ((hΨFlow a (p₁.1.1, η₁) p₁.1.2 hη₁ _ (hseg u hu.1)).2.restrictScalars ℝ).comp_hasDerivAt u hray
        have hDsw := (q_hasFDerivAt_alphaChartSwap (γ u) hne).restrictScalars ℝ
        have hDH := (hHAn (!a) (alphaChartSwap (γ u)) hsw_mem).differentiableAt.hasFDerivAt.restrictScalars ℝ
        have hcomp := (hDH.comp (γ u) hDsw).comp_hasDerivAt u hDΨ
        have hdet : (alphaFreeMinor E (!a) (alphaChartSwap (γ u))).det ≠ 0 :=
          hDet (!a) (alphaChartSwap (γ u)) (ball_subset_ball hrH_le_R₀ hsw_mem.1)
            (ball_subset_ball (by norm_num) hsw_mem.2)
        have hzero : ((fderiv ℂ (H (!a)) (alphaChartSwap (γ u))).restrictScalars ℝ).comp
            (((ContinuousLinearMap.fst ℂ Point ℂ).prod
                ((-((γ u).2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ Point ℂ)).restrictScalars ℝ)
            ((((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                  (alphaFieldNorm h E a 0 (γ u)) +
                (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                  (alphaFieldNorm h E a 1 (γ u))).restrictScalars ℝ) lam) = 0 := by
          change fderiv ℂ (H (!a)) (alphaChartSwap (γ u))
            (((ContinuousLinearMap.fst ℂ Point ℂ).prod
                ((-((γ u).2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ Point ℂ))
              (lam 0 • alphaFieldNorm h E a 0 (γ u) + lam 1 • alphaFieldNorm h E a 1 (γ u))) = 0
          rw [← (q_hasFDerivAt_alphaChartSwap (γ u) hne).fderiv, map_add, map_smul, map_smul]
          obtain ⟨c00, c01, hc0⟩ := q_fderiv_alphaChartSwap_alphaFieldNorm h E a 0 (γ u) hne hdet
          obtain ⟨c10, c11, hc1⟩ := q_fderiv_alphaChartSwap_alphaFieldNorm h E a 1 (γ u) hne hdet
          rw [hc0, hc1, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
            map_add, map_smul, map_smul,
            hdH_kill (!a) _ hsw_mem 0, hdH_kill (!a) _ hsw_mem 1]
          simp
        change HasDerivAt g _ u at hcomp
        dsimp only [γ] at hzero hcomp
        rwa [hzero] at hcomp
      have hg_const : g t₀ = g t := by
        have hnorm : ‖g t - g t₀‖ ≤ 0 * ‖t - t₀‖ :=
          hJconv.norm_image_sub_le_of_norm_fderiv_le
            (fun u hu => (hgD u hu).differentiableAt)
            (fun u hu => by rw [(hgD u hu).hasFDerivAt.fderiv]; simp)
            ⟨ht₀, mem_ball_self hδ⟩ ht
        rw [zero_mul] at hnorm
        exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)).symm
      have h0 := hEll_out (γ t₀).1 a (γ t₀).2 (hPath t₀ ht₀).1 hgt
      have h1 := hEll_out (γ t).1 a (γ t).2 (hPath t ht.1).1 (hsub (mem_ball.mp ht.2))
      have hs0 : AtlasSame O φ (ℓ (γ t₀).1 a (γ t₀).2) (!a, g t₀) := ⟨h0.2.1, h0.2.2⟩
      have hs1 : AtlasSame O φ (!a, g t) (ℓ (γ t).1 a (γ t).2) :=
        atlasSame_symm hAtlas ⟨h1.2.1, h1.2.2⟩
      rw [hg_const] at hs0
      exact atlasSame_trans hAtlas hs0 hs1
  by_contra hNot1
  have hP1_not : ¬ P 1 := by
    intro hP1; dsimp only [P] at hP1; rw [hγ1] at hP1; exact hNot1 hP1
  classical
  let δf : ℝ → ℝ := fun t₀ => if h : t₀ ∈ Icc (0 : ℝ) 1 then (hLoc t₀ h).choose else 1
  have hδpos (t₀ : ℝ) : 0 < δf t₀ := by
    dsimp only [δf]; split_ifs with h
    · exact (hLoc t₀ h).choose_spec.1
    · exact zero_lt_one
  have hδspec (t₀ : ℝ) (h : t₀ ∈ Icc (0 : ℝ) 1) :
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ ball t₀ (δf t₀),
        AtlasSame O φ (ℓ (γ t₀).1 a (γ t₀).2) (ℓ (γ t).1 a (γ t).2) := by
    dsimp only [δf]; split_ifs
    exact (hLoc t₀ h).choose_spec.2
  let U_A : Set ℝ := ⋃ t₀ ∈ {u ∈ Icc (0 : ℝ) 1 | P u}, ball t₀ (δf t₀)
  let U_B : Set ℝ := ⋃ t₀ ∈ {u ∈ Icc (0 : ℝ) 1 | ¬ P u}, ball t₀ (δf t₀)
  have hUA : IsOpen U_A := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hUB : IsOpen U_B := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hCov : Icc (0 : ℝ) 1 ⊆ U_A ∪ U_B := by
    intro t ht
    by_cases hPt : P t
    · exact Or.inl (mem_biUnion ⟨ht, hPt⟩ (mem_ball_self (hδpos t)))
    · exact Or.inr (mem_biUnion ⟨ht, hPt⟩ (mem_ball_self (hδpos t)))
  have h0A : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ U_A :=
    ⟨⟨le_rfl, zero_le_one⟩, mem_biUnion ⟨⟨le_rfl, zero_le_one⟩, hP0⟩ (mem_ball_self (hδpos 0))⟩
  have h1B : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ U_B :=
    ⟨⟨zero_le_one, le_rfl⟩, mem_biUnion ⟨⟨zero_le_one, le_rfl⟩, hP1_not⟩ (mem_ball_self (hδpos 1))⟩
  obtain ⟨t, htI, htA, htB⟩ := isPreconnected_Icc U_A U_B hUA hUB hCov ⟨0, h0A⟩ ⟨1, h1B⟩
  rw [mem_iUnion₂] at htA htB
  obtain ⟨tA, ⟨htAI, hPtA⟩, ht_ballA⟩ := htA
  obtain ⟨tB, ⟨htBI, hPtB⟩, ht_ballB⟩ := htB
  have hPt : P t := atlasSame_trans hAtlas hPtA (hδspec tA htAI t ⟨htI, ht_ballA⟩)
  have hPtB' : P tB := atlasSame_trans hAtlas hPt (atlasSame_symm hAtlas (hδspec tB htBI t ⟨htI, ht_ballB⟩))
  exact hPtB hPtB'

private theorem short_alpha_open_and_t2
    (r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hΓAn : ∀ a, AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (hΓH : ∀ a (p : Point × ℂ), ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
      p.2 ∈ ball (0 : ℂ) 2 → Γ a (alphaFree a p.1) (H a p) = p)
    (hH_Gamma : ∀ a z, z ∈ U a → ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γ a lam z).2 ∈ ball (0 : ℂ) 2 ∧ H a (Γ a lam z) = z)
    (hEll_hol : ∀ a : Bool,
      IsAtlasHolOn O φ
        ({x : Point | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} ×ˢ Set.univ)
        (fun y : Point × ℂ => ℓ y.1 a y.2))
    (hEll_in : ∀ (x : Point) (a : Bool) (ζ : ℂ),
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r → ‖ζ‖ < 4 / 3 →
      H a (x, ζ) ∈ U a ∧ AtlasInChart O (ℓ x a ζ) a ∧ atlasCoord φ (ℓ x a ζ) a = H a (x, ζ))
    (hQuotIff : ∀ (p₁ p₂ : AlphaShortDomain r) (a₁ : Bool) (ζ₁ : ℂ) (a₂ : Bool) (ζ₂ : ℂ),
      p₁.2 = Quotient.mk alphaP1Setoid (a₁, ζ₁) →
      p₂.2 = Quotient.mk alphaP1Setoid (a₂, ζ₂) →
      (Quotient.mk (shortAlphaSetoid Ψ r) p₁ = Quotient.mk (shortAlphaSetoid Ψ r) p₂ ↔
        AtlasSame O φ (ℓ p₁.1.1 a₁ ζ₁) (ℓ p₂.1.1 a₂ ζ₂))) :
    IsOpenQuotientMap (Quotient.mk (shortAlphaSetoid Ψ r)) ∧
      T2Space (Quotient (shortAlphaSetoid Ψ r)) := by
  let : Setoid (AlphaShortDomain r) := shortAlphaSetoid Ψ r
  let B := {x : Point // ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r}
  let D := B × (Bool × ℂ)
  let qP1 : D → AlphaShortDomain r := Prod.map id (Quotient.mk alphaP1Setoid)
  have hqP1_open : IsOpenQuotientMap qP1 :=
    ⟨Function.Surjective.prodMap Function.surjective_id isOpenQuotientMap_alphaP1.surjective,
      continuous_id.prodMap isOpenQuotientMap_alphaP1.continuous,
      IsOpenMap.id.prodMap isOpenQuotientMap_alphaP1.isOpenMap⟩
  let Q := Quotient.mk (shortAlphaSetoid Ψ r)
  have hOpenQ : IsOpenQuotientMap Q := by
    refine ⟨Quotient.mk'_surjective, continuous_quotient_mk', ?_⟩
    intro W hW
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    change IsOpen (Q ⁻¹' (Q '' W))
    rw [← hqP1_open.isQuotientMap.isOpen_preimage]
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, a, ζ⟩ ⟨p₀, hp₀W, hp₀Eq⟩
    obtain ⟨⟨a₀, ζ₀⟩, hq₀⟩ := Quotient.exists_rep p₀.2
    let b : Bool := if ‖ζ₀‖ ≤ 1 then a₀ else !a₀
    let η : ℂ := if ‖ζ₀‖ ≤ 1 then ζ₀ else ζ₀⁻¹
    have hη_le : ‖η‖ ≤ 1 := by
      dsimp only [η]; split_ifs with hle
      · exact hle
      · have hgt : 1 < ‖ζ₀‖ := lt_of_not_ge hle
        rw [norm_inv]; exact inv_le_one_iff₀.mpr (Or.inr hgt.le)
    have hP1₀ : P1Same a₀ ζ₀ b η := by
      dsimp only [b, η]; split_ifs with hle
      · exact Or.inl ⟨rfl, rfl⟩
      · have hgt : 1 < ‖ζ₀‖ := lt_of_not_ge hle
        refine Or.inr ⟨?_, norm_pos_iff.mp (by linarith), rfl⟩
        cases a₀ <;> decide
    have hq₀' : p₀.2 = Quotient.mk alphaP1Setoid (b, η) :=
      hq₀.symm.trans (Quotient.sound hP1₀)
    have hSame : AtlasSame O φ (ℓ x.1 a ζ) (ℓ p₀.1.1 b η) :=
      (hQuotIff (qP1 (x, (a, ζ))) p₀ a ζ b η rfl hq₀').mp hp₀Eq.symm
    have hIn₀ := hEll_in p₀.1.1 b η p₀.1.2 (by linarith)
    let z₀ : Fin 3 → ℂ := H b (p₀.1.1, η)
    let lam₀ : Fin 2 → ℂ := alphaFree b p₀.1.1
    have hlam₀ : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      have h1 := (q_norm_alphaFree_le b p₀.1.1).trans (q_norm_le_norm_toLp2 p₀.1.1)
      linarith [p₀.1.2, norm_nonneg (WithLp.toLp 2 p₀.1.1 : EuclideanSpace ℂ Index)]
    have hGH₀ : Γ b lam₀ z₀ = (p₀.1.1, η) :=
      hΓH b (p₀.1.1, η) p₀.1.2 (mem_ball_zero_iff.mpr (by linarith))
    have hSameZ₀ : AtlasSame O φ (ℓ x.1 a ζ) (b, z₀) :=
      atlasSame_trans hAtlas hSame ⟨hIn₀.2.1, hIn₀.2.2⟩
    have hcΓ : ContinuousAt (fun z' : Fin 3 → ℂ => Γ b lam₀ z') z₀ :=
      (hΓAn b (lam₀, z₀) ⟨hlam₀, hIn₀.1⟩).continuousAt.comp
        (f := fun z' : Fin 3 → ℂ => (lam₀, z')) (continuousAt_const.prodMk continuousAt_id)
    have hW_open : IsOpen (qP1 ⁻¹' W) := hW.preimage hqP1_open.continuous
    have hp₀_pre : (p₀.1, (b, η)) ∈ qP1 ⁻¹' W := by
      show (p₀.1, Quotient.mk alphaP1Setoid (b, η)) ∈ W
      rw [← hq₀']; exact hp₀W
    have hNearΓ_norm : ∀ᶠ z' in 𝓝 z₀,
        ‖(WithLp.toLp 2 (Γ b lam₀ z').1 : EuclideanSpace ℂ Index)‖ < r :=
      ((qToLp2CLM.continuous.comp continuous_fst).norm.continuousAt.comp
        (f := fun z' : Fin 3 → ℂ => Γ b lam₀ z') hcΓ)
        (isOpen_Iio.mem_nhds (by show ‖qToLp2CLM (Γ b lam₀ z₀).1‖ < r; rw [hGH₀]; exact p₀.1.2))
    have hNearΓ_ang : ∀ᶠ z' in 𝓝 z₀, ‖(Γ b lam₀ z').2‖ < 4 / 3 :=
      (continuous_snd.norm.continuousAt.comp
        (f := fun z' : Fin 3 → ℂ => Γ b lam₀ z') hcΓ)
        (isOpen_Iio.mem_nhds (by show ‖(Γ b lam₀ z₀).2‖ < 4 / 3; rw [hGH₀]; linarith))
    have hNearΓ_U : ∀ᶠ z' in 𝓝 z₀, z' ∈ U b := (hAtlas.1 b).mem_nhds hIn₀.1
    have hNearΓ_W : ∀ᶠ z' in 𝓝 z₀,
        ∃ hnr : ‖(WithLp.toLp 2 (Γ b lam₀ z').1 : EuclideanSpace ℂ Index)‖ < r,
          (⟨(Γ b lam₀ z').1, hnr⟩, (b, (Γ b lam₀ z').2)) ∈ qP1 ⁻¹' W := by
      obtain ⟨V₁, V₂, hV₁, hV₂, hp₀V₁, hbηV₂, hVsub⟩ :=
        isOpen_prod_iff.mp hW_open p₀.1 (b, η) hp₀_pre
      obtain ⟨U₁, hU₁, hU₁eq⟩ := isOpen_induced_iff.mp hV₁
      obtain ⟨Vb, Vη, _, hVη, hbVb, hηVη, hV₂sub⟩ :=
        isOpen_prod_iff.mp hV₂ b η hbηV₂
      have hp₀U₁ : p₀.1.1 ∈ U₁ := by
        change p₀.1 ∈ Subtype.val ⁻¹' U₁
        rwa [hU₁eq]
      have hc1 : ContinuousAt (fun z' : Fin 3 → ℂ => (Γ b lam₀ z').1) z₀ :=
        continuous_fst.continuousAt.comp (f := fun z' : Fin 3 → ℂ => Γ b lam₀ z') hcΓ
      have hc2 : ContinuousAt (fun z' : Fin 3 → ℂ => (Γ b lam₀ z').2) z₀ :=
        continuous_snd.continuousAt.comp (f := fun z' : Fin 3 → ℂ => Γ b lam₀ z') hcΓ
      have hn1 : ∀ᶠ z' in 𝓝 z₀, (Γ b lam₀ z').1 ∈ U₁ :=
        hc1 (by show U₁ ∈ 𝓝 (Γ b lam₀ z₀).1; rw [hGH₀]; exact hU₁.mem_nhds hp₀U₁)
      have hn2 : ∀ᶠ z' in 𝓝 z₀, (Γ b lam₀ z').2 ∈ Vη :=
        hc2 (by show Vη ∈ 𝓝 (Γ b lam₀ z₀).2; rw [hGH₀]; exact hVη.mem_nhds hηVη)
      filter_upwards [hNearΓ_norm, hn1, hn2] with z' hnr h1 h2
      refine ⟨hnr, hVsub ⟨?_, hV₂sub ⟨hbVb, h2⟩⟩⟩
      rw [← hU₁eq]; exact h1
    obtain ⟨j, hjIn, hjDiff⟩ := hEll_hol a (x.1, ζ) ⟨x.2, trivial⟩
    have hch := atlasCoord_chart_change hAtlas hjIn.self_of_nhds hSameZ₀.1
    have hφ_eq : φ j b (atlasCoord φ (ℓ x.1 a ζ) j) = z₀ := hch.2.trans hSameZ₀.2
    have hCont_j : ContinuousAt (fun q : D => atlasCoord φ (ℓ q.1.1 a q.2.2) j) (x, (a, ζ)) := by
      have hc0 : ContinuousAt (fun q : D => (q.1.1, q.2.2)) (x, (a, ζ)) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
          (continuous_snd.comp continuous_snd).continuousAt
      exact hjDiff.continuousAt.comp (f := fun q : D => (q.1.1, q.2.2)) hc0
    have hCont_φ : ContinuousAt (φ j b) (atlasCoord φ (ℓ x.1 a ζ) j) :=
      ((hAtlas.2.2.2.1 j b).differentiableAt ((hAtlas.2.1 j b).1.mem_nhds hch.1)).continuousAt
    have hCont_b : ContinuousAt (fun q : D => φ j b (atlasCoord φ (ℓ q.1.1 a q.2.2) j)) (x, (a, ζ)) :=
      hCont_φ.comp (f := fun q : D => atlasCoord φ (ℓ q.1.1 a q.2.2) j) hCont_j
    have hn_a : ∀ᶠ q : D in 𝓝 (x, (a, ζ)), q.2.1 = a := by
      have hca : ContinuousAt (fun q : D => q.2.1) (x, (a, ζ)) :=
        (continuous_fst.comp continuous_snd).continuousAt
      exact hca ((isOpen_discrete ({a} : Set Bool)).mem_nhds (Set.mem_singleton a))
    have hn_jIn : ∀ᶠ q : D in 𝓝 (x, (a, ζ)), AtlasInChart O (ℓ q.1.1 a q.2.2) j := by
      have hc0 : ContinuousAt (fun q : D => (q.1.1, q.2.2)) (x, (a, ζ)) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
          (continuous_snd.comp continuous_snd).continuousAt
      exact hc0 hjIn
    have hn_inO : ∀ᶠ q : D in 𝓝 (x, (a, ζ)), atlasCoord φ (ℓ q.1.1 a q.2.2) j ∈ O j b :=
      hCont_j ((hAtlas.2.1 j b).1.mem_nhds hch.1)
    have hn_z : ∀ᶠ q : D in 𝓝 (x, (a, ζ)),
        let z' := φ j b (atlasCoord φ (ℓ q.1.1 a q.2.2) j)
        z' ∈ U b ∧ ‖(Γ b lam₀ z').2‖ < 4 / 3 ∧
        ∃ hnr : ‖(WithLp.toLp 2 (Γ b lam₀ z').1 : EuclideanSpace ℂ Index)‖ < r,
          (⟨(Γ b lam₀ z').1, hnr⟩, (b, (Γ b lam₀ z').2)) ∈ qP1 ⁻¹' W :=
      hCont_b (by
        show {z' | z' ∈ U b ∧ ‖(Γ b lam₀ z').2‖ < 4 / 3 ∧
          ∃ hnr : ‖(WithLp.toLp 2 (Γ b lam₀ z').1 : EuclideanSpace ℂ Index)‖ < r,
            (⟨(Γ b lam₀ z').1, hnr⟩, (b, (Γ b lam₀ z').2)) ∈ qP1 ⁻¹' W} ∈
          𝓝 (φ j b (atlasCoord φ (ℓ x.1 a ζ) j))
        rw [hφ_eq]
        exact hNearΓ_U.and (hNearΓ_ang.and hNearΓ_W))
    filter_upwards [hn_a, hn_jIn, hn_inO, hn_z] with q hqa hqj hqo ⟨hzU, hzAng, hnr, hWmem⟩
    let z' := φ j b (atlasCoord φ (ℓ q.1.1 a q.2.2) j)
    let p' : AlphaShortDomain r := qP1 (⟨(Γ b lam₀ z').1, hnr⟩, (b, (Γ b lam₀ z').2))
    refine ⟨p', hWmem, ?_⟩
    apply Eq.symm
    refine (hQuotIff (qP1 q) p' q.2.1 q.2.2 b (Γ b lam₀ z').2 rfl rfl).mpr ?_
    rw [hqa]
    have hSame1 : AtlasSame O φ (ℓ q.1.1 a q.2.2) (b, z') := by
      have hc := hAtlas.2.2.2.2.2.2.1 (ℓ q.1.1 a q.2.2).1 j b (ℓ q.1.1 a q.2.2).2 hqj hqo
      exact ⟨hc.1, hc.2.symm⟩
    have hIn' := hEll_in (Γ b lam₀ z').1 b (Γ b lam₀ z').2 hnr hzAng
    have hHz' : H b (Γ b lam₀ z') = z' := (hH_Gamma b z' hzU lam₀ hlam₀).2
    have hSame2 : AtlasSame O φ (b, z') (ℓ (Γ b lam₀ z').1 b (Γ b lam₀ z').2) :=
      atlasSame_symm hAtlas ⟨hIn'.2.1, hIn'.2.2.trans hHz'⟩
    exact atlasSame_trans hAtlas hSame1 hSame2
  refine ⟨hOpenQ, (t2Space_iff_of_isOpenQuotientMap hOpenQ).mpr ?_⟩
  let qProd : D × D → AlphaShortDomain r × AlphaShortDomain r := Prod.map qP1 qP1
  have hqProd_open : IsOpenQuotientMap qProd :=
    ⟨hqP1_open.surjective.prodMap hqP1_open.surjective,
      hqP1_open.continuous.prodMap hqP1_open.continuous,
      hqP1_open.isOpenMap.prodMap hqP1_open.isOpenMap⟩
  rw [← hqProd_open.isQuotientMap.isClosed_preimage]
  apply IsSeqClosed.isClosed
  intro u v huv hlim
  have hlim1 : Tendsto (fun n => (u n).1) atTop (𝓝 v.1) :=
    (continuous_fst.tendsto v).comp hlim
  have hlim2 : Tendsto (fun n => (u n).2) atTop (𝓝 v.2) :=
    (continuous_snd.tendsto v).comp hlim
  have ha1 : ∀ᶠ n in atTop, (u n).1.2.1 = v.1.2.1 :=
    ((continuous_fst.comp continuous_snd).tendsto v.1).comp hlim1
      ((isOpen_discrete ({v.1.2.1} : Set Bool)).mem_nhds (Set.mem_singleton _))
  have ha2 : ∀ᶠ n in atTop, (u n).2.2.1 = v.2.2.1 :=
    ((continuous_fst.comp continuous_snd).tendsto v.2).comp hlim2
      ((isOpen_discrete ({v.2.2.1} : Set Bool)).mem_nhds (Set.mem_singleton _))
  obtain ⟨j₁, hj₁In, hj₁Diff⟩ := hEll_hol v.1.2.1 (v.1.1.1, v.1.2.2) ⟨v.1.1.2, trivial⟩
  obtain ⟨j₂, hj₂In, hj₂Diff⟩ := hEll_hol v.2.2.1 (v.2.1.1, v.2.2.2) ⟨v.2.1.2, trivial⟩
  have hpair1 : Tendsto (fun n => ((u n).1.1.1, (u n).1.2.2)) atTop (𝓝 (v.1.1.1, v.1.2.2)) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto v.1 |>.comp hlim1).prodMk_nhds
      ((continuous_snd.comp continuous_snd).tendsto v.1 |>.comp hlim1)
  have hpair2 : Tendsto (fun n => ((u n).2.1.1, (u n).2.2.2)) atTop (𝓝 (v.2.1.1, v.2.2.2)) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto v.2 |>.comp hlim2).prodMk_nhds
      ((continuous_snd.comp continuous_snd).tendsto v.2 |>.comp hlim2)
  have hj₁Ev : ∀ᶠ n in atTop, AtlasInChart O (ℓ (u n).1.1.1 v.1.2.1 (u n).1.2.2) j₁ :=
    hpair1 hj₁In
  have hj₂Ev : ∀ᶠ n in atTop, AtlasInChart O (ℓ (u n).2.1.1 v.2.2.1 (u n).2.2.2) j₂ :=
    hpair2 hj₂In
  let s₁ : ℕ → Fin 3 → ℂ := fun n => atlasCoord φ (ℓ (u n).1.1.1 v.1.2.1 (u n).1.2.2) j₁
  let s₂ : ℕ → Fin 3 → ℂ := fun n => atlasCoord φ (ℓ (u n).2.1.1 v.2.2.1 (u n).2.2.2) j₂
  let y₁ : Fin 3 → ℂ := atlasCoord φ (ℓ v.1.1.1 v.1.2.1 v.1.2.2) j₁
  let y₂ : Fin 3 → ℂ := atlasCoord φ (ℓ v.2.1.1 v.2.2.1 v.2.2.2) j₂
  have hs₁_lim : Tendsto s₁ atTop (𝓝 y₁) := hj₁Diff.continuousAt.tendsto.comp hpair1
  have hs₂_lim : Tendsto s₂ atTop (𝓝 y₂) := hj₂Diff.continuousAt.tendsto.comp hpair2
  have hGoodEv : ∀ᶠ n in atTop, s₁ n ∈ O j₁ j₂ ∧ φ j₁ j₂ (s₁ n) = s₂ n := by
    filter_upwards [ha1, ha2, hj₁Ev, hj₂Ev] with n hna1 hna2 hnj1 hnj2
    have hSameN : AtlasSame O φ (ℓ (u n).1.1.1 v.1.2.1 (u n).1.2.2)
        (ℓ (u n).2.1.1 v.2.2.1 (u n).2.2.2) := by
      have h0 := (hQuotIff (qP1 (u n).1) (qP1 (u n).2)
        (u n).1.2.1 (u n).1.2.2 (u n).2.2.1 (u n).2.2.2 rfl rfl).mp (huv n)
      rwa [hna1, hna2] at h0
    have h1 : AtlasSame O φ (j₁, s₁ n) (ℓ (u n).1.1.1 v.1.2.1 (u n).1.2.2) :=
      atlasSame_symm hAtlas ⟨hnj1, rfl⟩
    have h2 : AtlasSame O φ (ℓ (u n).2.1.1 v.2.2.1 (u n).2.2.2) (j₂, s₂ n) := ⟨hnj2, rfl⟩
    exact atlasSame_trans hAtlas h1 (atlasSame_trans hAtlas hSameN h2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hGoodEv
  have hy₁U : y₁ ∈ U j₁ := (hAtlas.2.1 j₁ (ℓ v.1.1.1 v.1.2.1 v.1.2.2).1).2
    (hAtlas.2.2.2.2.1 (ℓ v.1.1.1 v.1.2.1 v.1.2.2).1 j₁ hj₁In.self_of_nhds)
  have hy₂U : y₂ ∈ U j₂ := (hAtlas.2.1 j₂ (ℓ v.2.1.1 v.2.2.1 v.2.2.2).1).2
    (hAtlas.2.2.2.2.1 (ℓ v.2.1.1 v.2.2.1 v.2.2.2).1 j₂ hj₂In.self_of_nhds)
  have hShift : Tendsto (fun m => m + N) atTop atTop :=
    Filter.tendsto_atTop.mpr (fun b =>
      Filter.eventually_atTop.mpr ⟨b, fun m hm => le_trans hm (Nat.le_add_right m N)⟩)
  have hClosed : AtlasSame O φ (j₁, y₁) (j₂, y₂) := hAtlas.2.2.2.2.2.2.2 j₁ j₂ y₁ hy₁U y₂ hy₂U
    ⟨fun m => s₁ (m + N),
      fun m => (hN (m + N) (Nat.le_add_left N m)).1,
      hs₁_lim.comp hShift,
      (hs₂_lim.comp hShift).congr (fun m => (hN (m + N) (Nat.le_add_left N m)).2.symm)⟩
  change Q (qP1 v.1) = Q (qP1 v.2)
  refine (hQuotIff (qP1 v.1) (qP1 v.2) v.1.2.1 v.1.2.2 v.2.2.1 v.2.2.2 rfl rfl).mpr ?_
  have h1 : AtlasSame O φ (ℓ v.1.1.1 v.1.2.1 v.1.2.2) (j₁, y₁) := ⟨hj₁In.self_of_nhds, rfl⟩
  have h2 : AtlasSame O φ (j₂, y₂) (ℓ v.2.1.1 v.2.2.1 v.2.2.2) :=
    atlasSame_symm hAtlas ⟨hj₂In.self_of_nhds, rfl⟩
  exact atlasSame_trans hAtlas h1 (atlasSame_trans hAtlas hClosed h2)

/-! ### Part 4: Main theorem (`S_e_2_short_leaf_quotient_core_v1`) -/

set_option maxHeartbeats 600000 in
/-- Core proof of Lemma E.2 from `T_e_2_short_leaf_atlas`. -/
theorem S_e_2_short_leaf_quotient_core_v1
    (hAtlasCard : T_e_2_short_leaf_atlas) :
    T_e_2_short_leaf_quotient_core := by
  intro Λ h ρ E hNorm hRad hWeyl
  obtain ⟨R₀, r, rH, U, O, φ, Ψ, H, Γ, hr_pos, h2r_rH, hrH_le_R₀, hR₀ρ,
    hFields, hAtlas, hMaps, hOverlap, hO_mem_crit, hCentral⟩ :=
    hAtlasCard Λ h ρ E hNorm hRad hWeyl
  have hR₀pos : 0 < R₀ := by linarith
  have h2r_R₀ : 2 * r < R₀ := by linarith
  let ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ) :=
    fun x a ζ => if ‖ζ‖ ≤ 1 then (a, H a (x, ζ)) else (!a, H (!a) (x, ζ⁻¹))
  -- Chart membership and exact coordinate formulas for ℓ
  have hEll_in (x : Point) (a : Bool) (ζ : ℂ)
      (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) (hζ : ‖ζ‖ < 4 / 3) :
      H a (x, ζ) ∈ U a ∧ AtlasInChart O (ℓ x a ζ) a ∧ atlasCoord φ (ℓ x a ζ) a = H a (x, ζ) := by
    have hHU : H a (x, ζ) ∈ U a := (hMaps a).2.2.2.2.2.2.2.1 (x, ζ) hx hζ
    refine ⟨hHU, ?_⟩
    dsimp only [ℓ]; split_ifs with hle
    · exact ⟨by change H a (x, ζ) ∈ O a a; rw [(hAtlas.2.2.1 a).1]; exact hHU,
        (hAtlas.2.2.1 a).2 _ hHU⟩
    · have hgt : 1 < ‖ζ‖ := lt_of_not_ge hle
      have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv_lt : ‖ζ⁻¹‖ < 1 := by
        rw [norm_inv]; exact inv_lt_one_iff₀.mpr (Or.inr hgt)
      have hHU' : H (!a) (x, ζ⁻¹) ∈ U (!a) := (hMaps (!a)).2.2.2.2.2.2.2.1 (x, ζ⁻¹) hx (by linarith)
      have hsw : alphaChartSwap (x, ζ⁻¹) = (x, ζ) := by
        apply Prod.ext; · rfl
        · exact inv_inv ζ
      have hcrit := hO_mem_crit (!a) (x, ζ⁻¹) hx
        (mem_ball_zero_iff.mpr (by linarith)) (inv_ne_zero hne)
        (by rw [inv_inv]; exact mem_ball_zero_iff.mpr (by linarith)) hHU'
        (by rw [Bool.not_not, hsw]; exact hHU)
      change H (!a) (x, ζ⁻¹) ∈ O (!a) a ∧ φ (!a) a (H (!a) (x, ζ⁻¹)) = H a (x, ζ)
      simpa only [Bool.not_not, hsw] using hcrit
  have hEll_out (x : Point) (a : Bool) (ζ : ℂ)
      (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) (hζ : 3 / 4 < ‖ζ‖) :
      H (!a) (x, ζ⁻¹) ∈ U (!a) ∧ AtlasInChart O (ℓ x a ζ) (!a) ∧
        atlasCoord φ (ℓ x a ζ) (!a) = H (!a) (x, ζ⁻¹) := by
    have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]
      linarith
    have hHU' : H (!a) (x, ζ⁻¹) ∈ U (!a) := (hMaps (!a)).2.2.2.2.2.2.2.1 (x, ζ⁻¹) hx hinv_lt
    refine ⟨hHU', ?_⟩
    dsimp only [ℓ]; split_ifs with hle
    · have hHU : H a (x, ζ) ∈ U a := (hMaps a).2.2.2.2.2.2.2.1 (x, ζ) hx (by linarith)
      exact hO_mem_crit a (x, ζ) hx (mem_ball_zero_iff.mpr (by linarith)) hne
        (mem_ball_zero_iff.mpr (by linarith)) hHU hHU'
    · exact ⟨by change H (!a) (x, ζ⁻¹) ∈ O (!a) (!a); rw [(hAtlas.2.2.1 (!a)).1]; exact hHU',
        (hAtlas.2.2.1 (!a)).2 _ hHU'⟩
  -- Holomorphy of ℓ
  have hEll_hol (a : Bool) :
      IsAtlasHolOn O φ
        ({x : Point | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} ×ˢ Set.univ)
        (fun y : Point × ℂ => ℓ y.1 a y.2) := by
    rintro ⟨x, ζ⟩ ⟨hx, _⟩
    by_cases hlt : ‖ζ‖ < 4 / 3
    · refine ⟨a, ?_, ?_⟩
      · have hOpen : IsOpen {y : Point × ℂ |
            ‖(WithLp.toLp 2 y.1 : EuclideanSpace ℂ Index)‖ < r ∧ ‖y.2‖ < 4 / 3} :=
          (isOpen_lt (qToLp2CLM.continuous.comp continuous_fst).norm continuous_const).inter
            (isOpen_lt continuous_snd.norm continuous_const)
        filter_upwards [hOpen.mem_nhds ⟨hx, hlt⟩] with y hy
        exact (hEll_in y.1 a y.2 hy.1 hy.2).2.1
      · have hOpen : IsOpen {y : Point × ℂ |
            ‖(WithLp.toLp 2 y.1 : EuclideanSpace ℂ Index)‖ < r ∧ ‖y.2‖ < 4 / 3} :=
          (isOpen_lt (qToLp2CLM.continuous.comp continuous_fst).norm continuous_const).inter
            (isOpen_lt continuous_snd.norm continuous_const)
        have hEq : (fun y : Point × ℂ => atlasCoord φ (ℓ y.1 a y.2) a) =ᶠ[𝓝 (x, ζ)] H a := by
          filter_upwards [hOpen.mem_nhds ⟨hx, hlt⟩] with y hy
          exact (hEll_in y.1 a y.2 hy.1 hy.2).2.2
        have hpH : (x, ζ) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
          ⟨mem_ball_zero_iff.mpr (by linarith [(q_norm_le_norm_toLp2 x).trans_lt hx]),
            mem_ball_zero_iff.mpr (by linarith)⟩
        exact ((hMaps a).2.2.1 (x, ζ) hpH).differentiableAt.congr_of_eventuallyEq hEq
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]
        linarith
      refine ⟨!a, ?_, ?_⟩
      · have hOpen : IsOpen {y : Point × ℂ |
            ‖(WithLp.toLp 2 y.1 : EuclideanSpace ℂ Index)‖ < r ∧ 3 / 4 < ‖y.2‖} :=
          (isOpen_lt (qToLp2CLM.continuous.comp continuous_fst).norm continuous_const).inter
            (isOpen_lt continuous_const continuous_snd.norm)
        filter_upwards [hOpen.mem_nhds ⟨hx, hgt⟩] with y hy
        exact (hEll_out y.1 a y.2 hy.1 hy.2).2.1
      · have hOpen : IsOpen {y : Point × ℂ |
            ‖(WithLp.toLp 2 y.1 : EuclideanSpace ℂ Index)‖ < r ∧ 3 / 4 < ‖y.2‖} :=
          (isOpen_lt (qToLp2CLM.continuous.comp continuous_fst).norm continuous_const).inter
            (isOpen_lt continuous_const continuous_snd.norm)
        have hEq : (fun y : Point × ℂ => atlasCoord φ (ℓ y.1 a y.2) (!a)) =ᶠ[𝓝 (x, ζ)]
            (fun y => H (!a) (alphaChartSwap y)) := by
          filter_upwards [hOpen.mem_nhds ⟨hx, hgt⟩] with y hy
          exact (hEll_out y.1 a y.2 hy.1 hy.2).2.2
        have hswH : alphaChartSwap (x, ζ) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
          ⟨mem_ball_zero_iff.mpr (by show ‖x‖ < rH; linarith [(q_norm_le_norm_toLp2 x).trans_lt hx]),
            mem_ball_zero_iff.mpr (by show ‖ζ⁻¹‖ < 2; linarith)⟩
        have hdH := ((hMaps (!a)).2.2.1 (alphaChartSwap (x, ζ)) hswH).differentiableAt.hasFDerivAt
        have hdComp := (hdH.comp (x, ζ) (q_hasFDerivAt_alphaChartSwap (x, ζ) hne)).differentiableAt
        exact hdComp.congr_of_eventuallyEq hEq
  -- Compatibility and injectivity: P1Same ↔ AtlasSame on each line ℓ x
  have hEll_compat (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
      (a : Bool) (ζ : ℂ) (a' : Bool) (ζ' : ℂ) (hp : P1Same a ζ a' ζ') :
      AtlasSame O φ (ℓ x a ζ) (ℓ x a' ζ') := by
    have hself (b : Bool) (η : ℂ) : (ℓ x b η).2 ∈ U (ℓ x b η).1 := by
      dsimp only [ℓ]; split_ifs with hle
      · exact (hMaps b).2.2.2.2.2.2.2.1 (x, η) hx (by linarith)
      · have hgt : 1 < ‖η‖ := lt_of_not_ge hle
        have hinv : ‖η⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_iff₀.mpr (Or.inr hgt)
        exact (hMaps (!b)).2.2.2.2.2.2.2.1 (x, η⁻¹) hx (by linarith)
    rcases hp with ⟨rfl, rfl⟩ | ⟨hne, hζ0, rfl⟩
    · exact atlasSame_refl hAtlas _ (hself a ζ)
    · have ha' : a' = !a := q_bool_eq_not_of_ne hne
      subst ha'
      rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
      · have hinv : ¬ ‖ζ⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          intro hle
          have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
          have hmul := mul_le_mul_of_nonneg_right hle hpos.le
          rw [inv_mul_cancel₀ hpos.ne', one_mul] at hmul
          linarith
        have hEqEll : ℓ x a ζ = ℓ x (!a) ζ⁻¹ := by
          dsimp only [ℓ]
          simp only [hlt.le, hinv, ↓reduceIte, Bool.not_not, inv_inv]
        rw [hEqEll]; exact atlasSame_refl hAtlas _ (hself (!a) ζ⁻¹)
      · have hinv : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv, heq, inv_one]
        have h1 : ℓ x a ζ = (a, H a (x, ζ)) := by dsimp only [ℓ]; simp only [heq.le, ↓reduceIte]
        have h2 : ℓ x (!a) ζ⁻¹ = (!a, H (!a) (x, ζ⁻¹)) := by
          dsimp only [ℓ]; simp only [hinv, ↓reduceIte]
        rw [h1, h2]
        exact hO_mem_crit a (x, ζ) hx (mem_ball_zero_iff.mpr (by linarith)) hζ0
          (mem_ball_zero_iff.mpr (by linarith))
          ((hMaps a).2.2.2.2.2.2.2.1 (x, ζ) hx (by linarith))
          ((hMaps (!a)).2.2.2.2.2.2.2.1 (x, ζ⁻¹) hx (by linarith))
      · have hinv : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_iff₀.mpr (Or.inr hgt.le)
        have hnotle : ¬ ‖ζ‖ ≤ 1 := not_le.mpr hgt
        have hEqEll : ℓ x a ζ = ℓ x (!a) ζ⁻¹ := by
          dsimp only [ℓ]
          simp only [hnotle, hinv, ↓reduceIte]
        rw [hEqEll]; exact atlasSame_refl hAtlas _ (hself (!a) ζ⁻¹)
  have hEll_inj (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
      (a : Bool) (ζ : ℂ) (a' : Bool) (ζ' : ℂ) (hs : AtlasSame O φ (ℓ x a ζ) (ℓ x a' ζ')) :
      P1Same a ζ a' ζ' := by
    let b := if ‖ζ‖ ≤ 1 then a else !a
    let η := if ‖ζ‖ ≤ 1 then ζ else ζ⁻¹
    let b' := if ‖ζ'‖ ≤ 1 then a' else !a'
    let η' := if ‖ζ'‖ ≤ 1 then ζ' else ζ'⁻¹
    have hP1 : P1Same a ζ b η := by
      dsimp only [b, η]; split_ifs with hle
      · exact Or.inl ⟨rfl, rfl⟩
      · have hgt : 1 < ‖ζ‖ := lt_of_not_ge hle
        exact Or.inr ⟨by cases a <;> decide, norm_pos_iff.mp (by linarith), rfl⟩
    have hP2 : P1Same a' ζ' b' η' := by
      dsimp only [b', η']; split_ifs with hle
      · exact Or.inl ⟨rfl, rfl⟩
      · have hgt : 1 < ‖ζ'‖ := lt_of_not_ge hle
        exact Or.inr ⟨by cases a' <;> decide, norm_pos_iff.mp (by linarith), rfl⟩
    have hη_le : ‖η‖ ≤ 1 := by
      dsimp only [η]; split_ifs with hle
      · exact hle
      · rw [norm_inv]; exact inv_le_one_iff₀.mpr (Or.inr (lt_of_not_ge hle).le)
    have hη'_le : ‖η'‖ ≤ 1 := by
      dsimp only [η']; split_ifs with hle
      · exact hle
      · rw [norm_inv]; exact inv_le_one_iff₀.mpr (Or.inr (lt_of_not_ge hle).le)
    have hEq1 : ℓ x a ζ = (b, H b (x, η)) := by dsimp only [ℓ, b, η]; split_ifs <;> rfl
    have hEq2 : ℓ x a' ζ' = (b', H b' (x, η')) := by dsimp only [ℓ, b', η']; split_ifs <;> rfl
    rw [hEq1, hEq2] at hs
    have hMid : P1Same b η b' η' := by
      by_cases hbb : b = b'
      · rw [← hbb] at hs ⊢
        have hHU : H b (x, η) ∈ U b := (hMaps b).2.2.2.2.2.2.2.1 (x, η) hx (by linarith)
        have hHeq : H b (x, η) = H b (x, η') := ((hAtlas.2.2.1 b).2 _ hHU).symm.trans hs.2
        have h1 := ((hMaps b).2.2.2.2.2.2.1 (x, η) hx (mem_ball_zero_iff.mpr (by linarith))).1
        have h2 := ((hMaps b).2.2.2.2.2.2.1 (x, η') hx (mem_ball_zero_iff.mpr (by linarith))).1
        have hp : (x, η) = (x, η') := by rw [← h1, ← h2, hHeq]
        exact Or.inl ⟨rfl, congrArg Prod.snd hp⟩
      · have hb' : b' = !b := q_bool_eq_not_of_ne hbb
        rw [hb'] at hs ⊢
        have hflam : alphaFree b x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff]
          have h1 := (q_norm_alphaFree_le b x).trans (q_norm_le_norm_toLp2 x)
          linarith [norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ Index)]
        have hGH : Γ b (alphaFree b x) (H b (x, η)) = (x, η) :=
          ((hMaps b).2.2.2.2.2.2.1 (x, η) hx (mem_ball_zero_iff.mpr (by linarith))).1
        have hov := (hOverlap b (H b (x, η)) hs.1).1 (alphaFree b x) hflam (by rw [hGH]; exact hx)
        rw [hGH] at hov
        have hHeq : H (!b) (x, η⁻¹) = H (!b) (x, η') := hov.2.2.trans hs.2
        have h1 := ((hMaps (!b)).2.2.2.2.2.2.1 (x, η⁻¹) hx hov.2.1).1
        have h2 := ((hMaps (!b)).2.2.2.2.2.2.1 (x, η') hx (mem_ball_zero_iff.mpr (by linarith))).1
        have hp : (x, η⁻¹) = (x, η') := by rw [← h1, ← h2, hHeq]
        exact Or.inr ⟨by cases b <;> exact Bool.noConfusion, hov.1, (congrArg Prod.snd hp).symm⟩
    exact alphaP1Setoid.iseqv.trans (x := (a, ζ)) (y := (b, η)) (z := (a', ζ')) hP1
      (alphaP1Setoid.iseqv.trans (x := (b, η)) (y := (b', η')) (z := (a', ζ')) hMid
        (alphaP1Setoid.iseqv.symm (x := (a', ζ')) (y := (b', η')) hP2))
  -- Quotient equivalence identification
  have hQuotIff (p₁ p₂ : AlphaShortDomain r) (a₁ : Bool) (ζ₁ : ℂ) (a₂ : Bool) (ζ₂ : ℂ)
      (hp₁ : p₁.2 = Quotient.mk alphaP1Setoid (a₁, ζ₁))
      (hp₂ : p₂.2 = Quotient.mk alphaP1Setoid (a₂, ζ₂)) :
      Quotient.mk (shortAlphaSetoid Ψ r) p₁ = Quotient.mk (shortAlphaSetoid Ψ r) p₂ ↔
        AtlasSame O φ (ℓ p₁.1.1 a₁ ζ₁) (ℓ p₂.1.1 a₂ ζ₂) := by
    constructor
    · intro hq
      have hrel : Relation.EqvGen (shortAlphaStep Ψ r) p₁ p₂ := Quotient.exact hq
      have hGen : ∀ (q₁ q₂ : AlphaShortDomain r), Relation.EqvGen (shortAlphaStep Ψ r) q₁ q₂ →
          ∀ b₁ η₁ b₂ η₂, q₁.2 = Quotient.mk alphaP1Setoid (b₁, η₁) →
            q₂.2 = Quotient.mk alphaP1Setoid (b₂, η₂) →
            AtlasSame O φ (ℓ q₁.1.1 b₁ η₁) (ℓ q₂.1.1 b₂ η₂) := by
        intro q₁ q₂ hR
        induction hR with
        | rel x y hxy =>
          intro b₁ η₁ b₂ η₂ hx hy
          exact shortAlphaStep_implies_atlasSame h E R₀ r rH hrH_le_R₀ h2r_rH U O φ Ψ H ℓ hAtlas
            (fun a p hp1 hp2 => (hFields a p hp1 hp2).1)
            (fun a => (hMaps a).1) (fun a => (hMaps a).2.1) (fun a => (hMaps a).2.2.1)
            (fun a => (hMaps a).2.2.2.2.2.1) (fun a => (hMaps a).2.2.2.2.2.2.2.2.1)
            hEll_in hEll_out hEll_compat hxy b₁ η₁ b₂ η₂ hx hy
        | refl x =>
          intro b₁ η₁ b₂ η₂ hx1 hx2
          exact hEll_compat x.1.1 x.1.2 b₁ η₁ b₂ η₂ (Quotient.exact (hx1.symm.trans hx2))
        | symm x y _ ih =>
          intro b₁ η₁ b₂ η₂ hy hx
          exact atlasSame_symm hAtlas (ih b₂ η₂ b₁ η₁ hx hy)
        | trans x y z _ _ ih1 ih2 =>
          intro b₁ η₁ b₃ η₃ hx hz
          obtain ⟨⟨b₂, η₂⟩, hy⟩ := Quotient.exists_rep y.2
          exact atlasSame_trans hAtlas (ih1 b₁ η₁ b₂ η₂ hx hy.symm) (ih2 b₂ η₂ b₃ η₃ hy.symm hz)
      exact hGen p₁ p₂ hrel a₁ ζ₁ a₂ ζ₂ hp₁ hp₂
    · intro hSame
      let b₁ := if ‖ζ₁‖ ≤ 1 then a₁ else !a₁
      let η₁ := if ‖ζ₁‖ ≤ 1 then ζ₁ else ζ₁⁻¹
      let b₂ := if ‖ζ₂‖ ≤ 1 then a₂ else !a₂
      let η₂ := if ‖ζ₂‖ ≤ 1 then ζ₂ else ζ₂⁻¹
      have hP1 : P1Same a₁ ζ₁ b₁ η₁ := by
        dsimp only [b₁, η₁]; split_ifs with hle
        · exact Or.inl ⟨rfl, rfl⟩
        · have hgt : 1 < ‖ζ₁‖ := lt_of_not_ge hle
          exact Or.inr ⟨by cases a₁ <;> decide, norm_pos_iff.mp (by linarith), rfl⟩
      have hP2 : P1Same a₂ ζ₂ b₂ η₂ := by
        dsimp only [b₂, η₂]; split_ifs with hle
        · exact Or.inl ⟨rfl, rfl⟩
        · have hgt : 1 < ‖ζ₂‖ := lt_of_not_ge hle
          exact Or.inr ⟨by cases a₂ <;> decide, norm_pos_iff.mp (by linarith), rfl⟩
      have hη₁_le : ‖η₁‖ ≤ 1 := by
        dsimp only [η₁]; split_ifs with hle
        · exact hle
        · rw [norm_inv]; exact inv_le_one_iff₀.mpr (Or.inr (lt_of_not_ge hle).le)
      have hη₂_le : ‖η₂‖ ≤ 1 := by
        dsimp only [η₂]; split_ifs with hle
        · exact hle
        · rw [norm_inv]; exact inv_le_one_iff₀.mpr (Or.inr (lt_of_not_ge hle).le)
      have hq₁ : p₁.2 = Quotient.mk alphaP1Setoid (b₁, η₁) := hp₁.trans (Quotient.sound hP1)
      have hq₂ : p₂.2 = Quotient.mk alphaP1Setoid (b₂, η₂) := hp₂.trans (Quotient.sound hP2)
      have hSame' : AtlasSame O φ (b₁, H b₁ (p₁.1.1, η₁)) (b₂, H b₂ (p₂.1.1, η₂)) := by
        have h1 : ℓ p₁.1.1 a₁ ζ₁ = (b₁, H b₁ (p₁.1.1, η₁)) := by dsimp only [ℓ, b₁, η₁]; split_ifs <;> rfl
        have h2 : ℓ p₂.1.1 a₂ ζ₂ = (b₂, H b₂ (p₂.1.1, η₂)) := by dsimp only [ℓ, b₂, η₂]; split_ifs <;> rfl
        rwa [h1, h2] at hSame
      have hSameChartStep (c : Bool) (ω₁ ω₂ : ℂ)
          (hc₁ : p₁.2 = Quotient.mk alphaP1Setoid (c, ω₁))
          (hc₂ : p₂.2 = Quotient.mk alphaP1Setoid (c, ω₂))
          (hω₁ : ω₁ ∈ ball (0 : ℂ) 2) (hω₂ : ω₂ ∈ ball (0 : ℂ) 2)
          (hzU : H c (p₂.1.1, ω₂) ∈ U c)
          (hHeq : H c (p₁.1.1, ω₁) = H c (p₂.1.1, ω₂)) :
          shortAlphaStep Ψ r p₁ p₂ := by
        let z := H c (p₂.1.1, ω₂)
        let lam₁ := alphaFree c p₁.1.1
        let lam₂ := alphaFree c p₂.1.1
        have hlam₁_lt : ‖lam₁‖ < r :=
          (q_norm_alphaFree_le c p₁.1.1).trans_lt ((q_norm_le_norm_toLp2 p₁.1.1).trans_lt p₁.1.2)
        have hlam₂_lt : ‖lam₂‖ < r :=
          (q_norm_alphaFree_le c p₂.1.1).trans_lt ((q_norm_le_norm_toLp2 p₂.1.1).trans_lt p₂.1.2)
        have hlam₁B : lam₁ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := mem_ball_zero_iff.mpr (by linarith)
        have hlam₂B : lam₂ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := mem_ball_zero_iff.mpr (by linarith)
        have hdiffB : lam₂ - lam₁ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff]; exact (norm_sub_le lam₂ lam₁).trans_lt (by linarith)
        have hΓ1 : Γ c lam₁ z = (p₁.1.1, ω₁) := by
          dsimp only [z, lam₁]; rw [← hHeq]; exact ((hMaps c).2.2.2.2.2.2.1 (p₁.1.1, ω₁) p₁.1.2 hω₁).1
        have hΓ2 : Γ c lam₂ z = (p₂.1.1, ω₂) :=
          ((hMaps c).2.2.2.2.2.2.1 (p₂.1.1, ω₂) p₂.1.2 hω₂).1
        have hConvS := ((hMaps c).2.2.2.2.2.2.2.2.2.2.2 z hzU).1
        have hSeg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            lam₁ + (t : ℂ) • (lam₂ - lam₁) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
            ‖(WithLp.toLp 2 (Γ c (lam₁ + (t : ℂ) • (lam₂ - lam₁)) z).1 : EuclideanSpace ℂ Index)‖ < r := by
          have heq : lam₁ + (t : ℂ) • (lam₂ - lam₁) = (1 - t) • lam₁ + t • lam₂ := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
            push_cast; ring
          rw [heq]
          exact hConvS ⟨hlam₁B, by rw [hΓ1]; exact p₁.1.2⟩ ⟨hlam₂B, by rw [hΓ2]; exact p₂.1.2⟩
            (sub_nonneg.mpr ht.2) ht.1 (by ring)
        have hStepEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            Ψ c ((t : ℂ) • (lam₂ - lam₁)) (p₁.1.1, ω₁) = Γ c (lam₁ + (t : ℂ) • (lam₂ - lam₁)) z := by
          have htB : (t : ℂ) • (lam₂ - lam₁) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
            rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            have hd := mem_ball_zero_iff.mp hdiffB
            nlinarith [ht.2, norm_nonneg (lam₂ - lam₁)]
          rw [← hΓ1]
          exact (hMaps c).2.2.2.2.2.2.2.2.2.2.1 z hzU lam₁ ((t : ℂ) • (lam₂ - lam₁))
            hlam₁B htB (hSeg t ht).1 (by rw [hΓ1]; exact p₁.1.2)
        refine ⟨c, ω₁, ω₂, lam₂ - lam₁, hc₁, hc₂, hω₁, hω₂, hdiffB, ?_, ?_⟩
        · have h1 := hStepEq 1 ⟨zero_le_one, le_rfl⟩
          rw [Complex.ofReal_one, one_smul, add_sub_cancel, hΓ2] at h1
          exact h1
        · intro t ht
          rw [hStepEq t ht]
          exact ⟨(hSeg t ht).2, ((hMaps c).2.2.2.2.2.2.2.2.2.1 z hzU _ (hSeg t ht).1).2.1⟩
      apply Quotient.sound
      apply Relation.EqvGen.rel
      by_cases hbb : b₁ = b₂
      · rw [← hbb] at hSame' hq₂
        have hzU : H b₁ (p₁.1.1, η₁) ∈ U b₁ := (hMaps b₁).2.2.2.2.2.2.2.1 (p₁.1.1, η₁) p₁.1.2 (by linarith)
        have hzU2 : H b₁ (p₂.1.1, η₂) ∈ U b₁ := (hMaps b₁).2.2.2.2.2.2.2.1 (p₂.1.1, η₂) p₂.1.2 (by linarith)
        have hHeq : H b₁ (p₁.1.1, η₁) = H b₁ (p₂.1.1, η₂) :=
          ((hAtlas.2.2.1 b₁).2 _ hzU).symm.trans hSame'.2
        exact hSameChartStep b₁ η₁ η₂ hq₁ hq₂ (mem_ball_zero_iff.mpr (by linarith))
          (mem_ball_zero_iff.mpr (by linarith)) hzU2 hHeq
      · have hb₂ : b₂ = !b₁ := q_bool_eq_not_of_ne hbb
        rw [hb₂] at hSame' hq₂
        have hflam₁ : alphaFree b₁ p₁.1.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff]
          have h1 := (q_norm_alphaFree_le b₁ p₁.1.1).trans (q_norm_le_norm_toLp2 p₁.1.1)
          linarith [p₁.1.2, norm_nonneg (WithLp.toLp 2 p₁.1.1 : EuclideanSpace ℂ Index)]
        have hGH₁ : Γ b₁ (alphaFree b₁ p₁.1.1) (H b₁ (p₁.1.1, η₁)) = (p₁.1.1, η₁) :=
          ((hMaps b₁).2.2.2.2.2.2.1 (p₁.1.1, η₁) p₁.1.2 (mem_ball_zero_iff.mpr (by linarith))).1
        have hov := (hOverlap b₁ (H b₁ (p₁.1.1, η₁)) hSame'.1).1 (alphaFree b₁ p₁.1.1) hflam₁
          (by rw [hGH₁]; exact p₁.1.2)
        rw [hGH₁] at hov
        have hq₁' : p₁.2 = Quotient.mk alphaP1Setoid (!b₁, η₁⁻¹) :=
          hq₁.trans (Quotient.sound (Or.inr ⟨by cases b₁ <;> exact Bool.noConfusion, hov.1, rfl⟩))
        have hzU2 : H (!b₁) (p₂.1.1, η₂) ∈ U (!b₁) :=
          (hMaps (!b₁)).2.2.2.2.2.2.2.1 (p₂.1.1, η₂) p₂.1.2 (by linarith)
        exact hSameChartStep (!b₁) η₁⁻¹ η₂ hq₁' hq₂ hov.2.1
          (mem_ball_zero_iff.mpr (by linarith)) hzU2 (hov.2.2.trans hSame'.2)
  -- Open quotient map and T2Space
  obtain ⟨hOpenQ, hT2Q⟩ := short_alpha_open_and_t2 r U O φ Ψ H Γ ℓ hAtlas
    (fun a => (hMaps a).2.2.2.1) (fun a p hp1 hp2 => ((hMaps a).2.2.2.2.2.2.1 p hp1 hp2).1)
    (fun a z hz lam hlam => ⟨((hMaps a).2.2.2.2.2.2.2.2.2.1 z hz lam hlam).2.1,
      ((hMaps a).2.2.2.2.2.2.2.2.2.1 z hz lam hlam).2.2.2.1⟩)
    hEll_hol hEll_in hQuotIff
  -- Curve velocity nonvanishing, totally null alpha planes, and exact central alpha plane
  have hVel_ne (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
      (a : Bool) (ζ : ℂ) (j : Bool) (hj : AtlasInChart O (ℓ x a ζ) j) :
      alphaCurveVel φ (ℓ x) a ζ j ≠ 0 := by
    by_cases hlt : ‖ζ‖ < 4 / 3
    · have hHol_a : IsAtlasHolAt O φ (ℓ x a) ζ a := by
        refine ⟨?_, ?_⟩
        · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with ζ' hζ'
          exact (hEll_in x a ζ' hx hζ').2.1
        · have hEq : (fun ζ' : ℂ => atlasCoord φ (ℓ x a ζ') a) =ᶠ[𝓝 ζ]
              (fun ζ' : ℂ => H a (x, ζ')) := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with ζ' hζ'
            exact (hEll_in x a ζ' hx hζ').2.2
          have hpH : (x, ζ) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
            ⟨mem_ball_zero_iff.mpr (by linarith [(q_norm_le_norm_toLp2 x).trans_lt hx]),
              mem_ball_zero_iff.mpr (by linarith)⟩
          have hd := ((hMaps a).2.2.1 (x, ζ) hpH).differentiableAt.hasFDerivAt.comp_hasDerivAt ζ
            (q_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_id ζ))
          exact hd.differentiableAt.congr_of_eventuallyEq hEq
      have hVel_a : alphaCurveVel φ (ℓ x) a ζ a = fderiv ℂ (H a) (x, ζ) (0, 1) := by
        have hEq : (fun ζ' : ℂ => atlasCoord φ (ℓ x a ζ') a) =ᶠ[𝓝 ζ]
            (fun ζ' : ℂ => H a (x, ζ')) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with ζ' hζ'
          exact (hEll_in x a ζ' hx hζ').2.2
        have hpH : (x, ζ) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
          ⟨mem_ball_zero_iff.mpr (by linarith [(q_norm_le_norm_toLp2 x).trans_lt hx]),
            mem_ball_zero_iff.mpr (by linarith)⟩
        have hd := ((hMaps a).2.2.1 (x, ζ) hpH).differentiableAt.hasFDerivAt.comp_hasDerivAt ζ
          (q_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_id ζ))
        exact hEq.deriv_eq.trans hd.deriv
      have hch := atlasCoord_chart_change hAtlas hHol_a.1.self_of_nhds hj
      have hVel_j : alphaCurveVel φ (ℓ x) a ζ j =
          fderiv ℂ (φ a j) (atlasCoord φ (ℓ x a ζ) a) (alphaCurveVel φ (ℓ x) a ζ a) :=
        deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ a j hHol_a hj
      have hne_a : alphaCurveVel φ (ℓ x) a ζ a ≠ 0 := by
        rw [hVel_a]
        intro hz
        exact ((hMaps a).2.2.2.2.2.2.1 (x, ζ) hx (mem_ball_zero_iff.mpr (by linarith))).2
          (congrFun hz 2)
      intro hz
      have h0 : fderiv ℂ (φ a j) (atlasCoord φ (ℓ x a ζ) a) (alphaCurveVel φ (ℓ x) a ζ a) =
          fderiv ℂ (φ a j) (atlasCoord φ (ℓ x a ζ) a) 0 := by
        rw [← hVel_j, hz, map_zero]
      exact hne_a (fderiv_phi_inj hAtlas a j _ hch.1 h0)
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]
        linarith
      have hswH : (x, ζ⁻¹) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨mem_ball_zero_iff.mpr (by linarith [(q_norm_le_norm_toLp2 x).trans_lt hx]),
          mem_ball_zero_iff.mpr (by linarith)⟩
      have hdSw : HasDerivAt (fun ζ' : ℂ => H (!a) (x, ζ'⁻¹))
          (fderiv ℂ (H (!a)) (x, ζ⁻¹) ((0 : Point), -((ζ ^ 2)⁻¹))) ζ :=
        ((hMaps (!a)).2.2.1 (x, ζ⁻¹) hswH).differentiableAt.hasFDerivAt.comp_hasDerivAt ζ
          (q_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_inv hne))
      have hEq : (fun ζ' : ℂ => atlasCoord φ (ℓ x a ζ') (!a)) =ᶠ[𝓝 ζ]
          (fun ζ' : ℂ => H (!a) (x, ζ'⁻¹)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with ζ' hζ'
        exact (hEll_out x a ζ' hx hζ').2.2
      have hHol_b : IsAtlasHolAt O φ (ℓ x a) ζ (!a) :=
        ⟨by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with ζ' hζ'
          exact (hEll_out x a ζ' hx hζ').2.1,
        hdSw.differentiableAt.congr_of_eventuallyEq hEq⟩
      have hVel_b : alphaCurveVel φ (ℓ x) a ζ (!a) =
          (-((ζ ^ 2)⁻¹)) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, 1) := by
        have h1 : alphaCurveVel φ (ℓ x) a ζ (!a) =
            fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, -((ζ ^ 2)⁻¹)) :=
          hEq.deriv_eq.trans hdSw.deriv
        rw [h1]
        have hsm : ((0 : Point), -((ζ ^ 2)⁻¹)) = (-((ζ ^ 2)⁻¹)) • ((0 : Point), (1 : ℂ)) := by
          apply Prod.ext <;> simp
        rw [hsm, map_smul]
      have hne_b : alphaCurveVel φ (ℓ x) a ζ (!a) ≠ 0 := by
        rw [hVel_b]
        intro hz
        have hsc : (-((ζ ^ 2)⁻¹)) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hne))
        have h2 := congrFun hz 2
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
        exact ((hMaps (!a)).2.2.2.2.2.2.1 (x, ζ⁻¹) hx (mem_ball_zero_iff.mpr (by linarith))).2
          ((mul_eq_zero.mp h2).resolve_left hsc)
      have hch := atlasCoord_chart_change hAtlas hHol_b.1.self_of_nhds hj
      have hVel_j : alphaCurveVel φ (ℓ x) a ζ j =
          fderiv ℂ (φ (!a) j) (atlasCoord φ (ℓ x a ζ) (!a)) (alphaCurveVel φ (ℓ x) a ζ (!a)) :=
        deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ (!a) j hHol_b hj
      intro hz
      have h0 : fderiv ℂ (φ (!a) j) (atlasCoord φ (ℓ x a ζ) (!a)) (alphaCurveVel φ (ℓ x) a ζ (!a)) =
          fderiv ℂ (φ (!a) j) (atlasCoord φ (ℓ x a ζ) (!a)) 0 := by
        rw [← hVel_j, hz, map_zero]
      exact hne_b (fderiv_phi_inj hAtlas (!a) j _ hch.1 h0)
  -- Kernel characterization of `∃ t, ∂_v ℓ = t • ℓ̇` in a chart containing ℓ x a ζ
  have hAlphaPlane (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
      (a : Bool) (ζ : ℂ) (j : Bool) (hj : AtlasInChart O (ℓ x a ζ) j) (v : Point) :
      (∃ t : ℂ, deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) j) 0 =
        t • alphaCurveVel φ (ℓ x) a ζ j) ↔
      let b := if ‖ζ‖ < 4 / 3 then a else !a
      let η := if ‖ζ‖ < 4 / 3 then ζ else ζ⁻¹
      ∃ t : ℂ, fderiv ℂ (H b) (x, η) (v, 0) = t • fderiv ℂ (H b) (x, η) (0, 1) := by
    by_cases hlt : ‖ζ‖ < 4 / 3
    · simp only [hlt, ↓reduceIte]
      have hpH : (x, ζ) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨mem_ball_zero_iff.mpr (by linarith [(q_norm_le_norm_toLp2 x).trans_lt hx]),
          mem_ball_zero_iff.mpr (by linarith)⟩
      have hOpenX : IsOpen {s : ℂ | ‖(WithLp.toLp 2 (x + s • v) : EuclideanSpace ℂ Index)‖ < r} :=
        isOpen_lt ((qToLp2CLM.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).norm)
          continuous_const
      have h0X : (0 : ℂ) ∈ {s : ℂ | ‖(WithLp.toLp 2 (x + s • v) : EuclideanSpace ℂ Index)‖ < r} := by
        simpa using hx
      have hdX : HasDerivAt (fun s : ℂ => H a (x + s • v, ζ)) (fderiv ℂ (H a) (x, ζ) (v, 0)) 0 := by
        have hr1 : HasDerivAt (fun s : ℂ => (x + s • v, ζ)) (v, (0 : ℂ)) 0 := by
          have h1 : HasDerivAt (fun s : ℂ => x + s • v) ((1 : ℂ) • v) 0 :=
            ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
          rw [one_smul] at h1
          exact q_hasDerivAt_prodMk h1 (hasDerivAt_const (0 : ℂ) ζ)
        have hH0 : HasFDerivAt (H a) (fderiv ℂ (H a) (x, ζ)) (x + (0 : ℂ) • v, ζ) := by
          rw [zero_smul, add_zero]
          exact ((hMaps a).2.2.1 (x, ζ) hpH).differentiableAt.hasFDerivAt
        exact hH0.comp_hasDerivAt 0 hr1
      have hEqX : (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) a) =ᶠ[𝓝 (0 : ℂ)]
          (fun s : ℂ => H a (x + s • v, ζ)) := by
        filter_upwards [hOpenX.mem_nhds h0X] with s hs
        exact (hEll_in (x + s • v) a ζ hs hlt).2.2
      have hHolX : IsAtlasHolAt O φ (fun s : ℂ => ℓ (x + s • v) a ζ) (0 : ℂ) a :=
        ⟨by filter_upwards [hOpenX.mem_nhds h0X] with s hs; exact (hEll_in (x + s • v) a ζ hs hlt).2.1,
          hdX.differentiableAt.congr_of_eventuallyEq hEqX⟩
      have hdZ : HasDerivAt (fun ζ' : ℂ => H a (x, ζ')) (fderiv ℂ (H a) (x, ζ) (0, 1)) ζ :=
        ((hMaps a).2.2.1 (x, ζ) hpH).differentiableAt.hasFDerivAt.comp_hasDerivAt ζ
          (q_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_id ζ))
      have hEqZ : (fun ζ' : ℂ => atlasCoord φ (ℓ x a ζ') a) =ᶠ[𝓝 ζ]
          (fun ζ' : ℂ => H a (x, ζ')) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with ζ' hζ'
        exact (hEll_in x a ζ' hx hζ').2.2
      have hHolZ : IsAtlasHolAt O φ (ℓ x a) ζ a :=
        ⟨by filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with ζ' hζ'
            exact (hEll_in x a ζ' hx hζ').2.1,
          hdZ.differentiableAt.congr_of_eventuallyEq hEqZ⟩
      have hdx_a : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) a) (0 : ℂ) =
          fderiv ℂ (H a) (x, ζ) (v, 0) :=
        hEqX.deriv_eq.trans hdX.deriv
      have hdz_a : alphaCurveVel φ (ℓ x) a ζ a = fderiv ℂ (H a) (x, ζ) (0, 1) :=
        hEqZ.deriv_eq.trans hdZ.deriv
      have hdx_j := deriv_atlasCoord_chart_change hAtlas (fun s : ℂ => ℓ (x + s • v) a ζ) (0 : ℂ)
        a j hHolX (by simpa only [zero_smul, add_zero] using hj)
      have hdz_j : alphaCurveVel φ (ℓ x) a ζ j =
          fderiv ℂ (φ a j) (atlasCoord φ (ℓ x a ζ) a) (alphaCurveVel φ (ℓ x) a ζ a) :=
        deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ a j hHolZ hj
      have hch := atlasCoord_chart_change hAtlas hHolZ.1.self_of_nhds hj
      simp only [zero_smul, add_zero] at hdx_j
      rw [hdx_j, hdz_j, hdx_a, hdz_a]
      constructor
      · rintro ⟨t, ht⟩
        rw [← map_smul] at ht
        exact ⟨t, fderiv_phi_inj hAtlas a j _ hch.1 ht⟩
      · rintro ⟨t, ht⟩
        exact ⟨t, by rw [ht, map_smul]⟩
    · simp only [hlt, ↓reduceIte]
      have hgt : 3 / 4 < ‖ζ‖ := by linarith
      have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]
        linarith
      have hswH : (x, ζ⁻¹) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨mem_ball_zero_iff.mpr (by linarith [(q_norm_le_norm_toLp2 x).trans_lt hx]),
          mem_ball_zero_iff.mpr (by linarith)⟩
      have hOpenX : IsOpen {s : ℂ | ‖(WithLp.toLp 2 (x + s • v) : EuclideanSpace ℂ Index)‖ < r} :=
        isOpen_lt ((qToLp2CLM.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).norm)
          continuous_const
      have h0X : (0 : ℂ) ∈ {s : ℂ | ‖(WithLp.toLp 2 (x + s • v) : EuclideanSpace ℂ Index)‖ < r} := by
        simpa using hx
      have hdX : HasDerivAt (fun s : ℂ => H (!a) (x + s • v, ζ⁻¹))
          (fderiv ℂ (H (!a)) (x, ζ⁻¹) (v, 0)) 0 := by
        have hr1 : HasDerivAt (fun s : ℂ => (x + s • v, ζ⁻¹)) (v, (0 : ℂ)) 0 := by
          have h1 : HasDerivAt (fun s : ℂ => x + s • v) ((1 : ℂ) • v) 0 :=
            ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
          rw [one_smul] at h1
          exact q_hasDerivAt_prodMk h1 (hasDerivAt_const (0 : ℂ) ζ⁻¹)
        have hH0 : HasFDerivAt (H (!a)) (fderiv ℂ (H (!a)) (x, ζ⁻¹)) (x + (0 : ℂ) • v, ζ⁻¹) := by
          rw [zero_smul, add_zero]
          exact ((hMaps (!a)).2.2.1 (x, ζ⁻¹) hswH).differentiableAt.hasFDerivAt
        exact hH0.comp_hasDerivAt 0 hr1
      have hEqX : (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) (!a)) =ᶠ[𝓝 (0 : ℂ)]
          (fun s : ℂ => H (!a) (x + s • v, ζ⁻¹)) := by
        filter_upwards [hOpenX.mem_nhds h0X] with s hs
        exact (hEll_out (x + s • v) a ζ hs hgt).2.2
      have hHolX : IsAtlasHolAt O φ (fun s : ℂ => ℓ (x + s • v) a ζ) (0 : ℂ) (!a) :=
        ⟨by filter_upwards [hOpenX.mem_nhds h0X] with s hs; exact (hEll_out (x + s • v) a ζ hs hgt).2.1,
          hdX.differentiableAt.congr_of_eventuallyEq hEqX⟩
      have hdZ : HasDerivAt (fun ζ' : ℂ => H (!a) (x, ζ'⁻¹))
          ((-((ζ ^ 2)⁻¹)) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, 1)) ζ := by
        have h1 := ((hMaps (!a)).2.2.1 (x, ζ⁻¹) hswH).differentiableAt.hasFDerivAt.comp_hasDerivAt ζ
          (q_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_inv hne))
        have hsm : ((0 : Point), -((ζ ^ 2)⁻¹)) = (-((ζ ^ 2)⁻¹)) • ((0 : Point), (1 : ℂ)) := by
          apply Prod.ext <;> simp
        rwa [hsm, map_smul] at h1
      have hEqZ : (fun ζ' : ℂ => atlasCoord φ (ℓ x a ζ') (!a)) =ᶠ[𝓝 ζ]
          (fun ζ' : ℂ => H (!a) (x, ζ'⁻¹)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with ζ' hζ'
        exact (hEll_out x a ζ' hx hζ').2.2
      have hHolZ : IsAtlasHolAt O φ (ℓ x a) ζ (!a) :=
        ⟨by filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with ζ' hζ'
            exact (hEll_out x a ζ' hx hζ').2.1,
          hdZ.differentiableAt.congr_of_eventuallyEq hEqZ⟩
      have hdx_b : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) (!a)) (0 : ℂ) =
          fderiv ℂ (H (!a)) (x, ζ⁻¹) (v, 0) := hEqX.deriv_eq.trans hdX.deriv
      have hdz_b : alphaCurveVel φ (ℓ x) a ζ (!a) =
          (-((ζ ^ 2)⁻¹)) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, 1) := hEqZ.deriv_eq.trans hdZ.deriv
      have hdx_j := deriv_atlasCoord_chart_change hAtlas (fun s : ℂ => ℓ (x + s • v) a ζ) (0 : ℂ)
        (!a) j hHolX (by simpa only [zero_smul, add_zero] using hj)
      have hdz_j : alphaCurveVel φ (ℓ x) a ζ j =
          fderiv ℂ (φ (!a) j) (atlasCoord φ (ℓ x a ζ) (!a)) (alphaCurveVel φ (ℓ x) a ζ (!a)) :=
        deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ (!a) j hHolZ hj
      have hch := atlasCoord_chart_change hAtlas hHolZ.1.self_of_nhds hj
      have hsc : (-((ζ ^ 2)⁻¹)) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hne))
      simp only [zero_smul, add_zero] at hdx_j
      rw [hdx_j, hdz_j, hdx_b, hdz_b]
      constructor
      · rintro ⟨t, ht⟩
        rw [← map_smul, smul_smul] at ht
        exact ⟨t * -((ζ ^ 2)⁻¹), fderiv_phi_inj hAtlas (!a) j _ hch.1 ht⟩
      · rintro ⟨t, ht⟩
        refine ⟨t * (-((ζ ^ 2)⁻¹))⁻¹, ?_⟩
        rw [ht, map_smul, map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hsc, mul_one]
  -- Assemble T_e_2_short_leaf_quotient_core
  refine ⟨R₀, r, U, O, φ, Ψ, H, Γ, ℓ, hR₀pos, hR₀ρ, hFields,
    hr_pos, h2r_R₀, hAtlas, hOpenQ, hT2Q, hQuotIff, ?_, ?_, hOverlap, hEll_hol, hEll_in, ?_,
    hCentral, ?_, ?_, hO_mem_crit⟩
  · -- Analytic hit maps H and whole-parent bounds with rH
    refine ⟨rH, by linarith, hrH_le_R₀, fun a => ⟨(hMaps a).2.2.1,
      fun z hz => ⟨((hMaps a).2.2.2.2.1 z hz).1, ((hMaps a).2.2.2.2.1 z hz).2.1⟩,
      (hMaps a).2.2.2.2.2.1,
      fun p hp1 hp2 => ((hMaps a).2.2.2.2.2.2.1 p hp1 hp2).1,
      fun z hz lam hlam => ⟨((hMaps a).2.2.2.2.2.2.2.2.2.1 z hz lam hlam).1,
        ((hMaps a).2.2.2.2.2.2.2.2.2.1 z hz lam hlam).2.1,
        ((hMaps a).2.2.2.2.2.2.2.2.2.1 z hz lam hlam).2.2.2.1⟩⟩⟩
  · -- Leaf graphs Γ and convexity
    intro a
    refine ⟨(hMaps a).2.2.2.1,
      fun z hz => ⟨((hMaps a).2.2.2.2.1 z hz).2.2.1, ((hMaps a).2.2.2.2.1 z hz).2.2.2⟩,
      fun z hz lam hlam => ?_,
      (hMaps a).2.2.2.2.2.2.2.2.2.2.2⟩
    have hg := (hMaps a).2.2.2.2.2.2.2.2.2.1 z hz lam hlam
    exact ⟨ball_subset_ball hrH_le_R₀ hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2⟩
  · -- Complete embedded lines and totally null alpha planes
    intro x hx
    refine ⟨fun a ζ a' ζ' => ⟨hEll_compat x hx a ζ a' ζ', hEll_inj x hx a ζ a' ζ'⟩,
      hVel_ne x hx, ?_⟩
    intro a ζ j hj v w hv hw
    rw [hAlphaPlane x hx a ζ j hj v] at hv
    rw [hAlphaPlane x hx a ζ j hj w] at hw
    dsimp only at hv hw
    let b := if ‖ζ‖ < 4 / 3 then a else !a
    let η := if ‖ζ‖ < 4 / 3 then ζ else ζ⁻¹
    have hη_lt : ‖η‖ < 4 / 3 := by
      dsimp only [η]; split_ifs with hlt
      · exact hlt
      · have hgt : 3 / 4 < ‖ζ‖ := by linarith
        have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]
        linarith
    have hSpan (u : Point) (hu : ∃ t : ℂ, fderiv ℂ (H b) (x, η) (u, 0) =
        t • fderiv ℂ (H b) (x, η) (0, 1)) :
        ∃ c₀ c₁ : ℂ, u = c₀ • alphaSpaceVec E b 0 (x, η) + c₁ • alphaSpaceVec E b 1 (x, η) := by
      obtain ⟨t, ht⟩ := hu
      have hker : fderiv ℂ (H b) (x, η) (u, -t) = 0 := by
        have hsp : (u, -t) = (u, (0 : ℂ)) - t • ((0 : Point), (1 : ℂ)) := by
          apply Prod.ext <;> simp
        rw [hsp, map_sub, map_smul, ht, sub_self]
      have hW := ker_fderiv_H_eq_span h E b r (U b) (H b) (Γ b)
        (hMaps b).2.2.2.1
        (fun p hp1 hp2 => ((hMaps b).2.2.1 p
          ⟨mem_ball_zero_iff.mpr (by linarith [(q_norm_le_norm_toLp2 p.1).trans_lt hp1]), hp2⟩).differentiableAt)
        (fun p hp1 hp2 => ((hMaps b).2.2.2.2.2.2.1 p hp1 hp2).1)
        (fun z hz lam hlam => ((hMaps b).2.2.2.2.2.2.2.2.2.1 z hz lam hlam).2.2.2.2)
        (x, η) hx (mem_ball_zero_iff.mpr (by linarith))
        ((hMaps b).2.2.2.2.2.2.2.1 (x, η) hx hη_lt) (u, -t) hker
      have hu1 : u = (alphaFree b u 0) • (alphaFieldNorm h E b 0 (x, η)).1 +
          (alphaFree b u 1) • (alphaFieldNorm h E b 1 (x, η)).1 := congrArg Prod.fst hW
      have hNorm1 (A : SpinIndex) : (alphaFieldNorm h E b A (x, η)).1 =
          ((alphaFreeMinor E b (x, η))⁻¹ 0 A) • alphaSpaceVec E b 0 (x, η) +
          ((alphaFreeMinor E b (x, η))⁻¹ 1 A) • alphaSpaceVec E b 1 (x, η) := by
        simp only [alphaFieldNorm, Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst]
        rfl
      rw [hNorm1 0, hNorm1 1] at hu1
      refine ⟨alphaFree b u 0 * (alphaFreeMinor E b (x, η))⁻¹ 0 0 +
          alphaFree b u 1 * (alphaFreeMinor E b (x, η))⁻¹ 0 1,
        alphaFree b u 0 * (alphaFreeMinor E b (x, η))⁻¹ 1 0 +
          alphaFree b u 1 * (alphaFreeMinor E b (x, η))⁻¹ 1 1, ?_⟩
      refine hu1.trans ?_; ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    obtain ⟨c₀, c₁, rfl⟩ := hSpan v hv
    obtain ⟨d₀, d₁, rfl⟩ := hSpan w hw
    have hxρ : x ∈ ball (0 : Point) ρ :=
      mem_ball_zero_iff.mpr (by linarith [(q_norm_le_norm_toLp2 x).trans_lt hx])
    have hO : (E x)ᵀ * h x * E x = metric := (hRad.2 x hxρ).2.1
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      alphaSpaceVec_null h E x hO b η 0 0, alphaSpaceVec_null h E x hO b η 0 1,
      alphaSpaceVec_null h E x hO b η 1 0, alphaSpaceVec_null h E x hO b η 1 1]
    simp
  · -- Exact central marked alpha plane at x = 0
    intro a ζ j hj v
    have h0r : ‖(WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index)‖ < r := by
      change ‖qToLp2CLM 0‖ < r
      rw [map_zero, norm_zero]
      exact hr_pos
    have h0eq : (fun s : ℂ => atlasCoord φ (ℓ (s • v) a ζ) j) =
        (fun s : ℂ => atlasCoord φ (ℓ ((0 : Point) + s • v) a ζ) j) := by
      funext s; simp only [zero_add]
    rw [h0eq, hAlphaPlane 0 h0r a ζ j hj v]
    dsimp only
    by_cases hlt : ‖ζ‖ < 4 / 3
    · simp only [hlt, ↓reduceIte]
      have hd1 := (hCentral a ζ (mem_ball_zero_iff.mpr (by linarith))).2 v 0
      have hd2 := (hCentral a ζ (mem_ball_zero_iff.mpr (by linarith))).2 0 1
      rw [hd1, hd2]
      constructor
      · rintro ⟨t, ht⟩ A
        rcases q_fin2_eq A with rfl | rfl
        · have h0 := congrFun ht 0; simpa using h0
        · have h1 := congrFun ht 1; simpa using h1
      · intro hsum
        refine ⟨0, ?_⟩
        ext i
        match i with
        | ⟨0, _⟩ =>
          change (![∑ A', v (0, A') * alphaPiLow a ζ A', ∑ A', v (1, A') * alphaPiLow a ζ A', 0] : Fin 3 → ℂ) 0 =
            ((0 : ℂ) • (![∑ A', (0 : Point) (0, A') * alphaPiLow a ζ A',
              ∑ A', (0 : Point) (1, A') * alphaPiLow a ζ A', 1] : Fin 3 → ℂ)) 0
          simpa using hsum 0
        | ⟨1, _⟩ =>
          change (![∑ A', v (0, A') * alphaPiLow a ζ A', ∑ A', v (1, A') * alphaPiLow a ζ A', 0] : Fin 3 → ℂ) 1 =
            ((0 : ℂ) • (![∑ A', (0 : Point) (0, A') * alphaPiLow a ζ A',
              ∑ A', (0 : Point) (1, A') * alphaPiLow a ζ A', 1] : Fin 3 → ℂ)) 1
          simpa using hsum 1
        | ⟨2, _⟩ =>
          change (![∑ A', v (0, A') * alphaPiLow a ζ A', ∑ A', v (1, A') * alphaPiLow a ζ A', 0] : Fin 3 → ℂ) 2 =
            ((0 : ℂ) • (![∑ A', (0 : Point) (0, A') * alphaPiLow a ζ A',
              ∑ A', (0 : Point) (1, A') * alphaPiLow a ζ A', 1] : Fin 3 → ℂ)) 2
          simp
    · simp only [hlt, ↓reduceIte]
      have hgt : 3 / 4 < ‖ζ‖ := by linarith
      have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]
        linarith
      have hd1 := (hCentral (!a) ζ⁻¹ (mem_ball_zero_iff.mpr (by linarith))).2 v 0
      have hd2 := (hCentral (!a) ζ⁻¹ (mem_ball_zero_iff.mpr (by linarith))).2 0 1
      rw [hd1, hd2]
      have hscale (A : SpinIndex) :
          (∑ A', v (A, A') * alphaPiLow a ζ A') = ζ * ∑ A', v (A, A') * alphaPiLow (!a) ζ⁻¹ A' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun A' _ => ?_)
        rw [q_alphaPiLow_swap a ζ hne A']; ring
      constructor
      · rintro ⟨t, ht⟩ A
        rw [hscale A]
        rcases q_fin2_eq A with rfl | rfl
        · have h0 : ∑ A', v (0, A') * alphaPiLow (!a) ζ⁻¹ A' = 0 := by simpa using congrFun ht 0
          rw [h0, mul_zero]
        · have h1 : ∑ A', v (1, A') * alphaPiLow (!a) ζ⁻¹ A' = 0 := by simpa using congrFun ht 1
          rw [h1, mul_zero]
      · intro hsum
        refine ⟨0, ?_⟩
        have hsum' (A : SpinIndex) : ∑ A', v (A, A') * alphaPiLow (!a) ζ⁻¹ A' = 0 :=
          (mul_eq_zero.mp ((hscale A).symm.trans (hsum A))).resolve_left hne
        ext i
        match i with
        | ⟨0, _⟩ =>
          change (![∑ A', v (0, A') * alphaPiLow (!a) ζ⁻¹ A', ∑ A', v (1, A') * alphaPiLow (!a) ζ⁻¹ A', 0] : Fin 3 → ℂ) 0 =
            ((0 : ℂ) • (![∑ A', (0 : Point) (0, A') * alphaPiLow (!a) ζ⁻¹ A',
              ∑ A', (0 : Point) (1, A') * alphaPiLow (!a) ζ⁻¹ A', 1] : Fin 3 → ℂ)) 0
          simpa using hsum' 0
        | ⟨1, _⟩ =>
          change (![∑ A', v (0, A') * alphaPiLow (!a) ζ⁻¹ A', ∑ A', v (1, A') * alphaPiLow (!a) ζ⁻¹ A', 0] : Fin 3 → ℂ) 1 =
            ((0 : ℂ) • (![∑ A', (0 : Point) (0, A') * alphaPiLow (!a) ζ⁻¹ A',
              ∑ A', (0 : Point) (1, A') * alphaPiLow (!a) ζ⁻¹ A', 1] : Fin 3 → ℂ)) 1
          simpa using hsum' 1
        | ⟨2, _⟩ =>
          change (![∑ A', v (0, A') * alphaPiLow (!a) ζ⁻¹ A', ∑ A', v (1, A') * alphaPiLow (!a) ζ⁻¹ A', 0] : Fin 3 → ℂ) 2 =
            ((0 : ℂ) • (![∑ A', (0 : Point) (0, A') * alphaPiLow (!a) ζ⁻¹ A',
              ∑ A', (0 : Point) (1, A') * alphaPiLow (!a) ζ⁻¹ A', 1] : Fin 3 → ℂ)) 2
          simp
  · -- Defining flow equations for `Ψ`
    intro a
    refine ⟨fun q hq => (hMaps a).1 q ⟨hq.1, ball_subset_ball (by linarith) hq.2.1, hq.2.2⟩,
      fun p hp => (hMaps a).2.1 p ⟨ball_subset_ball (by linarith) hp.1, hp.2⟩,
      (hMaps a).2.2.2.2.2.2.2.2.1,
      (hMaps a).2.2.2.2.2.2.2.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
