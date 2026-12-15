module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_proj_cotangent_annihilator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_2_proj_cotangent_annihilator_v1` (`S_8_2_proj_cotangent_annihilator_v1_v1`)

Proves Clauses (1) and (2) of Theorem 8.2 Block CL-B from `T_holo_osgood`:
1. `projCotangent` of any 3D holomorphic atlas is an `IsHoloAtlas 5` carrying an `IsHoloContact`
   structure `(projCotAlpha, projCotC)`.
2. For any 5D holomorphic contact manifold, 3D complex manifold, and alpha-submersion
   `IsAlphaSubmersion`, the canonical annihilator map `C(z) = Ann(dρ(𝒟_z))` is well-defined,
   holomorphic, covers `ρ`, pulls back `projCotAlpha` with nonzero multiplier intertwining the
   contact line bundles, has bijective differential (and hence local holomorphic inverses) via
   the perfect contact Levi pairing (`IsHoloContact` + symmetry of second derivatives), and maps
   Legendrian curves projecting to a 3-fold curve into its conormal locus.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-! ### Part 1: Analyticity and finite-dimensional calculus helpers -/

private lemma analyticAt_vec_of_differentiableOn {n m : ℕ} (hOsg : T_holo_osgood)
    {S : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → (Fin m → ℂ)}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) {x : Fin n → ℂ} (hx : x ∈ S) :
    AnalyticAt ℂ f x := by
  have hcomp : ∀ a : Fin m, AnalyticAt ℂ (fun y => f y a) x := by
    intro a
    have hda : DifferentiableOn ℂ (fun y => f y a) S := fun y hy =>
      ((differentiableAt_pi.mp (hf.differentiableAt (hS.mem_nhds hy))) a).differentiableWithinAt
    exact hOsg (Fin n → ℂ) S (fun y => f y a) hS hda x hx
  have hsum : AnalyticAt ℂ (fun y => ∑ a : Fin m, (f y a) • (Pi.single a 1 : Fin m → ℂ)) x :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ => (hcomp a).smul analyticAt_const
  have heq : (fun y => ∑ a : Fin m, (f y a) • (Pi.single a 1 : Fin m → ℂ)) = f := by
    funext y
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [heq] at hsum

private lemma differentiableOn_fderiv_apply {n : ℕ} (hOsg : T_holo_osgood)
    {S : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) (v : Fin n → ℂ) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) S := by
  intro y hy
  have hAna : AnalyticAt ℂ f y := hOsg (Fin n → ℂ) S f hS hf y hy
  have hDf : DifferentiableAt ℂ (fderiv ℂ f) y := hAna.fderiv.differentiableAt
  exact ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp y hDf.hasFDerivAt).differentiableAt.differentiableWithinAt

private lemma fderiv_coord_apply {n m : ℕ} {f : (Fin n → ℂ) → (Fin m → ℂ)} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f x) (b : Fin m) (v : Fin n → ℂ) :
    fderiv ℂ (fun u => f u b) x v = fderiv ℂ f x v b := by
  have h1 : HasFDerivAt (fun u => f u b)
      ((ContinuousLinearMap.proj b : (Fin m → ℂ) →L[ℂ] ℂ).comp (fderiv ℂ f x)) x :=
    (ContinuousLinearMap.proj b : (Fin m → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp x hf.hasFDerivAt
  rw [h1.fderiv]
  rfl

private lemma fderiv_expand_basis {n : ℕ} {f : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ} (w : Fin n → ℂ) :
    fderiv ℂ f x w = ∑ a : Fin n, w a * fderiv ℂ f x (Pi.single a 1) := by
  have hw : w = ∑ a : Fin n, w a • (Pi.single a 1 : Fin n → ℂ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma differentiableAt_vec2 {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun z => ![f z, g z]) x := by
  rw [differentiableAt_pi]
  intro a
  fin_cases a
  · exact hf
  · exact hg

private lemma differentiableAt_fun_div {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (hgx : g x ≠ 0) :
    DifferentiableAt ℂ (fun y => f y / g y) x := by
  have hinv : DifferentiableAt ℂ (fun y => (g y)⁻¹) x := hg.inv hgx
  have hmul : DifferentiableAt ℂ (fun y => f y * (g y)⁻¹) x := hf.mul hinv
  have heq : (fun y => f y * (g y)⁻¹) = (fun y => f y / g y) := by
    funext y; exact (div_eq_mul_inv (f y) (g y)).symm
  rwa [heq] at hmul

private lemma sndFDeriv_symm_of_analyticAt {n : ℕ} {f : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : AnalyticAt ℂ f x) (v w : Fin n → ℂ) :
    fderiv ℂ (fderiv ℂ f) x v w = fderiv ℂ (fderiv ℂ f) x w v := by
  let R : ((Fin n → ℂ) →L[ℂ] ℂ) →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun L => L.restrictScalars ℝ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun L => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun u => L.le_opNorm u)
  have hf_ev : ∀ᶠ y in 𝓝 x, HasFDerivAt f ((fderiv ℂ f y).restrictScalars ℝ) y := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    exact hy.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hf'_at : HasFDerivAt (fun y => (fderiv ℂ f y).restrictScalars ℝ)
      (R.comp ((fderiv ℂ (fderiv ℂ f) x).restrictScalars ℝ)) x :=
    R.hasFDerivAt.comp x (hf.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  exact second_derivative_symmetric_of_eventually hf_ev hf'_at v w

/-! ### Part 2: Explicit 3×3 determinant and adjugate for smooth matrix inversion -/

private def det3 (M : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private def adj3 (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>   M 1 1 * M 2 2 - M 1 2 * M 2 1
    | ⟨0, _⟩, ⟨1, _⟩ => -(M 0 1 * M 2 2 - M 0 2 * M 2 1)
    | ⟨0, _⟩, ⟨2, _⟩ =>   M 0 1 * M 1 2 - M 0 2 * M 1 1
    | ⟨1, _⟩, ⟨0, _⟩ => -(M 1 0 * M 2 2 - M 1 2 * M 2 0)
    | ⟨1, _⟩, ⟨1, _⟩ =>   M 0 0 * M 2 2 - M 0 2 * M 2 0
    | ⟨1, _⟩, ⟨2, _⟩ => -(M 0 0 * M 1 2 - M 0 2 * M 1 0)
    | ⟨2, _⟩, ⟨0, _⟩ =>   M 1 0 * M 2 1 - M 1 1 * M 2 0
    | ⟨2, _⟩, ⟨1, _⟩ => -(M 0 0 * M 2 1 - M 0 1 * M 2 0)
    | ⟨2, _⟩, ⟨2, _⟩ =>   M 0 0 * M 1 1 - M 0 1 * M 1 0

private lemma det3_one : det3 (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  simp [det3]

private lemma adj3_mulVec_mulVec (M : Matrix (Fin 3) (Fin 3) ℂ) (ξ : Fin 3 → ℂ) :
    (adj3 M).mulVec (M.mulVec ξ) = det3 M • ξ := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, adj3, det3, Fin.sum_univ_three] <;> ring

private lemma differentiableAt_det3 {n : ℕ} {M : (Fin n → ℂ) → Matrix (Fin 3) (Fin 3) ℂ}
    {x : Fin n → ℂ} (hM : ∀ i j, DifferentiableAt ℂ (fun y => M y i j) x) :
    DifferentiableAt ℂ (fun y => det3 (M y)) x := by
  unfold det3
  exact (((hM 0 0).mul (((hM 1 1).mul (hM 2 2)).sub ((hM 1 2).mul (hM 2 1)))).sub
    ((hM 0 1).mul (((hM 1 0).mul (hM 2 2)).sub ((hM 1 2).mul (hM 2 0))))).add
    ((hM 0 2).mul (((hM 1 0).mul (hM 2 1)).sub ((hM 1 1).mul (hM 2 0))))

private lemma differentiableAt_adj3 {n : ℕ} {M : (Fin n → ℂ) → Matrix (Fin 3) (Fin 3) ℂ}
    {x : Fin n → ℂ} (hM : ∀ i j, DifferentiableAt ℂ (fun y => M y i j) x) (i j : Fin 3) :
    DifferentiableAt ℂ (fun y => adj3 (M y) i j) x := by
  fin_cases i <;> fin_cases j <;> simp only [adj3, Matrix.of_apply]
  · exact ((hM 1 1).mul (hM 2 2)).sub ((hM 1 2).mul (hM 2 1))
  · exact (((hM 0 1).mul (hM 2 2)).sub ((hM 0 2).mul (hM 2 1))).neg
  · exact ((hM 0 1).mul (hM 1 2)).sub ((hM 0 2).mul (hM 1 1))
  · exact (((hM 1 0).mul (hM 2 2)).sub ((hM 1 2).mul (hM 2 0))).neg
  · exact ((hM 0 0).mul (hM 2 2)).sub ((hM 0 2).mul (hM 2 0))
  · exact (((hM 0 0).mul (hM 1 2)).sub ((hM 0 2).mul (hM 1 0))).neg
  · exact ((hM 1 0).mul (hM 2 1)).sub ((hM 1 1).mul (hM 2 0))
  · exact (((hM 0 0).mul (hM 2 1)).sub ((hM 0 1).mul (hM 2 0))).neg
  · exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))

/-! ### Part 3: Basic algebra & calculus of `cotBase`, `cotSlope`, `cotJoin`, `cotCovector` -/

private lemma cotBase_cotJoin (y : Fin 3 → ℂ) (p : Fin 2 → ℂ) :
    cotBase (cotJoin y p) = y := by
  ext a; fin_cases a <;> rfl

private lemma cotSlope_cotJoin (y : Fin 3 → ℂ) (p : Fin 2 → ℂ) :
    cotSlope (cotJoin y p) = p := by
  ext a; fin_cases a <;> rfl

private lemma cotJoin_cotBase_cotSlope (z : Fin 5 → ℂ) :
    cotJoin (cotBase z) (cotSlope z) = z := by
  ext a; fin_cases a <;> rfl

private lemma cotCovector_self (k : Fin 3) (p : Fin 2 → ℂ) :
    cotCovector k p k = 1 := by
  fin_cases k <;> rfl

private lemma cotCovector_idx1 (k : Fin 3) (p : Fin 2 → ℂ) :
    cotCovector k p (cotIdx1 k) = p 0 := by
  fin_cases k <;> rfl

private lemma cotCovector_idx2 (k : Fin 3) (p : Fin 2 → ℂ) :
    cotCovector k p (cotIdx2 k) = p 1 := by
  fin_cases k <;> rfl

private lemma cotCovector_ne_zero (k : Fin 3) (p : Fin 2 → ℂ) :
    cotCovector k p ≠ 0 := by
  intro h
  have h1 := congrFun h k
  rw [cotCovector_self] at h1
  exact one_ne_zero h1

private lemma smul_cotCovector_eq (k : Fin 3) (ξ : Fin 3 → ℂ) (hξ : ξ k ≠ 0) :
    ξ k • cotCovector k ![ξ (cotIdx1 k) / ξ k, ξ (cotIdx2 k) / ξ k] = ξ := by
  ext a
  fin_cases k
  · have h0 : ξ 0 ≠ 0 := hξ
    fin_cases a
    · simp [cotCovector]
    · simp [cotCovector, cotIdx1, mul_div_cancel₀ _ h0]
    · simp [cotCovector, cotIdx2, mul_div_cancel₀ _ h0]
  · have h1 : ξ 1 ≠ 0 := hξ
    fin_cases a
    · simp [cotCovector, cotIdx1, mul_div_cancel₀ _ h1]
    · simp [cotCovector]
    · simp [cotCovector, cotIdx2, mul_div_cancel₀ _ h1]
  · have h2 : ξ 2 ≠ 0 := hξ
    fin_cases a
    · simp [cotCovector, cotIdx1, mul_div_cancel₀ _ h2]
    · simp [cotCovector, cotIdx2, mul_div_cancel₀ _ h2]
    · simp [cotCovector]

private lemma cotCovector_div_eq (k : Fin 3) (ξ : Fin 3 → ℂ) (hξ : ξ k ≠ 0) :
    cotCovector k ![ξ (cotIdx1 k) / ξ k, ξ (cotIdx2 k) / ξ k] = (ξ k)⁻¹ • ξ := by
  have h := smul_cotCovector_eq k ξ hξ
  calc
    cotCovector k ![ξ (cotIdx1 k) / ξ k, ξ (cotIdx2 k) / ξ k]
        = (ξ k)⁻¹ • (ξ k • cotCovector k ![ξ (cotIdx1 k) / ξ k, ξ (cotIdx2 k) / ξ k]) := by
          rw [smul_smul, inv_mul_cancel₀ hξ, one_smul]
    _ = (ξ k)⁻¹ • ξ := by rw [h]

private lemma cotBase_clm_apply (z : Fin 5 → ℂ) (a : Fin 3) :
    cotBase z a = z (Fin.castLE (by omega) a) := by
  fin_cases a <;> rfl

private def cotBaseCLM : (Fin 5 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.castLE (by omega) a)

private lemma cotBaseCLM_apply (z : Fin 5 → ℂ) : cotBaseCLM z = cotBase z := by
  ext a; fin_cases a <;> rfl

private def cotSlopeCLM : (Fin 5 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun a =>
    match a with
    | ⟨0, _⟩ => ContinuousLinearMap.proj 3
    | ⟨1, _⟩ => ContinuousLinearMap.proj 4

private lemma cotSlopeCLM_apply (z : Fin 5 → ℂ) : cotSlopeCLM z = cotSlope z := by
  ext a; fin_cases a <;> rfl

private lemma continuous_cotBase : Continuous cotBase := by
  simpa only [← funext cotBaseCLM_apply] using cotBaseCLM.continuous

private lemma differentiable_cotBase : Differentiable ℂ cotBase := by
  simpa only [← funext cotBaseCLM_apply] using cotBaseCLM.differentiable

private lemma continuous_cotSlope : Continuous cotSlope := by
  simpa only [← funext cotSlopeCLM_apply] using cotSlopeCLM.continuous

private lemma differentiable_cotSlope : Differentiable ℂ cotSlope := by
  simpa only [← funext cotSlopeCLM_apply] using cotSlopeCLM.differentiable

private lemma differentiableAt_cotJoin {n : ℕ} {f : (Fin n → ℂ) → (Fin 3 → ℂ)}
    {g : (Fin n → ℂ) → (Fin 2 → ℂ)} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun z => cotJoin (f z) (g z)) x := by
  rw [differentiableAt_pi]
  intro a
  fin_cases a
  · exact (differentiableAt_pi.mp hf) 0
  · exact (differentiableAt_pi.mp hf) 1
  · exact (differentiableAt_pi.mp hf) 2
  · exact (differentiableAt_pi.mp hg) 0
  · exact (differentiableAt_pi.mp hg) 1

private lemma differentiableAt_cotCovector {n : ℕ} (k : Fin 3)
    {g : (Fin n → ℂ) → (Fin 2 → ℂ)} {x : Fin n → ℂ} (hg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun z => cotCovector k (g z)) x := by
  rw [differentiableAt_pi]
  intro a
  fin_cases k <;> fin_cases a <;> dsimp only [cotCovector]
  · exact differentiableAt_const 1
  · exact (differentiableAt_pi.mp hg) 0
  · exact (differentiableAt_pi.mp hg) 1
  · exact (differentiableAt_pi.mp hg) 0
  · exact differentiableAt_const 1
  · exact (differentiableAt_pi.mp hg) 1
  · exact (differentiableAt_pi.mp hg) 0
  · exact (differentiableAt_pi.mp hg) 1
  · exact differentiableAt_const 1

private lemma continuous_cotCovector (k : Fin 3) : Continuous (cotCovector k) := by
  rw [continuous_pi_iff]
  intro a
  fin_cases k <;> fin_cases a <;> dsimp only [cotCovector]
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 0
  · exact continuous_const
  · exact continuous_apply 1
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const

private lemma projCotAlpha_apply {ι : Type} (ik : ι × Fin 3) (z v : Fin 5 → ℂ) :
    projCotAlpha ik z v = ∑ a : Fin 3, cotCovector ik.2 (cotSlope z) a * cotBase v a := by
  simp [projCotAlpha, cotBase, Fin.sum_univ_three]

private lemma firstNonzeroFin3_ne_zero {ξ : Fin 3 → ℂ} (hξ : ξ ≠ 0) :
    ξ (firstNonzeroFin3 ξ) ≠ 0 := by
  unfold firstNonzeroFin3
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · intro h2
    apply hξ
    ext a
    fin_cases a
    · exact not_not.mp h0
    · exact not_not.mp h1
    · exact h2

/-! ### Part 4: Properties of `cotTransform` on a 3D holomorphic atlas -/

private lemma cotTransform_smul {ι : Type}
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (i j : ι) (y : Fin 3 → ℂ) (c : ℂ) (ξ : Fin 3 → ℂ) :
    cotTransform φ i j y (c • ξ) = c • cotTransform φ i j y ξ := by
  ext a
  simp only [cotTransform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma cotTransform_zero {ι : Type}
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (i j : ι) (y : Fin 3 → ℂ) :
    cotTransform φ i j y 0 = 0 := by
  ext a
  simp [cotTransform]

private lemma cotTransform_pair_raw {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j)
    (ξ w : Fin 3 → ℂ) :
    (∑ a : Fin 3, cotTransform φ i j y ξ a * w a) =
      ∑ b : Fin 3, ξ b * fderiv ℂ (φ j i) (φ i j y) w b := by
  rcases hA with ⟨_, hO, _, hDiff, hMaps, _, _, _⟩
  have hφy : φ i j y ∈ O j i := hMaps i j hy
  have hDji : DifferentiableAt ℂ (φ j i) (φ i j y) :=
    (hDiff j i).differentiableAt ((hO j i).1.mem_nhds hφy)
  calc
    ∑ a : Fin 3, cotTransform φ i j y ξ a * w a
        = ∑ a : Fin 3, ∑ b : Fin 3,
            ξ b * (w a * fderiv ℂ (fun u => φ j i u b) (φ i j y) (Pi.single a 1)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [cotTransform, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b : Fin 3, ξ b * ∑ a : Fin 3,
          w a * fderiv ℂ (fun u => φ j i u b) (φ i j y) (Pi.single a 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ b : Fin 3, ξ b * fderiv ℂ (fun u => φ j i u b) (φ i j y) w := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← fderiv_expand_basis]
    _ = ∑ b : Fin 3, ξ b * fderiv ℂ (φ j i) (φ i j y) w b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [fderiv_coord_apply hDji b w]

private lemma fderiv_transition_inv {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {i j : ι} {y : Fin n → ℂ} (hy : y ∈ O i j) (v : Fin n → ℂ) :
    fderiv ℂ (φ j i) (φ i j y) (fderiv ℂ (φ i j) y v) = v := by
  rcases hA with ⟨_, hO, _, hDiff, hMaps, hInv, _, _⟩
  have hDij : DifferentiableAt ℂ (φ i j) y :=
    (hDiff i j).differentiableAt ((hO i j).1.mem_nhds hy)
  have hDji : DifferentiableAt ℂ (φ j i) (φ i j y) :=
    (hDiff j i).differentiableAt ((hO j i).1.mem_nhds (hMaps i j hy))
  have hev : (fun x => φ j i (φ i j x)) =ᶠ[𝓝 y] id := by
    filter_upwards [(hO i j).1.mem_nhds hy] with x hx
    exact hInv i j x hx
  have h1 : fderiv ℂ (fun x => φ j i (φ i j x)) y =
      (fderiv ℂ (φ j i) (φ i j y)).comp (fderiv ℂ (φ i j) y) :=
    (hDji.hasFDerivAt.comp y hDij.hasFDerivAt).fderiv
  have h2 : fderiv ℂ (fun x => φ j i (φ i j x)) y = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
    rw [hev.fderiv_eq, fderiv_id]
  have h3 := congrArg (fun L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => L v) (h1.symm.trans h2)
  simpa using h3

private lemma cotTransform_pair {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j)
    (ξ v : Fin 3 → ℂ) :
    (∑ a : Fin 3, cotTransform φ i j y ξ a * fderiv ℂ (φ i j) y v a) =
      ∑ b : Fin 3, ξ b * v b := by
  rw [cotTransform_pair_raw hA hy ξ (fderiv ℂ (φ i j) y v)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fderiv_transition_inv hA hy v]

private lemma cotTransform_self {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i : ι} {y : Fin 3 → ℂ} (hy : y ∈ U i) (ξ : Fin 3 → ℂ) :
    cotTransform φ i i y ξ = ξ := by
  rcases hA with ⟨hU, _, hId, _, _, _, _, _⟩
  ext a
  have hφy : φ i i y = y := (hId i).2 y hy
  have hcoord : ∀ b : Fin 3,
      fderiv ℂ (fun u => φ i i u b) y (Pi.single a 1) = (Pi.single a 1 : Fin 3 → ℂ) b := by
    intro b
    have hev : (fun u => φ i i u b) =ᶠ[𝓝 y] (fun u => u b) := by
      filter_upwards [(hU i).mem_nhds hy] with u hu
      rw [(hId i).2 u hu]
    rw [hev.fderiv_eq]
    have hproj : HasFDerivAt (fun u : Fin 3 → ℂ => u b)
        (ContinuousLinearMap.proj b : (Fin 3 → ℂ) →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj b : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt
    rw [hproj.fderiv]
    rfl
  simp only [cotTransform, hφy]
  calc
    ∑ b : Fin 3, ξ b * fderiv ℂ (fun u => φ i i u b) y (Pi.single a 1)
        = ∑ b : Fin 3, ξ b * (Pi.single a 1 : Fin 3 → ℂ) b := by
          refine Finset.sum_congr rfl fun b _ => by rw [hcoord b]
    _ = ξ a := by simp [Pi.single_apply]

private lemma cotTransform_cocycle {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i j l : ι} {y : Fin 3 → ℂ}
    (hy : y ∈ O i j) (hyl : φ i j y ∈ O j l) (ξ : Fin 3 → ℂ) :
    cotTransform φ j l (φ i j y) (cotTransform φ i j y ξ) = cotTransform φ i l y ξ := by
  rcases hA with ⟨hU, hO, hId, hDiff, hMaps, hInv, hCoc, hHaus⟩
  have hA' : IsHoloAtlas 3 U O φ := ⟨hU, hO, hId, hDiff, hMaps, hInv, hCoc, hHaus⟩
  have h_il : y ∈ O i l ∧ φ j l (φ i j y) = φ i l y := hCoc i j l y hy hyl
  set w₀ := φ i l y
  have hw₀_lj : w₀ ∈ O l j := by
    rw [← h_il.2]
    exact hMaps j l hyl
  have hφlj_w₀ : φ l j w₀ = φ i j y := by
    rw [← h_il.2]
    exact hInv j l (φ i j y) hyl
  have hφlj_ji : φ l j w₀ ∈ O j i := by
    rw [hφlj_w₀]
    exact hMaps i j hy
  have hDlj : DifferentiableAt ℂ (φ l j) w₀ :=
    (hDiff l j).differentiableAt ((hO l j).1.mem_nhds hw₀_lj)
  have hDji : DifferentiableAt ℂ (φ j i) (φ l j w₀) :=
    (hDiff j i).differentiableAt ((hO j i).1.mem_nhds hφlj_ji)
  have hDli : DifferentiableAt ℂ (φ l i) w₀ :=
    (hDiff l i).differentiableAt ((hO l i).1.mem_nhds (hMaps i l h_il.1))
  have hev : (fun w => φ j i (φ l j w)) =ᶠ[𝓝 w₀] φ l i := by
    have hpre : (φ l j) ⁻¹' O j i ∈ 𝓝 w₀ :=
      hDlj.continuousAt.preimage_mem_nhds ((hO j i).1.mem_nhds hφlj_ji)
    filter_upwards [(hO l j).1.mem_nhds hw₀_lj, hpre] with w hw_lj hw_ji
    exact (hCoc l j i w hw_lj hw_ji).2
  have hcomp : ∀ v, fderiv ℂ (φ j i) (φ i j y) (fderiv ℂ (φ l j) w₀ v) =
      fderiv ℂ (φ l i) w₀ v := by
    intro v
    have h1 : fderiv ℂ (fun w => φ j i (φ l j w)) w₀ =
        (fderiv ℂ (φ j i) (φ l j w₀)).comp (fderiv ℂ (φ l j) w₀) :=
      (hDji.hasFDerivAt.comp w₀ hDlj.hasFDerivAt).fderiv
    have h2 : fderiv ℂ (fun w => φ j i (φ l j w)) w₀ = fderiv ℂ (φ l i) w₀ := hev.fderiv_eq
    have h3 := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) (h1.symm.trans h2)
    simpa only [ContinuousLinearMap.comp_apply, hφlj_w₀] using h3
  ext a
  calc
    cotTransform φ j l (φ i j y) (cotTransform φ i j y ξ) a
        = ∑ c : Fin 3, cotTransform φ i j y ξ c *
            fderiv ℂ (fun u => φ l j u c) w₀ (Pi.single a 1) := by
          simp [cotTransform, w₀, h_il.2]
    _ = ∑ c : Fin 3, cotTransform φ i j y ξ c *
          fderiv ℂ (φ l j) w₀ (Pi.single a 1) c := by
          refine Finset.sum_congr rfl fun c _ => by rw [fderiv_coord_apply hDlj c]
    _ = ∑ b : Fin 3, ξ b *
          fderiv ℂ (φ j i) (φ i j y) (fderiv ℂ (φ l j) w₀ (Pi.single a 1)) b :=
          cotTransform_pair_raw hA' hy ξ _
    _ = ∑ b : Fin 3, ξ b * fderiv ℂ (φ l i) w₀ (Pi.single a 1) b := by
          refine Finset.sum_congr rfl fun b _ => by rw [hcomp]
    _ = ∑ b : Fin 3, ξ b * fderiv ℂ (fun u => φ l i u b) w₀ (Pi.single a 1) := by
          refine Finset.sum_congr rfl fun b _ => by rw [fderiv_coord_apply hDli b]
    _ = cotTransform φ i l y ξ a := rfl

private lemma cotTransform_inv {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j) (ξ : Fin 3 → ℂ) :
    cotTransform φ j i (φ i j y) (cotTransform φ i j y ξ) = ξ := by
  have hmaps := hA.2.2.2.2.1 i j hy
  have hyU : y ∈ U i := (hA.2.1 i j).2 hy
  rw [cotTransform_cocycle hA hy hmaps ξ, cotTransform_self hA hyU ξ]

private lemma cotTransform_ne_zero {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j)
    {ξ : Fin 3 → ℂ} (hξ : ξ ≠ 0) :
    cotTransform φ i j y ξ ≠ 0 := by
  intro h0
  apply hξ
  have h1 := cotTransform_inv hA hy ξ
  rw [h0, cotTransform_zero] at h1
  exact h1.symm

private lemma differentiableOn_cotTransform_comp {ι : Type} {n : ℕ} (hOsg : T_holo_osgood)
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i j : ι} {S : Set (Fin n → ℂ)}
    {f : (Fin n → ℂ) → (Fin 3 → ℂ)} {g : (Fin n → ℂ) → (Fin 3 → ℂ)}
    (hS : IsOpen S) (hf_maps : ∀ z ∈ S, f z ∈ O i j)
    (hf : DifferentiableOn ℂ f S) (hg : DifferentiableOn ℂ g S) (a : Fin 3) :
    DifferentiableOn ℂ (fun z => cotTransform φ i j (f z) (g z) a) S := by
  rcases hA with ⟨_, hO, _, hDiff, hMaps, _, _, _⟩
  intro z hz
  have hfz : f z ∈ O i j := hf_maps z hz
  have hDf : DifferentiableAt ℂ f z := hf.differentiableAt (hS.mem_nhds hz)
  have hDg : DifferentiableAt ℂ g z := hg.differentiableAt (hS.mem_nhds hz)
  have hDφ : DifferentiableAt ℂ (φ i j) (f z) :=
    (hDiff i j).differentiableAt ((hO i j).1.mem_nhds hfz)
  have hφ_comp : DifferentiableAt ℂ (fun z' => φ i j (f z')) z :=
    (hDφ.hasFDerivAt.comp z hDf.hasFDerivAt).differentiableAt
  have hsum : DifferentiableAt ℂ
      (fun z' => ∑ b : Fin 3,
        g z' b * fderiv ℂ (fun u => φ j i u b) (φ i j (f z')) (Pi.single a 1)) z := by
    refine DifferentiableAt.fun_sum fun b _ => ?_
    have hgb : DifferentiableAt ℂ (fun z' => g z' b) z := (differentiableAt_pi.mp hDg) b
    have hφjib : DifferentiableOn ℂ (fun u => φ j i u b) (O j i) := fun u hu =>
      ((differentiableAt_pi.mp ((hDiff j i).differentiableAt ((hO j i).1.mem_nhds hu))) b).differentiableWithinAt
    set h_der : (Fin 3 → ℂ) → ℂ := fun u => fderiv ℂ (fun u' => φ j i u' b) u (Pi.single a 1)
    have hder : DifferentiableAt ℂ h_der (φ i j (f z)) :=
      (differentiableOn_fderiv_apply hOsg (hO j i).1 hφjib (Pi.single a 1)).differentiableAt
        ((hO j i).1.mem_nhds (hMaps i j hfz))
    have hder_comp : DifferentiableAt ℂ (fun z' => h_der (φ i j (f z'))) z :=
      DifferentiableAt.comp (g := h_der) z hder hφ_comp
    exact hgb.mul hder_comp
  exact hsum.differentiableWithinAt

/-! ### Part 5: Clause (1) — `projCotangent` is a 5D holomorphic contact manifold -/

private lemma projCot_isHoloAtlas {ι : Type} (hOsg : T_holo_osgood)
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) :
    IsHoloAtlas 5 (projCotU U) (projCotO O φ) (projCotPhi φ) := by
  rcases hA with ⟨hU, hO, hId, hDiff, hMaps, hInv, hCoc, hHaus⟩
  have hA' : IsHoloAtlas 3 U O φ := ⟨hU, hO, hId, hDiff, hMaps, hInv, hCoc, hHaus⟩
  have hS_open : ∀ ik jl : ι × Fin 3, IsOpen {z : Fin 5 → ℂ | cotBase z ∈ O ik.1 jl.1} :=
    fun ik jl => (hO ik.1 jl.1).1.preimage continuous_cotBase
  have hDiff_ct : ∀ (ik jl : ι × Fin 3) (a : Fin 3),
      DifferentiableOn ℂ
        (fun z => cotTransform φ ik.1 jl.1 (cotBase z) (cotCovector ik.2 (cotSlope z)) a)
        {z : Fin 5 → ℂ | cotBase z ∈ O ik.1 jl.1} := by
    intro ik jl a
    exact differentiableOn_cotTransform_comp hOsg hA' (hS_open ik jl) (fun _ hz => hz)
      differentiable_cotBase.differentiableOn
      (fun z _ => (differentiableAt_cotCovector ik.2 (differentiable_cotSlope z)).differentiableWithinAt) a
  have hO_open : ∀ ik jl, IsOpen (projCotO O φ ik jl) := by
    intro ik jl
    have hcont := (hDiff_ct ik jl jl.2).continuousOn
    have hne : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    exact hcont.isOpen_inter_preimage (hS_open ik jl) hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Chart domains open
    intro ik
    exact (hU ik.1).preimage continuous_cotBase
  · -- (2) Overlap domains open and contained in chart domains
    intro ik jl
    exact ⟨hO_open ik jl, fun z hz => (hO ik.1 jl.1).2 hz.1⟩
  · -- (3) Self overlap and identity transition
    intro ik
    refine ⟨?_, ?_⟩
    · ext z
      simp only [projCotO, projCotU, Set.mem_ofPred_eq, (hId ik.1).1]
      refine ⟨fun h => h.1, fun hz => ⟨hz, ?_⟩⟩
      rw [cotTransform_self hA' hz, cotCovector_self]
      exact one_ne_zero
    · intro z hz
      simp only [projCotPhi]
      rw [cotTransform_self hA' hz, (hId ik.1).2 (cotBase z) hz,
        cotCovector_self, cotCovector_idx1, cotCovector_idx2, div_one, div_one]
      have hp : ![cotSlope z 0, cotSlope z 1] = cotSlope z := by
        ext a; fin_cases a <;> rfl
      rw [hp, cotJoin_cotBase_cotSlope]
  · -- (4) Transitions differentiable on overlaps
    intro ik jl z hz
    have hSub : projCotO O φ ik jl ⊆ {z : Fin 5 → ℂ | cotBase z ∈ O ik.1 jl.1} :=
      fun _ h => h.1
    have hDb : DifferentiableAt ℂ (fun z' => φ ik.1 jl.1 (cotBase z')) z :=
      (((hDiff ik.1 jl.1).differentiableAt ((hO ik.1 jl.1).1.mem_nhds hz.1)).hasFDerivAt.comp z
        (differentiable_cotBase z).hasFDerivAt).differentiableAt
    have hDc : ∀ a : Fin 3, DifferentiableAt ℂ
        (fun z' => cotTransform φ ik.1 jl.1 (cotBase z') (cotCovector ik.2 (cotSlope z')) a) z :=
      fun a => ((hDiff_ct ik jl a).mono hSub).differentiableAt ((hO_open ik jl).mem_nhds hz)
    have hq1 := differentiableAt_fun_div (hDc (cotIdx1 jl.2)) (hDc jl.2) hz.2
    have hq2 := differentiableAt_fun_div (hDc (cotIdx2 jl.2)) (hDc jl.2) hz.2
    exact (differentiableAt_cotJoin hDb (differentiableAt_vec2 hq1 hq2)).differentiableWithinAt
  · -- (5) MapsTo overlap to reverse overlap
    intro ik jl z hz
    set ξ := cotCovector ik.2 (cotSlope z)
    set ξ' := cotTransform φ ik.1 jl.1 (cotBase z) ξ
    have hξ'l : ξ' jl.2 ≠ 0 := hz.2
    have hbase : cotBase (projCotPhi φ ik jl z) = φ ik.1 jl.1 (cotBase z) :=
      cotBase_cotJoin _ _
    have hcov : cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z)) = (ξ' jl.2)⁻¹ • ξ' := by
      rw [projCotPhi, cotSlope_cotJoin]
      exact cotCovector_div_eq jl.2 ξ' hξ'l
    refine ⟨?_, ?_⟩
    · rw [hbase]
      exact hMaps ik.1 jl.1 hz.1
    · rw [hbase, hcov, cotTransform_smul, cotTransform_inv hA' hz.1 ξ]
      simp only [Pi.smul_apply, smul_eq_mul, ξ, cotCovector_self, mul_one]
      exact inv_ne_zero hξ'l
  · -- (6) Inverse transition
    intro ik jl z hz
    set ξ := cotCovector ik.2 (cotSlope z)
    set ξ' := cotTransform φ ik.1 jl.1 (cotBase z) ξ
    have hξ'l : ξ' jl.2 ≠ 0 := hz.2
    have hbase : cotBase (projCotPhi φ ik jl z) = φ ik.1 jl.1 (cotBase z) :=
      cotBase_cotJoin _ _
    have hcov : cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z)) = (ξ' jl.2)⁻¹ • ξ' := by
      rw [projCotPhi, cotSlope_cotJoin]
      exact cotCovector_div_eq jl.2 ξ' hξ'l
    have hback : cotTransform φ jl.1 ik.1 (cotBase (projCotPhi φ ik jl z))
        (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) = (ξ' jl.2)⁻¹ • ξ := by
      rw [hbase, hcov, cotTransform_smul, cotTransform_inv hA' hz.1 ξ]
    have hcne : (ξ' jl.2)⁻¹ ≠ 0 := inv_ne_zero hξ'l
    change cotJoin (φ jl.1 ik.1 (cotBase (projCotPhi φ ik jl z)))
      ![cotTransform φ jl.1 ik.1 (cotBase (projCotPhi φ ik jl z))
          (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) (cotIdx1 ik.2) /
        cotTransform φ jl.1 ik.1 (cotBase (projCotPhi φ ik jl z))
          (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) ik.2,
        cotTransform φ jl.1 ik.1 (cotBase (projCotPhi φ ik jl z))
          (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) (cotIdx2 ik.2) /
        cotTransform φ jl.1 ik.1 (cotBase (projCotPhi φ ik jl z))
          (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) ik.2] = z
    rw [hback, hbase, hInv ik.1 jl.1 (cotBase z) hz.1]
    simp only [Pi.smul_apply, smul_eq_mul, ξ, cotCovector_self, cotCovector_idx1,
      cotCovector_idx2, mul_one, mul_div_cancel_left₀ _ hcne]
    have hp : ![cotSlope z 0, cotSlope z 1] = cotSlope z := by
      ext a; fin_cases a <;> rfl
    rw [hp, cotJoin_cotBase_cotSlope]
  · -- (7) Cocycle on triple overlaps
    intro ik jl mn z hz hw
    set ξ := cotCovector ik.2 (cotSlope z)
    set ξ' := cotTransform φ ik.1 jl.1 (cotBase z) ξ
    have hξ'l : ξ' jl.2 ≠ 0 := hz.2
    have hbase : cotBase (projCotPhi φ ik jl z) = φ ik.1 jl.1 (cotBase z) :=
      cotBase_cotJoin _ _
    have hcov : cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z)) = (ξ' jl.2)⁻¹ • ξ' := by
      rw [projCotPhi, cotSlope_cotJoin]
      exact cotCovector_div_eq jl.2 ξ' hξ'l
    have hw_base : φ ik.1 jl.1 (cotBase z) ∈ O jl.1 mn.1 := by
      simpa only [hbase] using hw.1
    have hbase_coc := hCoc ik.1 jl.1 mn.1 (cotBase z) hz.1 hw_base
    set ξ'' := cotTransform φ ik.1 mn.1 (cotBase z) ξ
    have htr : cotTransform φ jl.1 mn.1 (cotBase (projCotPhi φ ik jl z))
        (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) = (ξ' jl.2)⁻¹ • ξ'' := by
      rw [hbase, hcov, cotTransform_smul, cotTransform_cocycle hA' hz.1 hw_base ξ]
    have hξ''_ne : (ξ' jl.2)⁻¹ * ξ'' mn.2 ≠ 0 := by
      have hw2 := hw.2
      rw [htr] at hw2
      simpa only [Pi.smul_apply, smul_eq_mul] using hw2
    have hξ''n : ξ'' mn.2 ≠ 0 := right_ne_zero_of_mul hξ''_ne
    refine ⟨⟨hbase_coc.1, hξ''n⟩, ?_⟩
    have hcne : (ξ' jl.2)⁻¹ ≠ 0 := inv_ne_zero hξ'l
    change cotJoin (φ jl.1 mn.1 (cotBase (projCotPhi φ ik jl z)))
      ![cotTransform φ jl.1 mn.1 (cotBase (projCotPhi φ ik jl z))
          (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) (cotIdx1 mn.2) /
        cotTransform φ jl.1 mn.1 (cotBase (projCotPhi φ ik jl z))
          (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) mn.2,
        cotTransform φ jl.1 mn.1 (cotBase (projCotPhi φ ik jl z))
          (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) (cotIdx2 mn.2) /
        cotTransform φ jl.1 mn.1 (cotBase (projCotPhi φ ik jl z))
          (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) mn.2] =
      cotJoin (φ ik.1 mn.1 (cotBase z))
        ![ξ'' (cotIdx1 mn.2) / ξ'' mn.2, ξ'' (cotIdx2 mn.2) / ξ'' mn.2]
    rw [htr, hbase, hbase_coc.2]
    congr 1
    ext a
    fin_cases a
    · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hcne]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hcne]
  · -- (8) Hausdorff property (closed graph)
    intro ik jl z hz w hw ⟨s, hsO, hs_z, hφs_w⟩
    have hb_s : ∀ m, cotBase (s m) ∈ O ik.1 jl.1 := fun m => (hsO m).1
    have hb_z : Tendsto (fun m => cotBase (s m)) atTop (𝓝 (cotBase z)) :=
      (continuous_cotBase.tendsto z).comp hs_z
    have hb_w : Tendsto (fun m => φ ik.1 jl.1 (cotBase (s m))) atTop (𝓝 (cotBase w)) := by
      have h1 : Tendsto (fun m => cotBase (projCotPhi φ ik jl (s m))) atTop (𝓝 (cotBase w)) :=
        (continuous_cotBase.tendsto w).comp hφs_w
      exact h1.congr fun m => by rw [projCotPhi, cotBase_cotJoin]
    have hbase_eq : cotBase z ∈ O ik.1 jl.1 ∧ φ ik.1 jl.1 (cotBase z) = cotBase w :=
      hHaus ik.1 jl.1 (cotBase z) hz (cotBase w) hw ⟨fun m => cotBase (s m), hb_s, hb_z, hb_w⟩
    set ξ_lim := cotTransform φ ik.1 jl.1 (cotBase z) (cotCovector ik.2 (cotSlope z))
    have hξ_lim_ne : ξ_lim ≠ 0 :=
      cotTransform_ne_zero hA' hbase_eq.1 (cotCovector_ne_zero ik.2 (cotSlope z))
    have hξ_tend : Tendsto
        (fun m => cotTransform φ ik.1 jl.1 (cotBase (s m)) (cotCovector ik.2 (cotSlope (s m))))
        atTop (𝓝 ξ_lim) := by
      rw [tendsto_pi_nhds]
      intro a
      have hcont_at : ContinuousAt
          (fun z' => cotTransform φ ik.1 jl.1 (cotBase z') (cotCovector ik.2 (cotSlope z')) a) z :=
        (hDiff_ct ik jl a).continuousOn.continuousAt ((hS_open ik jl).mem_nhds hbase_eq.1)
      exact (hcont_at.tendsto).comp hs_z
    have hslope_tend : Tendsto
        (fun m => cotCovector jl.2 (cotSlope (projCotPhi φ ik jl (s m))))
        atTop (𝓝 (cotCovector jl.2 (cotSlope w))) :=
      ((continuous_cotCovector jl.2).comp continuous_cotSlope).continuousAt.tendsto.comp hφs_w
    have hprod_tend : Tendsto
        (fun m =>
          (cotTransform φ ik.1 jl.1 (cotBase (s m)) (cotCovector ik.2 (cotSlope (s m))) jl.2) •
            cotCovector jl.2 (cotSlope (projCotPhi φ ik jl (s m))))
        atTop (𝓝 ((ξ_lim jl.2) • cotCovector jl.2 (cotSlope w))) :=
      ((continuous_apply jl.2).tendsto ξ_lim |>.comp hξ_tend).smul hslope_tend
    have hterm_eq : ∀ m,
        (cotTransform φ ik.1 jl.1 (cotBase (s m)) (cotCovector ik.2 (cotSlope (s m))) jl.2) •
          cotCovector jl.2 (cotSlope (projCotPhi φ ik jl (s m))) =
        cotTransform φ ik.1 jl.1 (cotBase (s m)) (cotCovector ik.2 (cotSlope (s m))) := by
      intro m
      rw [projCotPhi, cotSlope_cotJoin]
      exact smul_cotCovector_eq jl.2 _ (hsO m).2
    simp_rw [hterm_eq] at hprod_tend
    have hlim_eq : ξ_lim = (ξ_lim jl.2) • cotCovector jl.2 (cotSlope w) :=
      tendsto_nhds_unique hξ_tend hprod_tend
    have hξ_lim_l : ξ_lim jl.2 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hlim_eq
      exact hξ_lim_ne hlim_eq
    refine ⟨⟨hbase_eq.1, hξ_lim_l⟩, ?_⟩
    have hslope_eq : ![ξ_lim (cotIdx1 jl.2) / ξ_lim jl.2, ξ_lim (cotIdx2 jl.2) / ξ_lim jl.2] =
        cotSlope w := by
      ext a
      fin_cases a
      · have h1 := congrFun hlim_eq (cotIdx1 jl.2)
        simp only [Pi.smul_apply, smul_eq_mul, cotCovector_idx1] at h1
        change ξ_lim (cotIdx1 jl.2) / ξ_lim jl.2 = cotSlope w 0
        rw [h1, mul_div_cancel_left₀ _ hξ_lim_l]
      · have h2 := congrFun hlim_eq (cotIdx2 jl.2)
        simp only [Pi.smul_apply, smul_eq_mul, cotCovector_idx2] at h2
        change ξ_lim (cotIdx2 jl.2) / ξ_lim jl.2 = cotSlope w 1
        rw [h2, mul_div_cancel_left₀ _ hξ_lim_l]
    change cotJoin (φ ik.1 jl.1 (cotBase z))
      ![ξ_lim (cotIdx1 jl.2) / ξ_lim jl.2, ξ_lim (cotIdx2 jl.2) / ξ_lim jl.2] = w
    rw [hbase_eq.2, hslope_eq, cotJoin_cotBase_cotSlope]

private lemma projCotAlpha_hasFDerivAt {ι : Type} (ik : ι × Fin 3) (z : Fin 5 → ℂ) :
    HasFDerivAt (projCotAlpha ik)
      ((ContinuousLinearMap.proj 3 : (Fin 5 → ℂ) →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj (Fin.castLE (by omega) (cotIdx1 ik.2)) : (Fin 5 → ℂ) →L[ℂ] ℂ) +
        (ContinuousLinearMap.proj 4 : (Fin 5 → ℂ) →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj (Fin.castLE (by omega) (cotIdx2 ik.2)) : (Fin 5 → ℂ) →L[ℂ] ℂ))
      z := by
  set p0 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  set p1 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  set p2 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 2
  set p3 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 3
  set p4 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 4
  have hp3 : HasFDerivAt (fun z' : Fin 5 → ℂ => z' 3) p3 z := p3.hasFDerivAt
  have hp4 : HasFDerivAt (fun z' : Fin 5 → ℂ => z' 4) p4 z := p4.hasFDerivAt
  rcases ik with ⟨i, k⟩
  fin_cases k
  · have h1 := ((hasFDerivAt_const p0 z).add (hp3.smul_const p1)).add (hp4.smul_const p2)
    change HasFDerivAt (projCotAlpha (i, 0)) (p3.smulRight p1 + p4.smulRight p2) z
    convert h1 using 1
    · funext z'; ext v; simp [projCotAlpha, cotCovector, cotSlope, p0, p1, p2]
    · simp
  · have h1 := ((hp3.smul_const p0).add (hasFDerivAt_const p1 z)).add (hp4.smul_const p2)
    change HasFDerivAt (projCotAlpha (i, 1)) (p3.smulRight p0 + p4.smulRight p2) z
    convert h1 using 1
    · funext z'; ext v; simp [projCotAlpha, cotCovector, cotSlope, p0, p1, p2]
    · simp
  · have h1 := ((hp3.smul_const p0).add (hp4.smul_const p1)).add (hasFDerivAt_const p2 z)
    change HasFDerivAt (projCotAlpha (i, 2)) (p3.smulRight p0 + p4.smulRight p1) z
    convert h1 using 1
    · funext z'; ext v; simp [projCotAlpha, cotCovector, cotSlope, p0, p1, p2]
    · simp

private lemma projCot_formDeriv {ι : Type} (ik : ι × Fin 3) (z v w : Fin 5 → ℂ) :
    formDeriv (projCotAlpha ik) z v w =
      (v 3 * w (Fin.castLE (by omega) (cotIdx1 ik.2)) -
        w 3 * v (Fin.castLE (by omega) (cotIdx1 ik.2))) +
      (v 4 * w (Fin.castLE (by omega) (cotIdx2 ik.2)) -
        w 4 * v (Fin.castLE (by omega) (cotIdx2 ik.2))) := by
  unfold formDeriv
  rw [(projCotAlpha_hasFDerivAt ik z).fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma projCot_isHoloContact {ι : Type} (hOsg : T_holo_osgood)
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) :
    IsHoloContact (projCotU U) (projCotO O φ) (projCotPhi φ) projCotAlpha (projCotC φ) := by
  have hA5 := projCot_isHoloAtlas hOsg hA
  rcases hA with ⟨hU, hO, hId, hDiff, hMaps, hInv, hCoc, hHaus⟩
  have hA' : IsHoloAtlas 3 U O φ := ⟨hU, hO, hId, hDiff, hMaps, hInv, hCoc, hHaus⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- (1a) projCotC differentiable on projCotO
    intro ik jl z hz
    have hS_open : IsOpen {z' : Fin 5 → ℂ | cotBase z' ∈ O ik.1 jl.1} :=
      (hO ik.1 jl.1).1.preimage continuous_cotBase
    have hD : DifferentiableOn ℂ
        (fun z' => cotTransform φ ik.1 jl.1 (cotBase z') (cotCovector ik.2 (cotSlope z')) jl.2)
        {z' : Fin 5 → ℂ | cotBase z' ∈ O ik.1 jl.1} :=
      differentiableOn_cotTransform_comp hOsg hA' hS_open (fun _ h => h)
        differentiable_cotBase.differentiableOn
        (fun z' _ => (differentiableAt_cotCovector ik.2 (differentiable_cotSlope z')).differentiableWithinAt)
        jl.2
    exact (hD.differentiableAt (hS_open.mem_nhds hz.1)).inv hz.2 |>.differentiableWithinAt
  · -- (1b) projCotC ik ik = 1
    intro ik z hz
    simp only [projCotC]
    rw [cotTransform_self hA' hz, cotCovector_self, inv_one]
  · -- (1c) projCotC cocycle
    intro ik jl mn z hz hw
    set ξ := cotCovector ik.2 (cotSlope z)
    set ξ' := cotTransform φ ik.1 jl.1 (cotBase z) ξ
    have hbase : cotBase (projCotPhi φ ik jl z) = φ ik.1 jl.1 (cotBase z) :=
      cotBase_cotJoin _ _
    have hcov : cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z)) = (ξ' jl.2)⁻¹ • ξ' := by
      rw [projCotPhi, cotSlope_cotJoin]
      exact cotCovector_div_eq jl.2 ξ' hz.2
    have hw_base : φ ik.1 jl.1 (cotBase z) ∈ O jl.1 mn.1 := by
      simpa only [hbase] using hw.1
    have htr : cotTransform φ jl.1 mn.1 (cotBase (projCotPhi φ ik jl z))
        (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) =
        (ξ' jl.2)⁻¹ • cotTransform φ ik.1 mn.1 (cotBase z) ξ := by
      rw [hbase, hcov, cotTransform_smul, cotTransform_cocycle hA' hz.1 hw_base ξ]
    change (cotTransform φ jl.1 mn.1 (cotBase (projCotPhi φ ik jl z))
        (cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z))) mn.2)⁻¹ * (ξ' jl.2)⁻¹ =
      (cotTransform φ ik.1 mn.1 (cotBase z) ξ mn.2)⁻¹
    rw [htr]
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv, inv_inv]
    have hne : ξ' jl.2 ≠ 0 := hz.2
    rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  · -- (2) projCotAlpha differentiable on projCotU
    intro ik z _
    exact (projCotAlpha_hasFDerivAt ik z).differentiableAt.differentiableWithinAt
  · -- (3) projCotAlpha nonzero
    intro ik z _ h0
    have hv := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] ℂ =>
      L (Pi.single (Fin.castLE (by omega) ik.2) 1)) h0
    rw [projCotAlpha_apply] at hv
    have hbase : cotBase (Pi.single (Fin.castLE (by omega) ik.2) 1 : Fin 5 → ℂ) =
        Pi.single ik.2 1 := by
      ext a
      rw [cotBase_clm_apply]
      simp [Pi.single_apply, Fin.ext_iff]
    rw [hbase] at hv
    simp [Pi.single_apply, cotCovector_self] at hv
  · -- (4) Nondegeneracy of dα on ker α
    intro ik z _ v hv hker
    have hv1 : v (Fin.castLE (by omega) (cotIdx1 ik.2)) = 0 := by
      have hw : projCotAlpha ik z ![0, 0, 0, 1, 0] = 0 := by
        rw [projCotAlpha_apply]; simp [cotBase, Fin.sum_univ_three]
      have hfd := hker ![0, 0, 0, 1, 0] hw
      rw [projCot_formDeriv] at hfd
      rcases ik with ⟨i, k⟩
      fin_cases k <;> (dsimp only at hfd ⊢; simp [cotIdx1, cotIdx2] at hfd ⊢; exact hfd)
    have hv2 : v (Fin.castLE (by omega) (cotIdx2 ik.2)) = 0 := by
      have hw : projCotAlpha ik z ![0, 0, 0, 0, 1] = 0 := by
        rw [projCotAlpha_apply]; simp [cotBase, Fin.sum_univ_three]
      have hfd := hker ![0, 0, 0, 0, 1] hw
      rw [projCot_formDeriv] at hfd
      rcases ik with ⟨i, k⟩
      fin_cases k <;> (dsimp only at hfd ⊢; simp [cotIdx1, cotIdx2] at hfd ⊢; exact hfd)
    have hv3 : v 3 = 0 := by
      let w : Fin 5 → ℂ :=
        Pi.single (Fin.castLE (by omega) (cotIdx1 ik.2)) 1 -
          (z 3) • Pi.single (Fin.castLE (by omega) ik.2) 1
      have hw : projCotAlpha ik z w = 0 := by
        rw [projCotAlpha_apply]
        rcases ik with ⟨i, k⟩
        fin_cases k <;> (dsimp only [w]; simp [cotBase, cotCovector, cotSlope, cotIdx1, Fin.sum_univ_three])
      have hfd := hker w hw
      rw [projCot_formDeriv] at hfd
      rcases ik with ⟨i, k⟩
      fin_cases k <;> (dsimp only [w] at hfd; simp [cotIdx1, cotIdx2] at hfd; exact hfd)
    have hv4 : v 4 = 0 := by
      let w : Fin 5 → ℂ :=
        Pi.single (Fin.castLE (by omega) (cotIdx2 ik.2)) 1 -
          (z 4) • Pi.single (Fin.castLE (by omega) ik.2) 1
      have hw : projCotAlpha ik z w = 0 := by
        rw [projCotAlpha_apply]
        rcases ik with ⟨i, k⟩
        fin_cases k <;> (dsimp only [w]; simp [cotBase, cotCovector, cotSlope, cotIdx2, Fin.sum_univ_three])
      have hfd := hker w hw
      rw [projCot_formDeriv] at hfd
      rcases ik with ⟨i, k⟩
      fin_cases k <;> (dsimp only [w] at hfd; simp [cotIdx1, cotIdx2] at hfd; exact hfd)
    rw [projCotAlpha_apply] at hv
    rcases ik with ⟨i, k⟩
    fin_cases k
    · have hv1' : v 1 = 0 := hv1
      have hv2' : v 2 = 0 := hv2
      simp only [cotCovector, cotSlope, cotBase, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      have hv0 : v 0 = 0 := by rw [hv1', hv2'] at hv; simpa using hv
      ext a; fin_cases a <;> assumption
    · have hv1' : v 0 = 0 := hv1
      have hv2' : v 2 = 0 := hv2
      simp only [cotCovector, cotSlope, cotBase, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      have hv0 : v 1 = 0 := by rw [hv1', hv2'] at hv; simpa using hv
      ext a; fin_cases a <;> assumption
    · have hv1' : v 0 = 0 := hv1
      have hv2' : v 1 = 0 := hv2
      simp only [cotCovector, cotSlope, cotBase, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      have hv0 : v 2 = 0 := by rw [hv1', hv2'] at hv; simpa using hv
      ext a; fin_cases a <;> assumption
  · -- (5) Pullback law (projCotPhi)^* projCotAlpha = projCotC * projCotAlpha
    intro ik jl z hz v
    set ξ := cotCovector ik.2 (cotSlope z)
    set ξ' := cotTransform φ ik.1 jl.1 (cotBase z) ξ
    have hDphi : DifferentiableAt ℂ (projCotPhi φ ik jl) z :=
      (hA5.2.2.2.1 ik jl).differentiableAt ((hA5.2.1 ik jl).1.mem_nhds hz)
    have hDφ3 : DifferentiableAt ℂ (φ ik.1 jl.1) (cotBaseCLM z) := by
      rw [cotBaseCLM_apply]
      exact (hDiff ik.1 jl.1).differentiableAt ((hO ik.1 jl.1).1.mem_nhds hz.1)
    have hcomp_base : (fun z' => cotBaseCLM (projCotPhi φ ik jl z')) =
        (fun z' => φ ik.1 jl.1 (cotBaseCLM z')) := by
      funext z'
      rw [cotBaseCLM_apply, cotBaseCLM_apply, projCotPhi, cotBase_cotJoin]
    have hbase_deriv : cotBase (fderiv ℂ (projCotPhi φ ik jl) z v) =
        fderiv ℂ (φ ik.1 jl.1) (cotBase z) (cotBase v) := by
      have hL : HasFDerivAt (fun z' => cotBaseCLM (projCotPhi φ ik jl z'))
          (cotBaseCLM.comp (fderiv ℂ (projCotPhi φ ik jl) z)) z :=
        cotBaseCLM.hasFDerivAt.comp z hDphi.hasFDerivAt
      have hR : HasFDerivAt (fun z' => φ ik.1 jl.1 (cotBaseCLM z'))
          ((fderiv ℂ (φ ik.1 jl.1) (cotBaseCLM z)).comp cotBaseCLM) z :=
        hDφ3.hasFDerivAt.comp z cotBaseCLM.hasFDerivAt
      rw [hcomp_base] at hL
      have heq := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) (hL.unique hR)
      simpa only [ContinuousLinearMap.comp_apply, cotBaseCLM_apply] using heq
    have hcov : cotCovector jl.2 (cotSlope (projCotPhi φ ik jl z)) = (ξ' jl.2)⁻¹ • ξ' := by
      rw [projCotPhi, cotSlope_cotJoin]
      exact cotCovector_div_eq jl.2 ξ' hz.2
    rw [projCotAlpha_apply, projCotAlpha_apply, hbase_deriv, hcov]
    simp only [Pi.smul_apply, smul_eq_mul, projCotC]
    calc
      ∑ a : Fin 3, (ξ' jl.2)⁻¹ * ξ' a * fderiv ℂ (φ ik.1 jl.1) (cotBase z) (cotBase v) a
          = (ξ' jl.2)⁻¹ *
              ∑ a : Fin 3, ξ' a * fderiv ℂ (φ ik.1 jl.1) (cotBase z) (cotBase v) a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = (ξ' jl.2)⁻¹ * ∑ b : Fin 3, ξ b * cotBase v b := by
            rw [cotTransform_pair hA' hz.1 ξ (cotBase v)]

/-! ### Part 6: Atlas holomorphy & equivalence helpers for Clause (2) -/

private lemma atlasSame_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) : AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]
    exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]
    exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private lemma atlasCoord_eq_of_atlasSame {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hpj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ q j = atlasCoord φ p j := by
  have hqp := atlasSame_symm hA hpq
  have hcoc := hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 hqp.1 (by rwa [hqp.2])
  exact ⟨hcoc.1, by simpa only [atlasCoord, hqp.2] using hcoc.2.symm⟩

private lemma isAtlasHolAt_of_atlasInChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {g : E → ι × (Fin n → ℂ)} {y : E} {j₀ j : ι}
    (hhol : IsAtlasHolAt O φ g y j₀) (hin : AtlasInChart O (g y) j) :
    IsAtlasHolAt O φ g y j ∧
      (fun y' => atlasCoord φ (g y') j) =ᶠ[𝓝 y] (fun y' => φ j₀ j (atlasCoord φ (g y') j₀)) := by
  rcases hA with ⟨_, hO, _, hDiff, hMaps, hInv, hCoc, _⟩
  have hgy0 : (g y).2 ∈ O (g y).1 j₀ := hhol.1.self_of_nhds
  have h0j : atlasCoord φ (g y) j₀ ∈ O j₀ j := by
    have h1 : φ (g y).1 j₀ (g y).2 ∈ O j₀ (g y).1 := hMaps (g y).1 j₀ hgy0
    have h2 : φ j₀ (g y).1 (φ (g y).1 j₀ (g y).2) ∈ O (g y).1 j := by
      rw [hInv (g y).1 j₀ (g y).2 hgy0]
      exact hin
    exact (hCoc j₀ (g y).1 j (φ (g y).1 j₀ (g y).2) h1 h2).1
  have hpre : (fun y' => atlasCoord φ (g y') j₀) ⁻¹' O j₀ j ∈ 𝓝 y :=
    hhol.2.continuousAt.preimage_mem_nhds ((hO j₀ j).1.mem_nhds h0j)
  have hev_both : ∀ᶠ y' in 𝓝 y,
      AtlasInChart O (g y') j ∧ atlasCoord φ (g y') j = φ j₀ j (atlasCoord φ (g y') j₀) := by
    filter_upwards [hhol.1, hpre] with y' hy0 hy0j
    have hcoc := hCoc (g y').1 j₀ j (g y').2 hy0 hy0j
    exact ⟨hcoc.1, hcoc.2.symm⟩
  have hev_in : ∀ᶠ y' in 𝓝 y, AtlasInChart O (g y') j := hev_both.mono fun _ h => h.1
  have hev_eq : (fun y' => atlasCoord φ (g y') j) =ᶠ[𝓝 y]
      (fun y' => φ j₀ j (atlasCoord φ (g y') j₀)) := hev_both.mono fun _ h => h.2
  have hDcomp : DifferentiableAt ℂ (fun y' => φ j₀ j (atlasCoord φ (g y') j₀)) y :=
    (((hDiff j₀ j).differentiableAt ((hO j₀ j).1.mem_nhds h0j)).hasFDerivAt.comp y
      hhol.2.hasFDerivAt).differentiableAt
  exact ⟨⟨hev_in, (hev_eq.differentiableAt_iff).mpr hDcomp⟩, hev_eq⟩

private lemma lineBundle_ne_zero {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {c : ι → ι → (Fin n → ℂ) → ℂ}
    (hA : IsHoloAtlas n U O φ) (hL : IsHoloLineBundle U O φ c)
    {i j : ι} {y : Fin n → ℂ} (hy : y ∈ O i j) :
    c i j y ≠ 0 := by
  have h1 := hL.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [hL.2.1 i y ((hA.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)

/-! ### Part 7: Clause (2) — Unique annihilator covector, transformation laws, holomorphy, and Levi pairing -/

private lemma annihilatorCovector_spec {ι κ : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)}
    (hC5 : IsHoloContact U O φ α c)
    (hSub : IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ)
    {i : ι} {y : Fin 5 → ℂ} {j : κ}
    (hy : y ∈ V i) (hj : AtlasInChart O3 (ρ (i, y)) j) :
    let ξ := annihilatorCovector α φ3 ρ i y j
    ξ ≠ 0 ∧ IsAnnihilatorCovector α φ3 ρ i y j ξ ∧
    ∀ ξ' : Fin 3 → ℂ, IsAnnihilatorCovector α φ3 ρ i y j ξ' → ξ' = ξ := by
  rcases hSub with ⟨hV, _, _, hSurj, hKer⟩
  set L := fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j) y
  have hLsurj : Function.Surjective L := hSurj i y j hy hj
  have hR : ∀ m : Fin 3, ∃ r : Fin 5 → ℂ, L r = Pi.single m 1 :=
    fun m => hLsurj (Pi.single m 1)
  choose R hR_eq using hR
  let ξ₀ : Fin 3 → ℂ := fun m => α i y (R m)
  have hξ₀ : IsAnnihilatorCovector α φ3 ρ i y j ξ₀ := by
    intro v
    let w : Fin 5 → ℂ := v - ∑ m : Fin 3, (L v m) • R m
    have hLw : L w = 0 := by
      simp only [w, map_sub, map_sum, map_smul, hR_eq]
      have hexp : ∑ m : Fin 3, (L v m) • (Pi.single m 1 : Fin 3 → ℂ) = L v := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp, sub_self]
    have hαw : α i y w = 0 := hKer i y j hy hj w hLw
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at hαw
    rw [hαw]
    refine Finset.sum_congr rfl fun m _ => by ring
  have huniq : ∀ ξ' : Fin 3 → ℂ, IsAnnihilatorCovector α φ3 ρ i y j ξ' → ξ' = ξ₀ := by
    intro ξ' hξ'
    ext m
    have hm := hξ' (R m)
    change (∑ k : Fin 3, ξ' k * L (R m) k) = α i y (R m) at hm
    rw [hR_eq m] at hm
    simpa [ξ₀, Pi.single_apply] using hm
  have hex : ∃ ξ : Fin 3 → ℂ, IsAnnihilatorCovector α φ3 ρ i y j ξ := ⟨ξ₀, hξ₀⟩
  have hval : annihilatorCovector α φ3 ρ i y j = ξ₀ := by
    unfold annihilatorCovector
    simp only [hex, ↓reduceDIte]
    exact huniq _ hex.choose_spec
  have hne : ξ₀ ≠ 0 := by
    intro h0
    apply hC5.2.2.1 i y ((hV i).2 hy)
    ext v
    have hv := hξ₀ v
    rw [h0] at hv
    simpa using hv.symm
  rw [hval]
  exact ⟨hne, hξ₀, huniq⟩

private lemma annihilatorCovector_target_change {ι κ : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)}
    (hC5 : IsHoloContact U O φ α c) (hA3 : IsHoloAtlas 3 U3 O3 φ3)
    (hSub : IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ)
    {i : ι} {y : Fin 5 → ℂ} {j₁ j₂ : κ}
    (hy : y ∈ V i) (hj₁ : AtlasInChart O3 (ρ (i, y)) j₁) (hj₂ : AtlasInChart O3 (ρ (i, y)) j₂) :
    annihilatorCovector α φ3 ρ i y j₂ =
      cotTransform φ3 j₁ j₂ (atlasCoord φ3 (ρ (i, y)) j₁)
        (annihilatorCovector α φ3 ρ i y j₁) := by
  have ⟨j₀, hj₀⟩ := hSub.2.2.1.2 (i, y) hy
  have hhol₁ := (isAtlasHolAt_of_atlasInChart hA3 hj₀ hj₁).1
  have ⟨_, hev⟩ := isAtlasHolAt_of_atlasInChart hA3 hhol₁ hj₂
  have hy3 : atlasCoord φ3 (ρ (i, y)) j₁ ∈ O3 j₁ j₂ := by
    have h1 := hA3.2.2.2.2.1 (ρ (i, y)).1 j₁ hj₁
    have h2 : φ3 j₁ (ρ (i, y)).1 (φ3 (ρ (i, y)).1 j₁ (ρ (i, y)).2) ∈ O3 (ρ (i, y)).1 j₂ := by
      rw [hA3.2.2.2.2.2.1 (ρ (i, y)).1 j₁ (ρ (i, y)).2 hj₁]
      exact hj₂
    exact (hA3.2.2.2.2.2.2.1 j₁ (ρ (i, y)).1 j₂ _ h1 h2).1
  have hDφ : DifferentiableAt ℂ (φ3 j₁ j₂) (atlasCoord φ3 (ρ (i, y)) j₁) :=
    (hA3.2.2.2.1 j₁ j₂).differentiableAt ((hA3.2.1 j₁ j₂).1.mem_nhds hy3)
  have hchain : ∀ v,
      fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₂) y v =
        fderiv ℂ (φ3 j₁ j₂) (atlasCoord φ3 (ρ (i, y)) j₁)
          (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₁) y v) := by
    intro v
    rw [hev.fderiv_eq]
    have h1 : fderiv ℂ (fun y' => φ3 j₁ j₂ (atlasCoord φ3 (ρ (i, y')) j₁)) y =
        (fderiv ℂ (φ3 j₁ j₂) (atlasCoord φ3 (ρ (i, y)) j₁)).comp
          (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₁) y) :=
      (hDφ.hasFDerivAt.comp y hhol₁.2.hasFDerivAt).fderiv
    exact congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) h1
  have hspec₁ := annihilatorCovector_spec hC5 hSub hy hj₁
  have hspec₂ := annihilatorCovector_spec hC5 hSub hy hj₂
  have his : IsAnnihilatorCovector α φ3 ρ i y j₂
      (cotTransform φ3 j₁ j₂ (atlasCoord φ3 (ρ (i, y)) j₁)
        (annihilatorCovector α φ3 ρ i y j₁)) := by
    intro v
    rw [hchain v, cotTransform_pair hA3 hy3]
    exact hspec₁.2.1 v
  exact (hspec₂.2.2 _ his).symm

private lemma annihilatorCovector_source_change {ι κ : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)}
    (hA5 : IsHoloAtlas 5 U O φ) (hC5 : IsHoloContact U O φ α c) (hA3 : IsHoloAtlas 3 U3 O3 φ3)
    (hSub : IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ)
    {i₁ i₂ : ι} {y₁ y₂ : Fin 5 → ℂ} {j : κ}
    (hy₁ : y₁ ∈ V i₁) (hy₂ : y₂ ∈ V i₂) (hsame : AtlasSame O φ (i₁, y₁) (i₂, y₂))
    (hj₁ : AtlasInChart O3 (ρ (i₁, y₁)) j) :
    AtlasInChart O3 (ρ (i₂, y₂)) j ∧
      annihilatorCovector α φ3 ρ i₂ y₂ j =
        c i₁ i₂ y₁ • annihilatorCovector α φ3 ρ i₁ y₁ j := by
  have hρsame : AtlasSame O3 φ3 (ρ (i₁, y₁)) (ρ (i₂, y₂)) :=
    hSub.2.2.1.1 (i₁, y₁) (i₂, y₂) hy₁ hy₂ hsame
  have hj₂ : AtlasInChart O3 (ρ (i₂, y₂)) j := (atlasCoord_eq_of_atlasSame hA3 hρsame hj₁).1
  refine ⟨hj₂, ?_⟩
  have ⟨j₀, hj₀⟩ := hSub.2.2.1.2 (i₂, y₂) hy₂
  have hhol₂ := (isAtlasHolAt_of_atlasInChart hA3 hj₀ hj₂).1
  have hDφ : DifferentiableAt ℂ (φ i₁ i₂) y₁ :=
    (hA5.2.2.2.1 i₁ i₂).differentiableAt ((hA5.2.1 i₁ i₂).1.mem_nhds hsame.1)
  have hpreV₂ : (φ i₁ i₂) ⁻¹' V i₂ ∈ 𝓝 y₁ :=
    hDφ.continuousAt.preimage_mem_nhds ((hSub.1 i₂).1.mem_nhds (by rwa [hsame.2]))
  have hpreIn : (fun y' => ρ (i₂, φ i₁ i₂ y')) ⁻¹' {q | AtlasInChart O3 q j} ∈ 𝓝 y₁ := by
    have h1 := hhol₂.1
    rw [← hsame.2] at h1
    exact hDφ.continuousAt.tendsto.eventually h1
  have hev : (fun y' => atlasCoord φ3 (ρ (i₁, y')) j) =ᶠ[𝓝 y₁]
      (fun y' => atlasCoord φ3 (ρ (i₂, φ i₁ i₂ y')) j) := by
    filter_upwards [(hSub.1 i₁).1.mem_nhds hy₁, (hA5.2.1 i₁ i₂).1.mem_nhds hsame.1,
      hpreV₂, hpreIn] with y' hy'1 hy'O hy'2 hy'in
    have hs' : AtlasSame O φ (i₁, y') (i₂, φ i₁ i₂ y') := ⟨hy'O, rfl⟩
    have hρ' := hSub.2.2.1.1 (i₁, y') (i₂, φ i₁ i₂ y') hy'1 hy'2 hs'
    exact (atlasCoord_eq_of_atlasSame hA3 (atlasSame_symm hA3 hρ') hy'in).2
  have hchain : ∀ v,
      fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i₁, y')) j) y₁ v =
        fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i₂, y')) j) y₂ (fderiv ℂ (φ i₁ i₂) y₁ v) := by
    intro v
    rw [hev.fderiv_eq]
    have hD2 : DifferentiableAt ℂ (fun y' => atlasCoord φ3 (ρ (i₂, y')) j) (φ i₁ i₂ y₁) := by
      rw [hsame.2]
      exact hhol₂.2
    have h1 : fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i₂, φ i₁ i₂ y')) j) y₁ =
        (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i₂, y')) j) (φ i₁ i₂ y₁)).comp
          (fderiv ℂ (φ i₁ i₂) y₁) :=
      (hD2.hasFDerivAt.comp y₁ hDφ.hasFDerivAt).fderiv
    have h2 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) h1
    simpa only [ContinuousLinearMap.comp_apply, hsame.2] using h2
  have hcne : c i₁ i₂ y₁ ≠ 0 := lineBundle_ne_zero hA5 hC5.1 hsame.1
  have hspec₁ := annihilatorCovector_spec hC5 hSub hy₁ hj₁
  have hspec₂ := annihilatorCovector_spec hC5 hSub hy₂ hj₂
  have his : IsAnnihilatorCovector α φ3 ρ i₁ y₁ j
      ((c i₁ i₂ y₁)⁻¹ • annihilatorCovector α φ3 ρ i₂ y₂ j) := by
    intro v
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ m : Fin 3, (c i₁ i₂ y₁)⁻¹ * annihilatorCovector α φ3 ρ i₂ y₂ j m *
            fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i₁, y')) j) y₁ v m
          = (c i₁ i₂ y₁)⁻¹ * ∑ m : Fin 3, annihilatorCovector α φ3 ρ i₂ y₂ j m *
              fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i₂, y')) j) y₂ (fderiv ℂ (φ i₁ i₂) y₁ v) m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [hchain v]; ring
      _ = (c i₁ i₂ y₁)⁻¹ * α i₂ y₂ (fderiv ℂ (φ i₁ i₂) y₁ v) := by
            rw [hspec₂.2.1 (fderiv ℂ (φ i₁ i₂) y₁ v)]
      _ = (c i₁ i₂ y₁)⁻¹ * (c i₁ i₂ y₁ * α i₁ y₁ v) := by
            have hpb := hC5.2.2.2.2 i₁ i₂ y₁ hsame.1 v
            rw [hsame.2] at hpb
            rw [hpb]
      _ = α i₁ y₁ v := by rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
  have heq := hspec₁.2.2 _ his
  calc
    annihilatorCovector α φ3 ρ i₂ y₂ j
        = c i₁ i₂ y₁ • ((c i₁ i₂ y₁)⁻¹ • annihilatorCovector α φ3 ρ i₂ y₂ j) := by
          rw [smul_smul, mul_inv_cancel₀ hcne, one_smul]
    _ = c i₁ i₂ y₁ • annihilatorCovector α φ3 ρ i₁ y₁ j := by rw [heq]

private lemma annihilatorMap_chart_iff {ι κ : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)}
    (hC5 : IsHoloContact U O φ α c) (hA3 : IsHoloAtlas 3 U3 O3 φ3)
    (hSub : IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ)
    {i : ι} {y : Fin 5 → ℂ} (hy : y ∈ V i) (jl : κ × Fin 3) :
    AtlasInChart (projCotO O3 φ3) (annihilatorMap α φ3 ρ (i, y)) jl ↔
      (AtlasInChart O3 (ρ (i, y)) jl.1 ∧ annihilatorCovector α φ3 ρ i y jl.1 jl.2 ≠ 0) := by
  set j₀ := (ρ (i, y)).1
  set ξ₀ := annihilatorCovector α φ3 ρ i y j₀
  set l₀ := firstNonzeroFin3 ξ₀
  have hj₀ : AtlasInChart O3 (ρ (i, y)) j₀ := by
    change (ρ (i, y)).2 ∈ O3 j₀ j₀
    rw [(hA3.2.2.1 j₀).1]
    exact hSub.2.1 i y hy
  have hξ₀_ne : ξ₀ ≠ 0 := (annihilatorCovector_spec hC5 hSub hy hj₀).1
  have hξ₀_l₀ : ξ₀ l₀ ≠ 0 := firstNonzeroFin3_ne_zero hξ₀_ne
  have hcov₀ : cotCovector l₀ (cotSlope (annihilatorMap α φ3 ρ (i, y)).2) = (ξ₀ l₀)⁻¹ • ξ₀ := by
    simp only [annihilatorMap, cotSlope_cotJoin]
    exact cotCovector_div_eq l₀ ξ₀ hξ₀_l₀
  have hbase₀ : cotBase (annihilatorMap α φ3 ρ (i, y)).2 = (ρ (i, y)).2 := by
    simp only [annihilatorMap, cotBase_cotJoin]
  constructor
  · intro hin
    have h1 : AtlasInChart O3 (ρ (i, y)) jl.1 := by
      have hh := hin.1
      change cotBase (annihilatorMap α φ3 ρ (i, y)).2 ∈ O3 j₀ jl.1 at hh
      rwa [hbase₀] at hh
    have htr := annihilatorCovector_target_change hC5 hA3 hSub hy hj₀ h1
    have hcoord₀ : atlasCoord φ3 (ρ (i, y)) j₀ = (ρ (i, y)).2 :=
      (hA3.2.2.1 j₀).2 (ρ (i, y)).2 (hSub.2.1 i y hy)
    rw [hcoord₀] at htr
    have h2 := hin.2
    change cotTransform φ3 j₀ jl.1 (cotBase (annihilatorMap α φ3 ρ (i, y)).2)
      (cotCovector l₀ (cotSlope (annihilatorMap α φ3 ρ (i, y)).2)) jl.2 ≠ 0 at h2
    rw [hbase₀, hcov₀, cotTransform_smul, ← htr] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    exact ⟨h1, right_ne_zero_of_mul h2⟩
  · rintro ⟨h1, h2⟩
    have htr := annihilatorCovector_target_change hC5 hA3 hSub hy hj₀ h1
    have hcoord₀ : atlasCoord φ3 (ρ (i, y)) j₀ = (ρ (i, y)).2 :=
      (hA3.2.2.1 j₀).2 (ρ (i, y)).2 (hSub.2.1 i y hy)
    rw [hcoord₀] at htr
    refine ⟨?_, ?_⟩
    · change cotBase (annihilatorMap α φ3 ρ (i, y)).2 ∈ O3 j₀ jl.1
      rw [hbase₀]; exact h1
    · change cotTransform φ3 j₀ jl.1 (cotBase (annihilatorMap α φ3 ρ (i, y)).2)
        (cotCovector l₀ (cotSlope (annihilatorMap α φ3 ρ (i, y)).2)) jl.2 ≠ 0
      rw [hbase₀, hcov₀, cotTransform_smul, ← htr]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hξ₀_l₀) h2

private lemma annihilatorMap_atlasCoord {ι κ : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)}
    (hC5 : IsHoloContact U O φ α c) (hA3 : IsHoloAtlas 3 U3 O3 φ3)
    (hSub : IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ)
    {i : ι} {y : Fin 5 → ℂ} (hy : y ∈ V i) {jl : κ × Fin 3}
    (hin : AtlasInChart O3 (ρ (i, y)) jl.1) :
    let ξ := annihilatorCovector α φ3 ρ i y jl.1
    atlasCoord (projCotPhi φ3) (annihilatorMap α φ3 ρ (i, y)) jl =
      cotJoin (atlasCoord φ3 (ρ (i, y)) jl.1)
        ![ξ (cotIdx1 jl.2) / ξ jl.2, ξ (cotIdx2 jl.2) / ξ jl.2] := by
  set j₀ := (ρ (i, y)).1
  set ξ₀ := annihilatorCovector α φ3 ρ i y j₀
  set l₀ := firstNonzeroFin3 ξ₀
  have hj₀ : AtlasInChart O3 (ρ (i, y)) j₀ := by
    change (ρ (i, y)).2 ∈ O3 j₀ j₀
    rw [(hA3.2.2.1 j₀).1]
    exact hSub.2.1 i y hy
  have hξ₀_ne : ξ₀ ≠ 0 := (annihilatorCovector_spec hC5 hSub hy hj₀).1
  have hξ₀_l₀ : ξ₀ l₀ ≠ 0 := firstNonzeroFin3_ne_zero hξ₀_ne
  have hcov₀ : cotCovector l₀ (cotSlope (annihilatorMap α φ3 ρ (i, y)).2) = (ξ₀ l₀)⁻¹ • ξ₀ := by
    simp only [annihilatorMap, cotSlope_cotJoin]
    exact cotCovector_div_eq l₀ ξ₀ hξ₀_l₀
  have hbase₀ : cotBase (annihilatorMap α φ3 ρ (i, y)).2 = (ρ (i, y)).2 := by
    simp only [annihilatorMap, cotBase_cotJoin]
  have htr := annihilatorCovector_target_change hC5 hA3 hSub hy hj₀ hin
  have hcoord₀ : atlasCoord φ3 (ρ (i, y)) j₀ = (ρ (i, y)).2 :=
    (hA3.2.2.1 j₀).2 (ρ (i, y)).2 (hSub.2.1 i y hy)
  rw [hcoord₀] at htr
  have htr' : cotTransform φ3 (annihilatorMap α φ3 ρ (i, y)).1.1 jl.1
      (cotBase (annihilatorMap α φ3 ρ (i, y)).2)
      (cotCovector (annihilatorMap α φ3 ρ (i, y)).1.2
        (cotSlope (annihilatorMap α φ3 ρ (i, y)).2)) =
      (ξ₀ l₀)⁻¹ • annihilatorCovector α φ3 ρ i y jl.1 := by
    change cotTransform φ3 j₀ jl.1 (cotBase (annihilatorMap α φ3 ρ (i, y)).2)
      (cotCovector l₀ (cotSlope (annihilatorMap α φ3 ρ (i, y)).2)) = _
    rw [hbase₀, hcov₀, cotTransform_smul, ← htr]
  change cotJoin (φ3 j₀ jl.1 (cotBase (annihilatorMap α φ3 ρ (i, y)).2))
    ![cotTransform φ3 (annihilatorMap α φ3 ρ (i, y)).1.1 jl.1
        (cotBase (annihilatorMap α φ3 ρ (i, y)).2)
        (cotCovector (annihilatorMap α φ3 ρ (i, y)).1.2
          (cotSlope (annihilatorMap α φ3 ρ (i, y)).2)) (cotIdx1 jl.2) /
      cotTransform φ3 (annihilatorMap α φ3 ρ (i, y)).1.1 jl.1
        (cotBase (annihilatorMap α φ3 ρ (i, y)).2)
        (cotCovector (annihilatorMap α φ3 ρ (i, y)).1.2
          (cotSlope (annihilatorMap α φ3 ρ (i, y)).2)) jl.2,
      cotTransform φ3 (annihilatorMap α φ3 ρ (i, y)).1.1 jl.1
        (cotBase (annihilatorMap α φ3 ρ (i, y)).2)
        (cotCovector (annihilatorMap α φ3 ρ (i, y)).1.2
          (cotSlope (annihilatorMap α φ3 ρ (i, y)).2)) (cotIdx2 jl.2) /
      cotTransform φ3 (annihilatorMap α φ3 ρ (i, y)).1.1 jl.1
        (cotBase (annihilatorMap α φ3 ρ (i, y)).2)
        (cotCovector (annihilatorMap α φ3 ρ (i, y)).1.2
          (cotSlope (annihilatorMap α φ3 ρ (i, y)).2)) jl.2] = _
  rw [htr', hbase₀]
  have hcne : (ξ₀ l₀)⁻¹ ≠ 0 := inv_ne_zero hξ₀_l₀
  congr 1
  ext a
  fin_cases a
  · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hcne]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hcne]

private lemma annihilatorCovector_differentiableAt {ι κ : Type} (hOsg : T_holo_osgood)
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)}
    (hC5 : IsHoloContact U O φ α c) (hA3 : IsHoloAtlas 3 U3 O3 φ3)
    (hSub : IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ)
    {i : ι} {y : Fin 5 → ℂ} {j : κ}
    (hy : y ∈ V i) (hj : AtlasInChart O3 (ρ (i, y)) j) :
    DifferentiableAt ℂ (fun y' => annihilatorCovector α φ3 ρ i y' j) y := by
  set S : Set (Fin 5 → ℂ) := {y' | y' ∈ V i ∧ AtlasInChart O3 (ρ (i, y')) j}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y' ⟨hy'V, hy'j⟩
    have ⟨j₀, hj₀⟩ := hSub.2.2.1.2 (i, y') hy'V
    have hhol := (isAtlasHolAt_of_atlasInChart hA3 hj₀ hy'j).1
    filter_upwards [(hSub.1 i).1.mem_nhds hy'V, hhol.1] with y'' h1 h2
    exact ⟨h1, h2⟩
  set F : (Fin 5 → ℂ) → (Fin 3 → ℂ) := fun y' => atlasCoord φ3 (ρ (i, y')) j
  have hDF : DifferentiableOn ℂ F S := by
    intro y' ⟨hy'V, hy'j⟩
    have ⟨j₀, hj₀⟩ := hSub.2.2.1.2 (i, y') hy'V
    exact (isAtlasHolAt_of_atlasInChart hA3 hj₀ hy'j).1.2.differentiableWithinAt
  have hR : ∀ m : Fin 3, ∃ r : Fin 5 → ℂ, fderiv ℂ F y r = Pi.single m 1 :=
    fun m => hSub.2.2.2.1 i y j hy hj (Pi.single m 1)
  choose R hR_eq using hR
  let M : (Fin 5 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
    fun y' m k => fderiv ℂ F y' (R m) k
  let b : (Fin 5 → ℂ) → (Fin 3 → ℂ) := fun y' m => α i y' (R m)
  have hDM : ∀ m k, DifferentiableAt ℂ (fun y' => M y' m k) y := by
    intro m k
    have hFk : DifferentiableOn ℂ (fun y' => F y' k) S := fun y' hy' =>
      ((differentiableAt_pi.mp (hDF.differentiableAt (hS_open.mem_nhds hy'))) k).differentiableWithinAt
    have hder : DifferentiableAt ℂ (fun y' => fderiv ℂ (fun u => F u k) y' (R m)) y :=
      (differentiableOn_fderiv_apply hOsg hS_open hFk (R m)).differentiableAt
        (hS_open.mem_nhds ⟨hy, hj⟩)
    have hev : (fun y' => M y' m k) =ᶠ[𝓝 y] (fun y' => fderiv ℂ (fun u => F u k) y' (R m)) := by
      filter_upwards [hS_open.mem_nhds ⟨hy, hj⟩] with y' hy'
      exact (fderiv_coord_apply (hDF.differentiableAt (hS_open.mem_nhds hy')) k (R m)).symm
    exact (hev.differentiableAt_iff).mpr hder
  have hDb : ∀ m, DifferentiableAt ℂ (fun y' => b y' m) y := by
    intro m
    have hDα : DifferentiableAt ℂ (α i) y :=
      (hC5.2.1 i).differentiableAt (Filter.mem_of_superset ((hSub.1 i).1.mem_nhds hy) (hSub.1 i).2)
    exact ((ContinuousLinearMap.apply ℂ ℂ (R m)).hasFDerivAt.comp y hDα.hasFDerivAt).differentiableAt
  have hMy : M y = 1 := by
    ext m k
    simp [M, hR_eq m, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hdet_y : det3 (M y) = 1 := by rw [hMy, det3_one]
  have hDdet : DifferentiableAt ℂ (fun y' => det3 (M y')) y := differentiableAt_det3 hDM
  have hdet_ne : ∀ᶠ y' in 𝓝 y, det3 (M y') ≠ 0 := by
    have hopen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    exact hDdet.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by rw [hdet_y]; exact one_ne_zero))
  have hev_ξ : (fun y' => annihilatorCovector α φ3 ρ i y' j) =ᶠ[𝓝 y]
      (fun y' => (det3 (M y'))⁻¹ • (adj3 (M y')).mulVec (b y')) := by
    filter_upwards [hS_open.mem_nhds ⟨hy, hj⟩, hdet_ne] with y' ⟨hy'V, hy'j⟩ hne
    have hmul : (M y').mulVec (annihilatorCovector α φ3 ρ i y' j) = b y' := by
      ext m
      have hspec := (annihilatorCovector_spec hC5 hSub hy'V hy'j).2.1 (R m)
      simp only [Matrix.mulVec, dotProduct, M, b]
      rw [← hspec]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h1 := congrArg (adj3 (M y')).mulVec hmul
    rw [adj3_mulVec_mulVec] at h1
    calc
      annihilatorCovector α φ3 ρ i y' j
          = (det3 (M y'))⁻¹ • (det3 (M y') • annihilatorCovector α φ3 ρ i y' j) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (det3 (M y'))⁻¹ • (adj3 (M y')).mulVec (b y') := by rw [h1]
  rw [hev_ξ.differentiableAt_iff]
  rw [differentiableAt_pi]
  intro a
  have hinv : DifferentiableAt ℂ (fun y' => (det3 (M y'))⁻¹) y :=
    hDdet.inv (by rw [hdet_y]; exact one_ne_zero)
  have hvec : DifferentiableAt ℂ (fun y' => (adj3 (M y')).mulVec (b y') a) y := by
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun m _ => (differentiableAt_adj3 hDM a m).mul (hDb m)
  exact hinv.mul hvec

private lemma annihilatorMap_fderiv_bijective {ι κ : Type} (hOsg : T_holo_osgood)
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)}
    (hA5 : IsHoloAtlas 5 U O φ) (hC5 : IsHoloContact U O φ α c) (hA3 : IsHoloAtlas 3 U3 O3 φ3)
    (hSub : IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ)
    {i : ι} {y : Fin 5 → ℂ} {jl : κ × Fin 3}
    (hy : y ∈ V i) (hin : AtlasInChart (projCotO O3 φ3) (annihilatorMap α φ3 ρ (i, y)) jl) :
    Function.Bijective (fderiv ℂ (fun y' => atlasCoord (projCotPhi φ3) (annihilatorMap α φ3 ρ (i, y')) jl) y) := by
  rcases jl with ⟨j, l⟩
  have ⟨hj, hξl⟩ := (annihilatorMap_chart_iff hC5 hA3 hSub hy (j, l)).mp hin
  set f_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
    fun y' => atlasCoord (projCotPhi φ3) (annihilatorMap α φ3 ρ (i, y')) (j, l)
  set F : (Fin 5 → ℂ) → (Fin 3 → ℂ) := fun y' => atlasCoord φ3 (ρ (i, y')) j
  set ξ : (Fin 5 → ℂ) → (Fin 3 → ℂ) := fun y' => annihilatorCovector α φ3 ρ i y' j
  set S : Set (Fin 5 → ℂ) := {y' | y' ∈ V i ∧ AtlasInChart O3 (ρ (i, y')) j}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y' ⟨hy'V, hy'j⟩
    have ⟨j₀, hj₀⟩ := hSub.2.2.1.2 (i, y') hy'V
    have hhol := (isAtlasHolAt_of_atlasInChart hA3 hj₀ hy'j).1
    filter_upwards [(hSub.1 i).1.mem_nhds hy'V, hhol.1] with y'' h1 h2
    exact ⟨h1, h2⟩
  have hDF_on : DifferentiableOn ℂ F S := by
    intro y' ⟨hy'V, hy'j⟩
    have ⟨j₀, hj₀⟩ := hSub.2.2.1.2 (i, y') hy'V
    exact (isAtlasHolAt_of_atlasInChart hA3 hj₀ hy'j).1.2.differentiableWithinAt
  have hDξ_at : DifferentiableAt ℂ ξ y := annihilatorCovector_differentiableAt hOsg hC5 hA3 hSub hy hj
  have hDF_at : DifferentiableAt ℂ F y := hDF_on.differentiableAt (hS_open.mem_nhds ⟨hy, hj⟩)
  have hDq1 := differentiableAt_fun_div ((differentiableAt_pi.mp hDξ_at) (cotIdx1 l))
    ((differentiableAt_pi.mp hDξ_at) l) hξl
  have hDq2 := differentiableAt_fun_div ((differentiableAt_pi.mp hDξ_at) (cotIdx2 l))
    ((differentiableAt_pi.mp hDξ_at) l) hξl
  have hDpair : DifferentiableAt ℂ
      (fun y' => ![ξ y' (cotIdx1 l) / ξ y' l, ξ y' (cotIdx2 l) / ξ y' l]) y :=
    differentiableAt_vec2 hDq1 hDq2
  have hDf_loc : DifferentiableAt ℂ f_loc y := by
    have hev : f_loc =ᶠ[𝓝 y] fun y' =>
        cotJoin (F y') ![ξ y' (cotIdx1 l) / ξ y' l, ξ y' (cotIdx2 l) / ξ y' l] := by
      filter_upwards [hS_open.mem_nhds ⟨hy, hj⟩] with y' ⟨hy'V, hy'j⟩
      exact annihilatorMap_atlasCoord hC5 hA3 hSub hy'V hy'j
    rw [hev.differentiableAt_iff]
    exact differentiableAt_cotJoin hDF_at hDpair
  suffices hinj : Function.Injective (fderiv ℂ f_loc y) by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  -- Step 1: dF_y v = 0, hence α_i(y)(v) = 0
  have hDFv : fderiv ℂ F y v = 0 := by
    have hev : (fun y' => cotBaseCLM (f_loc y')) =ᶠ[𝓝 y] F := by
      filter_upwards [hS_open.mem_nhds ⟨hy, hj⟩] with y' ⟨hy'V, hy'j⟩
      dsimp only [f_loc, F]
      rw [cotBaseCLM_apply, annihilatorMap_atlasCoord (jl := (j, l)) hC5 hA3 hSub hy'V hy'j, cotBase_cotJoin]
    have h1 : HasFDerivAt (fun y' => cotBaseCLM (f_loc y'))
        (cotBaseCLM.comp (fderiv ℂ f_loc y)) y :=
      cotBaseCLM.hasFDerivAt.comp y hDf_loc.hasFDerivAt
    rw [← hev.fderiv_eq, h1.fderiv]
    simp [hv]
  have hαv : α i y v = 0 := hSub.2.2.2.2 i y j hy hj v hDFv
  -- Step 2: d(ξ_m / ξ_l)_y v = 0 for all m : Fin 3, hence dξ_y v = lam • ξ y
  have hDquot : ∀ m : Fin 3, fderiv ℂ (fun y' => ξ y' m / ξ y' l) y v = 0 := by
    have hev_slope : (fun y' => cotSlopeCLM (f_loc y')) =ᶠ[𝓝 y]
        fun y' => ![ξ y' (cotIdx1 l) / ξ y' l, ξ y' (cotIdx2 l) / ξ y' l] := by
      filter_upwards [hS_open.mem_nhds ⟨hy, hj⟩] with y' ⟨hy'V, hy'j⟩
      dsimp only [f_loc, ξ]
      rw [cotSlopeCLM_apply, annihilatorMap_atlasCoord (jl := (j, l)) hC5 hA3 hSub hy'V hy'j, cotSlope_cotJoin]
    have h1 : HasFDerivAt (fun y' => cotSlopeCLM (f_loc y'))
        (cotSlopeCLM.comp (fderiv ℂ f_loc y)) y :=
      cotSlopeCLM.hasFDerivAt.comp y hDf_loc.hasFDerivAt
    have hslope0 : fderiv ℂ
        (fun y' => ![ξ y' (cotIdx1 l) / ξ y' l, ξ y' (cotIdx2 l) / ξ y' l]) y v = 0 := by
      rw [← hev_slope.fderiv_eq, h1.fderiv]
      simp [hv]
    have hq1 : fderiv ℂ (fun y' => ξ y' (cotIdx1 l) / ξ y' l) y v = 0 := by
      have h := fderiv_coord_apply hDpair 0 v
      simpa [hslope0] using h
    have hq2 : fderiv ℂ (fun y' => ξ y' (cotIdx2 l) / ξ y' l) y v = 0 := by
      have h := fderiv_coord_apply hDpair 1 v
      simpa [hslope0] using h
    have hql : fderiv ℂ (fun y' => ξ y' l / ξ y' l) y v = 0 := by
      have hξl_ev : ∀ᶠ y' in 𝓝 y, ξ y' l ≠ 0 := by
        have hopen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
        exact ((differentiableAt_pi.mp hDξ_at) l).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hξl)
      have hev1 : (fun y' => ξ y' l / ξ y' l) =ᶠ[𝓝 y] (fun _ => (1 : ℂ)) := by
        filter_upwards [hξl_ev] with y' hy'
        exact div_self hy'
      rw [hev1.fderiv_eq, (hasFDerivAt_const (1 : ℂ) y).fderiv]
      rfl
    intro m
    fin_cases l <;> fin_cases m <;> dsimp only at hq1 hq2 hql ⊢
    · exact hql
    · exact hq1
    · exact hq2
    · exact hq1
    · exact hql
    · exact hq2
    · exact hq1
    · exact hq2
    · exact hql
  set lam : ℂ := fderiv ℂ (fun y' => ξ y' l) y v / ξ y l
  have hDξv : ∀ m : Fin 3, fderiv ℂ (fun y' => ξ y' m) y v = lam * ξ y m := by
    intro m
    have hξl_ev : ∀ᶠ y' in 𝓝 y, ξ y' l ≠ 0 := by
      have hopen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      exact ((differentiableAt_pi.mp hDξ_at) l).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hξl)
    have hev_m : (fun y' => ξ y' m) =ᶠ[𝓝 y] (fun y' => ξ y' l * (ξ y' m / ξ y' l)) := by
      filter_upwards [hξl_ev] with y' hy'
      exact (mul_div_cancel₀ _ hy').symm
    have hD1 : DifferentiableAt ℂ (fun y' => ξ y' l) y := (differentiableAt_pi.mp hDξ_at) l
    have hD2 : DifferentiableAt ℂ (fun y' => ξ y' m / ξ y' l) y :=
      differentiableAt_fun_div ((differentiableAt_pi.mp hDξ_at) m) hD1 hξl
    have hmul := (hD1.hasFDerivAt.mul hD2.hasFDerivAt).fderiv
    have hfun_eq : ((fun y' => ξ y' l) * fun y' => ξ y' m / ξ y' l) =
        fun y' => ξ y' l * (ξ y' m / ξ y' l) := by
      funext y'; simp only [Pi.mul_apply]
    rw [hfun_eq] at hmul
    rw [hev_m.fderiv_eq, hmul]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hDquot m, mul_zero, lam]
    ring
  -- Step 3: Levi pairing identity: dα(v, w) = 0 for all w ∈ ker α_i(y)
  have hDα_at : DifferentiableAt ℂ (α i) y :=
    (hC5.2.1 i).differentiableAt ((hA5.1 i).mem_nhds ((hSub.1 i).2 hy))
  have hAnaFm : ∀ m : Fin 3, AnalyticAt ℂ (fun y' => F y' m) y := by
    intro m
    have hFm : DifferentiableOn ℂ (fun y' => F y' m) S := fun y' hy' =>
      ((differentiableAt_pi.mp (hDF_on.differentiableAt (hS_open.mem_nhds hy'))) m).differentiableWithinAt
    exact hOsg (Fin 5 → ℂ) S (fun y' => F y' m) hS_open hFm y ⟨hy, hj⟩
  have hDα_formula : ∀ z u : Fin 5 → ℂ,
      fderiv ℂ (α i) y z u =
        ∑ m : Fin 3,
          (fderiv ℂ (fun y' => ξ y' m) y z * fderiv ℂ (fun y' => F y' m) y u +
            ξ y m * fderiv ℂ (fderiv ℂ (fun y' => F y' m)) y z u) := by
    intro z u
    have hLHS : HasFDerivAt (fun y' => α i y' u)
        ((ContinuousLinearMap.apply ℂ ℂ u).comp (fderiv ℂ (α i) y)) y :=
      (ContinuousLinearMap.apply ℂ ℂ u).hasFDerivAt.comp y hDα_at.hasFDerivAt
    have hev_α : (fun y' => α i y' u) =ᶠ[𝓝 y]
        fun y' => ∑ m : Fin 3, ξ y' m * fderiv ℂ (fun y'' => F y'' m) y' u := by
      filter_upwards [hS_open.mem_nhds ⟨hy, hj⟩] with y' ⟨hy'V, hy'j⟩
      have hspec := (annihilatorCovector_spec hC5 hSub hy'V hy'j).2.1 u
      rw [← hspec]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [fderiv_coord_apply (hDF_on.differentiableAt (hS_open.mem_nhds ⟨hy'V, hy'j⟩)) m u]
    have hRHS : HasFDerivAt
        (fun y' => ∑ m : Fin 3, ξ y' m * fderiv ℂ (fun y'' => F y'' m) y' u)
        (∑ m : Fin 3,
          (fderiv ℂ (fun y'' => F y'' m) y u • fderiv ℂ (fun y' => ξ y' m) y +
            ξ y m • ((ContinuousLinearMap.apply ℂ ℂ u).comp
              (fderiv ℂ (fderiv ℂ (fun y'' => F y'' m)) y)))) y := by
      refine HasFDerivAt.fun_sum fun m _ => ?_
      have h1 : HasFDerivAt (fun y' => ξ y' m) (fderiv ℂ (fun y' => ξ y' m) y) y :=
        ((differentiableAt_pi.mp hDξ_at) m).hasFDerivAt
      have h2 : HasFDerivAt (fun y' => fderiv ℂ (fun y'' => F y'' m) y' u)
          ((ContinuousLinearMap.apply ℂ ℂ u).comp
            (fderiv ℂ (fderiv ℂ (fun y'' => F y'' m)) y)) y :=
        (ContinuousLinearMap.apply ℂ ℂ u).hasFDerivAt.comp y (hAnaFm m).fderiv.differentiableAt.hasFDerivAt
      have hm := h1.mul h2
      have hfun_eq : ((fun y' => ξ y' m) * fun y' => fderiv ℂ (fun y'' => F y'' m) y' u) =
          fun y' => ξ y' m * fderiv ℂ (fun y'' => F y'' m) y' u := by
        funext y'; simp only [Pi.mul_apply]
      rw [hfun_eq] at hm
      convert hm using 1
      ext w
      simp only [_root_.add_apply]
      ring
    have hEq := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] ℂ => L z)
      (hLHS.fderiv.symm.trans (hev_α.fderiv_eq.trans hRHS.fderiv))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      _root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, mul_comm] using hEq
  refine hC5.2.2.2.1 i y ((hSub.1 i).2 hy) v hαv fun w hαw => ?_
  unfold formDeriv
  rw [hDα_formula v w, hDα_formula w v]
  have h1 : (∑ m : Fin 3,
      (fderiv ℂ (fun y' => ξ y' m) y v * fderiv ℂ (fun y' => F y' m) y w +
        ξ y m * fderiv ℂ (fderiv ℂ (fun y' => F y' m)) y v w)) =
      ∑ m : Fin 3, ξ y m * fderiv ℂ (fderiv ℂ (fun y' => F y' m)) y v w := by
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ m : Fin 3,
        fderiv ℂ (fun y' => ξ y' m) y v * fderiv ℂ (fun y' => F y' m) y w) = 0 := by
      calc
        ∑ m : Fin 3, fderiv ℂ (fun y' => ξ y' m) y v * fderiv ℂ (fun y' => F y' m) y w
            = lam * ∑ m : Fin 3, ξ y m * fderiv ℂ F y w m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [hDξv m, fderiv_coord_apply hDF_at m w, mul_assoc]
        _ = lam * α i y w := by
              rw [(annihilatorCovector_spec hC5 hSub hy hj).2.1 w]
        _ = 0 := by rw [hαw, mul_zero]
    rw [hfirst, zero_add]
  have h2 : (∑ m : Fin 3,
      (fderiv ℂ (fun y' => ξ y' m) y w * fderiv ℂ (fun y' => F y' m) y v +
        ξ y m * fderiv ℂ (fderiv ℂ (fun y' => F y' m)) y w v)) =
      ∑ m : Fin 3, ξ y m * fderiv ℂ (fderiv ℂ (fun y' => F y' m)) y v w := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fderiv_coord_apply hDF_at m v, hDFv, Pi.zero_apply, mul_zero, zero_add,
      sndFDeriv_symm_of_analyticAt (hAnaFm m) w v]
  rw [h1, h2, sub_self]

/-! ### Part 8: Main theorem `S_8_2_proj_cotangent_annihilator_v1_v1` -/

theorem S_8_2_proj_cotangent_annihilator_v1_v1 (hOsg : T_holo_osgood) :
    T_8_2_proj_cotangent_annihilator_v1 := by
  refine ⟨?_, ?_⟩
  · -- Clause (1): projCotangent is IsHoloAtlas 5 ∧ IsHoloContact
    intro ι U O φ hA
    exact ⟨projCot_isHoloAtlas hOsg hA, projCot_isHoloContact hOsg hA⟩
  · -- Clause (2): general annihilator map C(z) = Ann(dρ(𝒟_z))
    intro ι κ U O φ α c U3 O3 φ3 V ρ hA5 hC5 hA3 hSub
    dsimp only
    set C := annihilatorMap α φ3 ρ
    have hA5_cot := projCot_isHoloAtlas hOsg hA3
    have hLocHol : ∀ (i : ι) (y : Fin 5 → ℂ) (jl : κ × Fin 3),
        y ∈ V i → AtlasInChart (projCotO O3 φ3) (C (i, y)) jl →
        ∃ W₀ : Set (Fin 5 → ℂ), IsOpen W₀ ∧ y ∈ W₀ ∧ W₀ ⊆ V i ∧
          (∀ y' ∈ W₀, AtlasInChart (projCotO O3 φ3) (C (i, y')) jl ∧
            AtlasInChart O3 (ρ (i, y')) jl.1 ∧
            annihilatorCovector α φ3 ρ i y' jl.1 jl.2 ≠ 0) ∧
          DifferentiableOn ℂ (fun y' => atlasCoord (projCotPhi φ3) (C (i, y')) jl) W₀ := by
      intro i y jl hy hin
      set S : Set (Fin 5 → ℂ) :=
        {y' | y' ∈ V i ∧ AtlasInChart (projCotO O3 φ3) (C (i, y')) jl}
      have hS_open : IsOpen S := by
        rw [isOpen_iff_mem_nhds]
        intro y' ⟨hy'V, hy'in⟩
        have ⟨hy'j, hy'ξl⟩ := (annihilatorMap_chart_iff hC5 hA3 hSub hy'V jl).mp hy'in
        have ⟨j₀, hj₀⟩ := hSub.2.2.1.2 (i, y') hy'V
        have hhol := (isAtlasHolAt_of_atlasInChart hA3 hj₀ hy'j).1
        have hDξ := annihilatorCovector_differentiableAt hOsg hC5 hA3 hSub hy'V hy'j
        have hξ_ne : ∀ᶠ y'' in 𝓝 y', annihilatorCovector α φ3 ρ i y'' jl.1 jl.2 ≠ 0 := by
          have hopen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
          exact ((differentiableAt_pi.mp hDξ) jl.2).continuousAt.preimage_mem_nhds
            (hopen.mem_nhds hy'ξl)
        filter_upwards [(hSub.1 i).1.mem_nhds hy'V, hhol.1, hξ_ne] with y'' h1 h2 h3
        exact ⟨h1, (annihilatorMap_chart_iff hC5 hA3 hSub h1 jl).mpr ⟨h2, h3⟩⟩
      refine ⟨S, hS_open, ⟨hy, hin⟩, fun _ h => h.1, fun y' ⟨hy'V, hy'in⟩ => ?_, ?_⟩
      · have hiff := (annihilatorMap_chart_iff hC5 hA3 hSub hy'V jl).mp hy'in
        exact ⟨hy'in, hiff.1, hiff.2⟩
      · intro y' ⟨hy'V, hy'in⟩
        have ⟨hy'j, hy'ξl⟩ := (annihilatorMap_chart_iff hC5 hA3 hSub hy'V jl).mp hy'in
        have ⟨j₀, hj₀⟩ := hSub.2.2.1.2 (i, y') hy'V
        have hDF := (isAtlasHolAt_of_atlasInChart hA3 hj₀ hy'j).1.2
        have hDξ := annihilatorCovector_differentiableAt hOsg hC5 hA3 hSub hy'V hy'j
        have hev : (fun y'' => atlasCoord (projCotPhi φ3) (C (i, y'')) jl) =ᶠ[𝓝 y']
            fun y'' => cotJoin (atlasCoord φ3 (ρ (i, y'')) jl.1)
              ![annihilatorCovector α φ3 ρ i y'' jl.1 (cotIdx1 jl.2) /
                  annihilatorCovector α φ3 ρ i y'' jl.1 jl.2,
                annihilatorCovector α φ3 ρ i y'' jl.1 (cotIdx2 jl.2) /
                  annihilatorCovector α φ3 ρ i y'' jl.1 jl.2] := by
          filter_upwards [hS_open.mem_nhds ⟨hy'V, hy'in⟩] with y'' ⟨hy''V, hy''in⟩
          exact annihilatorMap_atlasCoord hC5 hA3 hSub hy''V
            ((annihilatorMap_chart_iff hC5 hA3 hSub hy''V jl).mp hy''in).1
        have hq1 := differentiableAt_fun_div ((differentiableAt_pi.mp hDξ) (cotIdx1 jl.2))
          ((differentiableAt_pi.mp hDξ) jl.2) hy'ξl
        have hq2 := differentiableAt_fun_div ((differentiableAt_pi.mp hDξ) (cotIdx2 jl.2))
          ((differentiableAt_pi.mp hDξ) jl.2) hy'ξl
        have hDat : DifferentiableAt ℂ (fun y'' => atlasCoord (projCotPhi φ3) (C (i, y'')) jl) y' := by
          rw [hev.differentiableAt_iff]
          exact differentiableAt_cotJoin hDF (differentiableAt_vec2 hq1 hq2)
        exact hDat.differentiableWithinAt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (2a-1) Unique nonzero annihilatorCovector
      intro i y j hy hj
      exact annihilatorCovector_spec hC5 hSub hy hj
    · -- (2a-2) IsAtlasMapOn for C
      refine ⟨?_, ?_⟩
      · intro p q hp hq hpq
        rcases p with ⟨i₁, y₁⟩
        rcases q with ⟨i₂, y₂⟩
        set jl₂ := (C (i₂, y₂)).1
        have hρsame : AtlasSame O3 φ3 (ρ (i₁, y₁)) (ρ (i₂, y₂)) :=
          hSub.2.2.1.1 (i₁, y₁) (i₂, y₂) hp hq hpq
        have hj₂_in₁ : AtlasInChart O3 (ρ (i₁, y₁)) jl₂.1 := hρsame.1
        have hsrc := annihilatorCovector_source_change hA5 hC5 hA3 hSub hp hq hpq hj₂_in₁
        have hξ₂_l₂ : annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 jl₂.2 ≠ 0 := by
          have hj₂_in₂ : AtlasInChart O3 (ρ (i₂, y₂)) jl₂.1 := by
            change (ρ (i₂, y₂)).2 ∈ O3 (ρ (i₂, y₂)).1 (ρ (i₂, y₂)).1
            rw [(hA3.2.2.1 (ρ (i₂, y₂)).1).1]
            exact hSub.2.1 i₂ y₂ hq
          exact firstNonzeroFin3_ne_zero (annihilatorCovector_spec hC5 hSub hq hj₂_in₂).1
        have hcne : c i₁ i₂ y₁ ≠ 0 := lineBundle_ne_zero hA5 hC5.1 hpq.1
        have hξ₁_l₂ : annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 jl₂.2 ≠ 0 := by
          intro h0
          apply hξ₂_l₂
          rw [hsrc.2, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
        have hin : AtlasInChart (projCotO O3 φ3) (C (i₁, y₁)) jl₂ :=
          (annihilatorMap_chart_iff hC5 hA3 hSub hp jl₂).mpr ⟨hj₂_in₁, hξ₁_l₂⟩
        refine ⟨hin, ?_⟩
        change atlasCoord (projCotPhi φ3) (C (i₁, y₁)) jl₂ = (C (i₂, y₂)).2
        rw [annihilatorMap_atlasCoord hC5 hA3 hSub hp hj₂_in₁]
        have hbase : atlasCoord φ3 (ρ (i₁, y₁)) jl₂.1 = (ρ (i₂, y₂)).2 := hρsame.2
        change cotJoin (atlasCoord φ3 (ρ (i₁, y₁)) jl₂.1)
            ![annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 (cotIdx1 jl₂.2) /
                annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 jl₂.2,
              annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 (cotIdx2 jl₂.2) /
                annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 jl₂.2] =
          cotJoin (ρ (i₂, y₂)).2
            ![annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 (cotIdx1 jl₂.2) /
                annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 jl₂.2,
              annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 (cotIdx2 jl₂.2) /
                annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 jl₂.2]
        rw [hbase]
        congr 1
        ext a
        fin_cases a
        · change annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 (cotIdx1 jl₂.2) /
              annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 jl₂.2 =
            annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 (cotIdx1 jl₂.2) /
              annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 jl₂.2
          rw [hsrc.2]
          simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hcne]
        · change annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 (cotIdx2 jl₂.2) /
              annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1 jl₂.2 =
            annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 (cotIdx2 jl₂.2) /
              annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 jl₂.2
          rw [hsrc.2]
          simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hcne]
      · intro p hp
        rcases p with ⟨i, y⟩
        set jl := (C (i, y)).1
        have hC_in_U : (C (i, y)).2 ∈ projCotU U3 jl := by
          change cotBase (C (i, y)).2 ∈ U3 (ρ (i, y)).1
          simpa only [C, annihilatorMap, cotBase_cotJoin] using hSub.2.1 i y hp
        have hin : AtlasInChart (projCotO O3 φ3) (C (i, y)) jl := by
          change (C (i, y)).2 ∈ projCotO O3 φ3 jl jl
          rw [(hA5_cot.2.2.1 jl).1]
          exact hC_in_U
        have ⟨W₀, hW₀_open, hyW₀, _, hW₀_in, hW₀_diff⟩ := hLocHol i y jl hp hin
        refine ⟨jl, ?_, hW₀_diff.differentiableAt (hW₀_open.mem_nhds hyW₀)⟩
        filter_upwards [hW₀_open.mem_nhds hyW₀] with y' hy'
        exact (hW₀_in y' hy').1
    · -- (2a-3) C lands in projCotU and covers ρ
      intro i y hy
      refine ⟨?_, ?_⟩
      · change cotBase (C (i, y)).2 ∈ U3 (ρ (i, y)).1
        simpa only [C, annihilatorMap, cotBase_cotJoin] using hSub.2.1 i y hy
      · simp [C, projCotProj, annihilatorMap, cotBase_cotJoin]
    · -- (2b-1) Exact tautological contact pullback
      intro i y jl hy hin
      have ⟨W₀, hW₀_open, hyW₀, hW₀_sub, hW₀_in, hW₀_diff⟩ := hLocHol i y jl hy hin
      have ⟨_, hj, hξl⟩ := hW₀_in y hyW₀
      refine ⟨hξl, fun v => ?_⟩
      set f_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
        fun y' => atlasCoord (projCotPhi φ3) (C (i, y')) jl
      set F : (Fin 5 → ℂ) → (Fin 3 → ℂ) := fun y' => atlasCoord φ3 (ρ (i, y')) jl.1
      have hDf : DifferentiableAt ℂ f_loc y := hW₀_diff.differentiableAt (hW₀_open.mem_nhds hyW₀)
      have hbase_deriv : cotBase (fderiv ℂ f_loc y v) = fderiv ℂ F y v := by
        have h1 : HasFDerivAt (fun y' => cotBaseCLM (f_loc y'))
            (cotBaseCLM.comp (fderiv ℂ f_loc y)) y :=
          cotBaseCLM.hasFDerivAt.comp y hDf.hasFDerivAt
        have hev' : (fun y' => cotBaseCLM (f_loc y')) =ᶠ[𝓝 y] F := by
          filter_upwards [hW₀_open.mem_nhds hyW₀] with y' hy'
          rw [cotBaseCLM_apply]
          have ⟨_, hy'j, _⟩ := hW₀_in y' hy'
          dsimp only [f_loc, C]
          rw [annihilatorMap_atlasCoord hC5 hA3 hSub (hW₀_sub hy') hy'j, cotBase_cotJoin]
        rw [← hev'.fderiv_eq, h1.fderiv]
        exact (cotBaseCLM_apply (fderiv ℂ f_loc y v)).symm
      have hcov : cotCovector jl.2 (cotSlope (f_loc y)) =
          (annihilatorCovector α φ3 ρ i y jl.1 jl.2)⁻¹ • annihilatorCovector α φ3 ρ i y jl.1 := by
        simp only [f_loc, C, annihilatorMap_atlasCoord hC5 hA3 hSub hy hj, cotSlope_cotJoin]
        exact cotCovector_div_eq jl.2 _ hξl
      rw [projCotAlpha_apply, hbase_deriv, hcov]
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        ∑ a : Fin 3,
            (annihilatorCovector α φ3 ρ i y jl.1 jl.2)⁻¹ *
              annihilatorCovector α φ3 ρ i y jl.1 a * fderiv ℂ F y v a
            = (annihilatorCovector α φ3 ρ i y jl.1 jl.2)⁻¹ *
                ∑ a : Fin 3, annihilatorCovector α φ3 ρ i y jl.1 a * fderiv ℂ F y v a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = (annihilatorCovector α φ3 ρ i y jl.1 jl.2)⁻¹ * α i y v := by
              rw [(annihilatorCovector_spec hC5 hSub hy hj).2.1 v]
    · -- (2b-2) Contact line intertwining
      intro i₁ i₂ jl₁ jl₂ y₁ y₂ hy₁ hy₂ hsame hin₁ hin₂
      have ⟨hj₁, hξ₁l₁⟩ := (annihilatorMap_chart_iff hC5 hA3 hSub hy₁ jl₁).mp hin₁
      have ⟨hj₂, hξ₂l₂⟩ := (annihilatorMap_chart_iff hC5 hA3 hSub hy₂ jl₂).mp hin₂
      have hρsame : AtlasSame O3 φ3 (ρ (i₁, y₁)) (ρ (i₂, y₂)) :=
        hSub.2.2.1.1 (i₁, y₁) (i₂, y₂) hy₁ hy₂ hsame
      have hj₂_in₁ : AtlasInChart O3 (ρ (i₁, y₁)) jl₂.1 :=
        (atlasCoord_eq_of_atlasSame hA3 (atlasSame_symm hA3 hρsame) hj₂).1
      have hsrc := annihilatorCovector_source_change hA5 hC5 hA3 hSub hy₁ hy₂ hsame hj₂_in₁
      have htgt := annihilatorCovector_target_change hC5 hA3 hSub hy₁ hj₁ hj₂_in₁
      have hcne : c i₁ i₂ y₁ ≠ 0 := lineBundle_ne_zero hA5 hC5.1 hsame.1
      set ξ₁ := annihilatorCovector α φ3 ρ i₁ y₁ jl₁.1
      set ξ₁₂ := annihilatorCovector α φ3 ρ i₁ y₁ jl₂.1
      have hξ₁₂l₂ : ξ₁₂ jl₂.2 ≠ 0 := by
        intro h0
        apply hξ₂l₂
        rw [hsrc.2, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      have hcov₁ : cotCovector jl₁.2 (cotSlope (atlasCoord (projCotPhi φ3) (C (i₁, y₁)) jl₁)) =
          (ξ₁ jl₁.2)⁻¹ • ξ₁ := by
        rw [annihilatorMap_atlasCoord hC5 hA3 hSub hy₁ hj₁, cotSlope_cotJoin]
        exact cotCovector_div_eq jl₁.2 ξ₁ hξ₁l₁
      have hbase₁ : cotBase (atlasCoord (projCotPhi φ3) (C (i₁, y₁)) jl₁) =
          atlasCoord φ3 (ρ (i₁, y₁)) jl₁.1 := by
        rw [annihilatorMap_atlasCoord hC5 hA3 hSub hy₁ hj₁, cotBase_cotJoin]
      have hprojC : projCotC φ3 jl₁ jl₂ (atlasCoord (projCotPhi φ3) (C (i₁, y₁)) jl₁) =
          ξ₁ jl₁.2 * (ξ₁₂ jl₂.2)⁻¹ := by
        simp only [projCotC, hbase₁, hcov₁, cotTransform_smul, ← htgt,
          Pi.smul_apply, smul_eq_mul, mul_inv, inv_inv]
      rw [hprojC, hsrc.2]
      simp only [Pi.smul_apply, smul_eq_mul, mul_inv]
      field_simp [hcne, hξ₁l₁, hξ₁₂l₂]
    · -- (2c) Bijective differential and local holomorphic inverse
      intro i y jl hy hin
      have hBij := annihilatorMap_fderiv_bijective hOsg hA5 hC5 hA3 hSub hy hin
      refine ⟨hBij, ?_⟩
      have ⟨W₀, hW₀_open, hyW₀, hW₀_sub, hW₀_in, hW₀_diff⟩ := hLocHol i y jl hy hin
      set f_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
        fun y' => atlasCoord (projCotPhi φ3) (C (i, y')) jl
      have hAna : AnalyticAt ℂ f_loc y :=
        analyticAt_vec_of_differentiableOn hOsg hW₀_open hW₀_diff hyW₀
      let eLin : (Fin 5 → ℂ) ≃ₗ[ℂ] (Fin 5 → ℂ) :=
        LinearEquiv.ofBijective (fderiv ℂ f_loc y).toLinearMap hBij
      let e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ) := eLin.toContinuousLinearEquiv
      have he_eq : (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) = fderiv ℂ f_loc y := by
        ext v; rfl
      have hstrict : HasStrictFDerivAt f_loc (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) y := by
        rw [he_eq]
        exact hAna.hasStrictFDerivAt
      let ph := hstrict.toOpenPartialHomeomorph f_loc
      have hy_src : y ∈ ph.source := hstrict.mem_toOpenPartialHomeomorph_source
      have hAna_symm : AnalyticAt ℂ ph.symm (f_loc y) := by
        have hph_ana : AnalyticAt ℂ ph y := hAna
        have hph_fderiv : fderiv ℂ ph y = (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) := he_eq.symm
        exact ph.analyticAt_symm' hy_src hph_ana hph_fderiv
      obtain ⟨U_inv, hU_inv_sub, hU_inv_open, hfy_inv⟩ :=
        mem_nhds_iff.mp hAna_symm.eventually_analyticAt
      have hpreW₀_open : IsOpen (ph.target ∩ ph.symm ⁻¹' W₀) :=
        ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hW₀_open
      set W_tgt : Set (Fin 5 → ℂ) :=
        (ph.target ∩ U_inv) ∩ (projCotU U3 jl ∩ (ph.target ∩ ph.symm ⁻¹' W₀))
      have hW_tgt_open : IsOpen W_tgt :=
        (ph.open_target.inter hU_inv_open).inter ((hA5_cot.1 jl).inter hpreW₀_open)
      set W_src : Set (Fin 5 → ℂ) := ph.source ∩ ph ⁻¹' W_tgt
      have hW_src_open : IsOpen W_src :=
        ph.continuousOn.isOpen_inter_preimage ph.open_source hW_tgt_open
      have hfy_U3 : f_loc y ∈ projCotU U3 jl := by
        have ⟨_, hj, _⟩ := hW₀_in y hyW₀
        change cotBase (f_loc y) ∈ U3 jl.1
        dsimp only [f_loc, C]
        rw [annihilatorMap_atlasCoord hC5 hA3 hSub hy hj, cotBase_cotJoin]
        exact (hA3.2.1 jl.1 (ρ (i, y)).1).2 (hA3.2.2.2.2.1 (ρ (i, y)).1 jl.1 hj)
      have hinv_y : ph.symm (f_loc y) = y := ph.left_inv hy_src
      have hfy_tgt : f_loc y ∈ W_tgt :=
        ⟨⟨ph.map_source hy_src, hfy_inv⟩,
          ⟨hfy_U3, ⟨ph.map_source hy_src, by change ph.symm (f_loc y) ∈ W₀; rwa [hinv_y]⟩⟩⟩
      have hy_Wsrc : y ∈ W_src := ⟨hy_src, hfy_tgt⟩
      have hWsrc_sub_W₀ : W_src ⊆ W₀ := by
        intro y' ⟨hy'src, hy'tgt⟩
        have hmem : ph.symm (ph y') ∈ W₀ := hy'tgt.2.2.2
        rwa [ph.left_inv hy'src] at hmem
      refine ⟨W_src, W_tgt, ph.symm, hW_src_open, hW_tgt_open, hy_Wsrc, hfy_tgt,
        hWsrc_sub_W₀.trans hW₀_sub, fun _ hw => hw.2.1,
        fun y' hy' => ⟨(hW₀_in y' (hWsrc_sub_W₀ hy')).1, hy'.2⟩,
        hW₀_diff.mono hWsrc_sub_W₀,
        fun w' hw' => (hU_inv_sub hw'.1.2).differentiableAt.differentiableWithinAt,
        fun y' hy' => ph.left_inv hy'.1,
        fun w' hw' => ⟨⟨ph.map_target hw'.1.1, by simpa only [Set.mem_preimage, ph.right_inv hw'.1.1] using hw'⟩,
          ph.right_inv hw'.1.1⟩⟩
    · -- (2d) Conormal landing for Legendrian curves projecting to a 3-fold curve
      intro i σ γ ζ hσV hDσ hLeg hSame
      set j₀ := (ρ (i, σ ζ)).1
      set ξ₀ := annihilatorCovector α φ3 ρ i (σ ζ) j₀
      set l₀ := firstNonzeroFin3 ξ₀
      have hj₀ : AtlasInChart O3 (ρ (i, σ ζ)) j₀ := by
        change (ρ (i, σ ζ)).2 ∈ O3 j₀ j₀
        rw [(hA3.2.2.1 j₀).1]
        exact hSub.2.1 i (σ ζ) hσV
      have hξ₀_ne : ξ₀ ≠ 0 := (annihilatorCovector_spec hC5 hSub hσV hj₀).1
      have hξ₀_l₀ : ξ₀ l₀ ≠ 0 := firstNonzeroFin3_ne_zero hξ₀_ne
      have hbase₀ : cotBase (C (i, σ ζ)).2 = (ρ (i, σ ζ)).2 := by
        simp only [C, annihilatorMap, cotBase_cotJoin]
      have hcov₀ : cotCovector l₀ (cotSlope (C (i, σ ζ)).2) = (ξ₀ l₀)⁻¹ • ξ₀ := by
        simp only [C, annihilatorMap, cotSlope_cotJoin]
        exact cotCovector_div_eq l₀ ξ₀ hξ₀_l₀
      have hcoord₀ : atlasCoord φ3 (ρ (i, σ ζ)) j₀ = (ρ (i, σ ζ)).2 :=
        (hA3.2.2.1 j₀).2 (ρ (i, σ ζ)).2 (hSub.2.1 i (σ ζ) hσV)
      refine ⟨?_, ?_⟩
      · have h0 := atlasCoord_eq_of_atlasSame hA3 hSame.self_of_nhds hj₀
        change cotBase (C (i, σ ζ)).2 = atlasCoord φ3 (γ ζ) j₀
        rw [h0.2, hcoord₀, hbase₀]
      · have ⟨j₁, hj₁⟩ := hSub.2.2.1.2 (i, σ ζ) hσV
        have hhol := (isAtlasHolAt_of_atlasInChart hA3 hj₁ hj₀).1
        have hpre : ∀ᶠ ζ' in 𝓝 ζ, AtlasInChart O3 (ρ (i, σ ζ')) j₀ :=
          hDσ.continuousAt.tendsto.eventually hhol.1
        have hev : ∀ m : Fin 3,
            (fun ζ' => atlasCoord φ3 (γ ζ') j₀ m) =ᶠ[𝓝 ζ]
              (fun ζ' => atlasCoord φ3 (ρ (i, σ ζ')) j₀ m) := by
          intro m
          filter_upwards [hSame, hpre] with ζ' hs' hin'
          rw [(atlasCoord_eq_of_atlasSame hA3 hs' hin').2]
        have hderiv : ∀ m : Fin 3,
            deriv (fun ζ' => atlasCoord φ3 (γ ζ') j₀ m) ζ =
              fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₀) (σ ζ) (deriv σ ζ) m := by
          intro m
          rw [(hev m).deriv_eq]
          have hFm : DifferentiableAt ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₀ m) (σ ζ) :=
            (differentiableAt_pi.mp hhol.2) m
          have hcomp : HasDerivAt (fun ζ' => atlasCoord φ3 (ρ (i, σ ζ')) j₀ m)
              (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₀ m) (σ ζ) (deriv σ ζ)) ζ :=
            hFm.hasFDerivAt.comp_hasDerivAt ζ hDσ.hasDerivAt
          rw [hcomp.deriv, fderiv_coord_apply hhol.2 m (deriv σ ζ)]
        change (∑ m : Fin 3, cotCovector l₀ (cotSlope (C (i, σ ζ)).2) m *
            deriv (fun ζ' => atlasCoord φ3 (γ ζ') j₀ m) ζ) = 0
        rw [hcov₀]
        simp only [Pi.smul_apply, smul_eq_mul]
        calc
          ∑ m : Fin 3, (ξ₀ l₀)⁻¹ * ξ₀ m * deriv (fun ζ' => atlasCoord φ3 (γ ζ') j₀ m) ζ
              = (ξ₀ l₀)⁻¹ * ∑ m : Fin 3, ξ₀ m *
                  fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₀) (σ ζ) (deriv σ ζ) m := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => by rw [hderiv m]; ring
          _ = (ξ₀ l₀)⁻¹ * α i (σ ζ) (deriv σ ζ) := by
                rw [(annihilatorCovector_spec hC5 hSub hσV hj₀).2.1 (deriv σ ζ)]
          _ = 0 := by rw [hLeg, mul_zero]

end ProjectiveTwistorEinsteinGerms.Cards

end
