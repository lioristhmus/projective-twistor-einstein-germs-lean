module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_scale_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_normal_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_central_calibration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_polynomial_growth
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases

/-!
# Solution for `T_7_1_holomorphic_scale_frame` (Block OBX-3)

Combines OBX-1 (`T_7_1_holomorphic_normal_frame`) and OBX-2
(`T_7_1_holomorphic_central_calibration`) via the scalar root-calibration invariant
`D(x) = aK * k^4 * det(V, u_0, u_1)` (`D(0) = 1`), taking `s(x) = sqrt(D(x))` via
`T_7_1_holo_root_near_one`, and setting `E(x) = s(x)⁻¹ • E₀(x)`, `u(x) = s(x)⁻¹ • uN(x)`, and
`g(x) = ((E x)⁻¹).transpose * FixedTangent.metric * (E x)⁻¹`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private lemma obx3_det_smul_rows (c₀ c₁ c₂ : ℂ) (v₀ v₁ v₂ : Fin 3 → ℂ) :
    (Matrix.of ![c₀ • v₀, c₁ • v₁, c₂ • v₂]).det =
      c₀ * c₁ * c₂ * (Matrix.of ![v₀, v₁, v₂]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]
  ring

private lemma obx3_det_mulVec (J : Matrix (Fin 3) (Fin 3) ℂ) (v₀ v₁ v₂ : Fin 3 → ℂ) :
    (Matrix.of ![J.mulVec v₀, J.mulVec v₁, J.mulVec v₂]).det =
      (Matrix.of ![v₀, v₁, v₂]).det * J.det := by
  have heq : Matrix.of ![J.mulVec v₀, J.mulVec v₁, J.mulVec v₂] =
      Matrix.of ![v₀, v₁, v₂] * J.transpose := by
    ext r c
    fin_cases r <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [heq, Matrix.det_mul, Matrix.det_transpose]

private lemma obx3_det_ne_zero_iff_li (v₀ v₁ v₂ : Fin 3 → ℂ) :
    (Matrix.of ![v₀, v₁, v₂]).det ≠ 0 ↔ LinearIndependent ℂ ![v₀, v₁, v₂] := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![v₀, v₁, v₂]
  constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmv : M.transpose.mulVec g = 0 := by
      ext c
      have hc := congrFun hg c
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hc ⊢
      linear_combination hc
    have hunit : IsUnit M.transpose.det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
    have hmul : M.transpose⁻¹ * M.transpose = 1 := Matrix.nonsing_inv_mul M.transpose hunit
    have hg0 : g = 0 := by
      calc g = (1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec g := (Matrix.one_mulVec g).symm
        _ = (M.transpose⁻¹ * M.transpose).mulVec g := by rw [hmul]
        _ = M.transpose⁻¹.mulVec (M.transpose.mulVec g) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    intro i; rw [hg0]; rfl
  · intro hli hdet
    have hinj : Function.Injective M.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro g hg
      have hsum : ∑ i : Fin 3, g i • ![v₀, v₁, v₂] i = 0 := by
        ext c
        have hc := congrFun hg c
        simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Finset.sum_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc ⊢
        linear_combination hc
      exact funext ((Fintype.linearIndependent_iff.mp hli) g hsum)
    let e := LinearEquiv.ofBijective M.transpose.mulVecLin
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let N : Matrix (Fin 3) (Fin 3) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
    have hMN : M.transpose * N = 1 := by
      ext r c
      have h1 : ((M.transpose * N).mulVec (Pi.single c (1 : ℂ) : Fin 3 → ℂ)) r =
          (Pi.single c (1 : ℂ) : Fin 3 → ℂ) r := by
        rw [← Matrix.mulVec_mulVec,
          show N.mulVec (Pi.single c (1 : ℂ) : Fin 3 → ℂ) = e.symm (Pi.single c (1 : ℂ) : Fin 3 → ℂ)
            from LinearMap.toMatrix'_mulVec _ _]
        exact congrFun (e.apply_symm_apply (Pi.single c (1 : ℂ) : Fin 3 → ℂ)) r
      simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply] using h1
    have hdet1 : M.transpose.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [Matrix.det_transpose, hdet, zero_mul] at hdet1
    exact zero_ne_one hdet1

private lemma obx3_atlasCoord_mem_O {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) : atlasCoord φ p i ∈ O i j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  exact (hA.2.2.2.2.2.2.1 i p.1 j _ h1 (by rwa [h2])).1

private lemma obx3_atlasCoord_trans {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  have h4 := (hA.2.2.2.2.2.2.1 i p.1 j _ h1 (by rwa [h2])).2
  simpa only [atlasCoord, h2] using h4.symm

private lemma obx3_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {i : ι}
    (hs : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have h1 := hA.2.2.2.2.1 p.1 q.1 hs.1
  have h2 := hA.2.2.2.2.2.1 p.1 q.1 p.2 hs.1
  have ⟨hmem, heq⟩ := hA.2.2.2.2.2.2.1 q.1 p.1 i _ h1 (by rwa [h2])
  have hq : φ p.1 q.1 p.2 = q.2 := hs.2
  rw [h2] at heq
  rw [hq] at hmem heq
  exact ⟨hmem, heq.symm⟩

private lemma obx3_lam_ne_zero {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hLB : IsHoloLineBundle U O φ lam)
    {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j) : lam i j y ≠ 0 := by
  intro h0
  have hcoc := hLB.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [h0, mul_zero, hLB.2.1 i y ((hA.2.1 i j).2 hy)] at hcoc
  exact zero_ne_one hcoc

private lemma obx3_isOpen_and_diffOn {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {W : Set MPt}
    (hA : IsHoloAtlas 3 U O φ) (hW_open : IsOpen W)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (a : Bool) (i : ι) :
    IsOpen {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i} ∧
    DifferentiableOn ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i)
      {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i} := by
  let S : Set (MPt × ℂ) := {p : MPt × ℂ | p.1 ∈ W ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hloc : ∀ p₀ ∈ S, S ∈ 𝓝 p₀ ∧
      DifferentiableAt ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) p₀ := by
    intro p₀ hp₀
    obtain ⟨j, hj_in, hj_diff⟩ := hℓ_hol a p₀ ⟨hp₀.1, Set.mem_univ _⟩
    have hmemO : atlasCoord φ (ℓ p₀.1 a p₀.2) j ∈ O j i :=
      obx3_atlasCoord_mem_O hA hj_in.self_of_nhds hp₀.2
    have hpreO : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, atlasCoord φ (ℓ p.1 a p.2) j ∈ O j i :=
      hj_diff.continuousAt.preimage_mem_nhds ((hA.2.1 j i).1.mem_nhds hmemO)
    have hW_ev : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, p.1 ∈ W :=
      continuous_fst.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hp₀.1)
    have hS_ev : ∀ᶠ p : MPt × ℂ in 𝓝 p₀, p ∈ S := by
      filter_upwards [hW_ev, hj_in, hpreO] with p hpW hpj hpO
      exact ⟨hpW, (hA.2.2.2.2.2.2.1 _ j i _ hpj hpO).1⟩
    have hcomp : DifferentiableAt ℂ (fun p : MPt × ℂ => φ j i (atlasCoord φ (ℓ p.1 a p.2) j)) p₀ :=
      ((hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hmemO)).comp p₀ hj_diff
    have hev : (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) =ᶠ[𝓝 p₀]
        fun p : MPt × ℂ => φ j i (atlasCoord φ (ℓ p.1 a p.2) j) := by
      filter_upwards [hj_in, hS_ev] with p hpj hpS
      exact (obx3_atlasCoord_trans hA hpj hpS.2).symm
    exact ⟨hS_ev, hcomp.congr_of_eventuallyEq hev⟩
  exact ⟨isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => (hloc p₀ hp₀).1,
    fun p₀ hp₀ => (hloc p₀ hp₀).2.differentiableWithinAt⟩

private lemma obx3_an_fin3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hOsg : T_holo_osgood) {U : Set E} (hU : IsOpen U)
    {f : E → Fin 3 → ℂ} (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro x hx
  refine AnalyticAt.pi fun c => hOsg E U (fun y => f y c) hU
    (fun y hy => (ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt
      y (hf y hy)) x hx

/-- Proof of `T_7_1_holomorphic_scale_frame` from OBX-1, OBX-2, and local square root. -/
theorem S_7_1_holomorphic_scale_frame_v1
    (hOsg : T_holo_osgood) (hPoly : T_holo_entire_polynomial_growth)
    (hRoot : T_7_1_holo_root_near_one)
    (hNorm : T_7_1_holomorphic_normal_frame)
    (hCal : T_7_1_holomorphic_central_calibration) :
    T_7_1_holomorphic_scale_frame := by
  intro ι U O φ ℓ lam aK τ β κ hUnl
  rcases hUnl.1 with ⟨hA, hLB, _hℓ, _hemb, _hnorm0, haK_diff, haK_tr, _⟩
  obtain ⟨r₁, E₀, uN, hr₁_pos, hℓ_hol1, hE₀_an, hE₀_0, hmark1, huN0_cal, huN_diff⟩ := hNorm hUnl
  obtain ⟨r₂, k, hr₂_pos, _hℓ_hol2, hcal2, hk0_eq, hk_diff⟩ := hCal hUnl
  set r₃ : ℝ := min r₁ r₂
  have hr₃_pos : 0 < r₃ := lt_min hr₁_pos hr₂_pos
  let B₃ : Set MPt := Metric.ball (0 : MPt) r₃
  have hB₃_open : IsOpen B₃ := Metric.isOpen_ball
  have h0B₃ : (0 : MPt) ∈ B₃ := Metric.mem_ball_self hr₃_pos
  have hB₃_sub1 : B₃ ⊆ Metric.ball (0 : MPt) r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hB₃_sub2 : B₃ ⊆ Metric.ball (0 : MPt) r₂ := Metric.ball_subset_ball (min_le_right _ _)
  have hℓ_hol : ∀ a, IsAtlasHolOn O φ (B₃ ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2) :=
    fun a p hp => hℓ_hol1 a p ⟨hB₃_sub1 hp.1, hp.2⟩
  let S3 : Bool → ι → Set (MPt × ℂ) :=
    fun a i => {p : MPt × ℂ | p.1 ∈ B₃ ∧ AtlasInChart O (ℓ p.1 a p.2) i}
  have hS3_open : ∀ a i, IsOpen (S3 a i) := fun a i =>
    (obx3_isOpen_and_diffOn hA hB₃_open hℓ_hol a i).1
  have hF_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (S3 a i) :=
    fun a i => obx3_an_fin3 hOsg (hS3_open a i) (obx3_isOpen_and_diffOn hA hB₃_open hℓ_hol a i).2
  have huN_an : ∀ A a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => uN p.1 A a p.2 i) (S3 a i) :=
    fun A a i => obx3_an_fin3 hOsg (hS3_open a i)
      ((huN_diff A a i).mono fun p hp => ⟨hB₃_sub1 hp.1, hp.2⟩)
  have hk_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => k p.1 a p.2 i) (S3 a i) :=
    fun a i => hOsg (MPt × ℂ) (S3 a i) _ (hS3_open a i)
      ((hk_diff a i).mono fun p hp => ⟨hB₃_sub2 hp.1, hp.2⟩)
  have hvel_eq : ∀ a i x ζ, x ∈ B₃ → AtlasInChart O (ℓ x a ζ) i →
      curveVel φ (ℓ x) a ζ i =
        fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ) (0, 1) := by
    intro a i x ζ hx hi
    have hF := ((hF_an a i (x, ζ) ⟨hx, hi⟩).differentiableAt).hasFDerivAt
    have hd := (hF.comp ζ (hasFDerivAt_prodMk_right x ζ)).hasDerivAt.deriv
    change deriv (fun w : ℂ => atlasCoord φ (ℓ x a w) i) ζ = _ at hd
    simpa only [curveVel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hd
  have hdir_eq : ∀ a i x ζ (v : MPt), x ∈ B₃ → AtlasInChart O (ℓ x a ζ) i →
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) i) 0 =
        fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ) (v, 0) := by
    intro a i x ζ v hx hi
    have hF := ((hF_an a i (x, ζ) ⟨hx, hi⟩).differentiableAt).hasFDerivAt
    let L : ℂ →L[ℂ] MPt × ℂ := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).prod 0
    have hg : HasFDerivAt (fun s : ℂ => (x + s • v, ζ)) L 0 := by
      have h1 : HasFDerivAt ((fun _ : ℂ => x) + (fun s : ℂ => id s • v))
          ((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0 := by
        simpa only [zero_add] using (hasFDerivAt_const x (0 : ℂ)).add
          ((hasFDerivAt_id (0 : ℂ)).smul_const v)
      exact h1.prodMk (hasFDerivAt_const ζ (0 : ℂ))
    have hF0 : HasFDerivAt (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i)
        (fderiv ℂ (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i) (x, ζ))
        (x + (0 : ℂ) • v, ζ) := by simpa only [zero_smul, add_zero] using hF
    have hd := (hF0.comp 0 hg).hasDerivAt.deriv
    change deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) i) 0 = _ at hd
    have hL1 : L 1 = (v, 0) := by ext <;> simp [L]
    rw [ContinuousLinearMap.comp_apply, hL1] at hd
    exact hd
  have hvel_an : ∀ a i, AnalyticOnNhd ℂ (fun p : MPt × ℂ => curveVel φ (ℓ p.1) a p.2 i) (S3 a i) := by
    intro a i p hp
    have h1 : AnalyticAt ℂ (fun q : MPt × ℂ =>
        fderiv ℂ (fun r : MPt × ℂ => atlasCoord φ (ℓ r.1 a r.2) i) q (0, 1)) p :=
      ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) ((0 : MPt), (1 : ℂ))).analyticAt _).comp
        (hF_an a i p hp).fderiv
    exact h1.congr (Filter.eventually_of_mem ((hS3_open a i).mem_nhds hp) fun q hq =>
      (hvel_eq a i q.1 q.2 hq.1 hq.2).symm)
  have hvel_tr : ∀ a x ζ i₁ i₂, x ∈ B₃ → AtlasInChart O (ℓ x a ζ) i₁ → AtlasInChart O (ℓ x a ζ) i₂ →
      curveVel φ (ℓ x) a ζ i₂ =
        (transJac (φ i₁ i₂) (atlasCoord φ (ℓ x a ζ) i₁)).mulVec (curveVel φ (ℓ x) a ζ i₁) := by
    intro a x ζ i₁ i₂ hx hi1 hi2
    rw [hvel_eq a i₁ x ζ hx hi1, hvel_eq a i₂ x ζ hx hi2]
    have hFi := (hF_an a i₁ (x, ζ) ⟨hx, hi1⟩).differentiableAt.hasFDerivAt
    have hmemO := obx3_atlasCoord_mem_O hA hi1 hi2
    have hφ := ((hA.2.2.2.1 i₁ i₂).differentiableAt ((hA.2.1 i₁ i₂).1.mem_nhds hmemO)).hasFDerivAt
    have hev : (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i₂) =ᶠ[𝓝 (x, ζ)]
        fun p : MPt × ℂ => φ i₁ i₂ (atlasCoord φ (ℓ p.1 a p.2) i₁) := by
      filter_upwards [(hS3_open a i₁).mem_nhds ⟨hx, hi1⟩, (hS3_open a i₂).mem_nhds ⟨hx, hi2⟩]
        with p hp1 hp2
      exact (obx3_atlasCoord_trans hA hp1.2 hp2.2).symm
    have hFj := (hφ.comp (x, ζ) hFi).congr_of_eventuallyEq hev
    rw [hFj.fderiv]
    simp only [transJac, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
  have hvel_p1 : ∀ x ζ i, x ∈ B₃ → ζ ≠ 0 → AtlasInChart O (ℓ x false ζ) i →
      curveVel φ (ℓ x) false ζ i = -(ζ ^ 2)⁻¹ • curveVel φ (ℓ x) true ζ⁻¹ i := by
    intro x ζ i hx hζ hi
    have hemb := (hmark1 x (hB₃_sub1 hx)).1
    have hsame := hemb.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩)
    have ⟨hi', _⟩ := obx3_atlasSame_inChart hA hsame hi
    have hFt : HasDerivAt (fun ξ => atlasCoord φ (ℓ x true ξ) i) (curveVel φ (ℓ x) true ζ⁻¹ i) ζ⁻¹ :=
      ((hF_an true i (x, ζ⁻¹) ⟨hx, hi'⟩).differentiableAt.comp ζ⁻¹
        ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
    have hcomp : HasDerivAt (fun w : ℂ => atlasCoord φ (ℓ x true w⁻¹) i)
        (-(ζ ^ 2)⁻¹ • curveVel φ (ℓ x) true ζ⁻¹ i) ζ :=
      hFt.scomp ζ (hasDerivAt_inv hζ)
    have hev : (fun w : ℂ => atlasCoord φ (ℓ x false w) i) =ᶠ[𝓝 ζ]
        fun w : ℂ => atlasCoord φ (ℓ x true w⁻¹) i := by
      have hc : ContinuousAt (fun w : ℂ => (x, w)) ζ := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.preimage_mem_nhds ((hS3_open false i).mem_nhds ⟨hx, hi⟩),
        isOpen_ne.mem_nhds hζ] with w hw hw0
      exact (obx3_atlasSame_inChart hA
        (hemb.1 false w true w⁻¹ (Or.inr ⟨by decide, hw0, rfl⟩)) hw.2).2.symm
    exact (hcomp.congr_of_eventuallyEq hev).deriv
  have hown_chart : ∀ x ∈ B₃, ∀ a ζ, AtlasInChart O (ℓ x a ζ) (ℓ x a ζ).1 := by
    intro x hx a ζ
    obtain ⟨j, hj_in, _⟩ := hℓ_hol a (x, ζ) ⟨hx, Set.mem_univ _⟩
    have hU : (ℓ x a ζ).2 ∈ U (ℓ x a ζ).1 := (hA.2.1 _ j).2 hj_in.self_of_nhds
    show (ℓ x a ζ).2 ∈ O (ℓ x a ζ).1 (ℓ x a ζ).1
    rwa [(hA.2.2.1 _).1]
  -- Define Dval and Dfn, prove Dval is constant on ℙ¹ and Dfn 0 = 1.
  let iN : ι := (ℓ 0 false 0).1
  have hiN0 : AtlasInChart O (ℓ 0 false 0) iN := hown_chart 0 h0B₃ false 0
  let Dval : MPt → Bool → ℂ → ι → ℂ := fun x a ζ i =>
    aK i (atlasCoord φ (ℓ x a ζ) i) * k x a ζ i ^ 4 *
      (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ i,
        uN x 0 a ζ i, uN x 1 a ζ i]).det
  let Dfn : MPt → ℂ := fun x => Dval x false 0 iN
  have hDfn_an : AnalyticAt ℂ Dfn 0 := by
    have hc0 : AnalyticAt ℂ (fun x : MPt => (x, (0 : ℂ))) 0 := analyticAt_id.prod analyticAt_const
    have hF0_an : AnalyticAt ℂ (fun x : MPt => atlasCoord φ (ℓ x false 0) iN) 0 :=
      (hF_an false iN (0, 0) ⟨h0B₃, hiN0⟩).comp
        (g := fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 false p.2) iN)
        (f := fun x : MPt => (x, (0 : ℂ))) hc0
    have haK_an : AnalyticAt ℂ (fun x => aK iN (atlasCoord φ (ℓ x false 0) iN)) 0 := by
      have hU : atlasCoord φ (ℓ 0 false 0) iN ∈ U iN := by
        have hmem := obx3_atlasCoord_mem_O hA hiN0 hiN0; rwa [(hA.2.2.1 _).1] at hmem
      exact (hOsg (Fin 3 → ℂ) (U iN) (aK iN) (hA.1 iN) (haK_diff iN).1 _ hU).comp
        (g := aK iN) (f := fun x : MPt => atlasCoord φ (ℓ x false 0) iN) hF0_an
    have hk_an0 : AnalyticAt ℂ (fun x => k x false 0 iN) 0 :=
      (hk_an false iN (0, 0) ⟨h0B₃, hiN0⟩).comp
        (g := fun p : MPt × ℂ => k p.1 false p.2 iN)
        (f := fun x : MPt => (x, (0 : ℂ))) hc0
    have hvel0_an : AnalyticAt ℂ (fun x : MPt => curveVel φ (ℓ x) false 0 iN) 0 :=
      (hvel_an false iN (0, 0) ⟨h0B₃, hiN0⟩).comp
        (g := fun p : MPt × ℂ => curveVel φ (ℓ p.1) false p.2 iN)
        (f := fun x : MPt => (x, (0 : ℂ))) hc0
    have huN0_an : ∀ A, AnalyticAt ℂ (fun x : MPt => uN x A false 0 iN) 0 := fun A =>
      (huN_an A false iN (0, 0) ⟨h0B₃, hiN0⟩).comp
        (g := fun p : MPt × ℂ => uN p.1 A false p.2 iN)
        (f := fun x : MPt => (x, (0 : ℂ))) hc0
    have hdet_an : AnalyticAt ℂ (fun x =>
        (Matrix.of ![(-1 : ℂ) • curveVel φ (ℓ x) false 0 iN,
          uN x 0 false 0 iN, uN x 1 false 0 iN]).det) 0 := by
      refine AnalyticMatrixInverse.analyticAt_det _ fun r c => ?_
      fin_cases r
      · exact analyticAt_const.fun_mul
          (((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp hvel0_an)
      · exact ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp (huN0_an 0)
      · exact ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp (huN0_an 1)
    exact (haK_an.fun_mul (hk_an0.pow 4)).fun_mul hdet_an
  have hDfn0 : Dfn 0 = 1 := by
    simp only [Dfn, Dval, Bool.false_eq_true, ite_false, hk0_eq false 0 iN hiN0]
    exact huN0_cal false 0 iN hiN0
  have hDval_const : ∀ x ∈ B₃, AtlasInChart O (ℓ x false 0) iN →
      ∀ a ζ i, AtlasInChart O (ℓ x a ζ) i → Dval x a ζ i = Dfn x := by
    intro x hx hiNx a ζ i hi
    have hsec := (hmark1 x (hB₃_sub1 hx)).2.1
    have hcal_x := (hcal2 x (hB₃_sub2 hx)).2
    have hD_chart : ∀ b w i₁ i₂, AtlasInChart O (ℓ x b w) i₁ → AtlasInChart O (ℓ x b w) i₂ →
        Dval x b w i₁ = Dval x b w i₂ := by
      intro b w i₁ i₂ hi1 hi2
      have hmemO := obx3_atlasCoord_mem_O hA hi1 hi2
      have hlam_ne : lam i₁ i₂ (atlasCoord φ (ℓ x b w) i₁) ≠ 0 := obx3_lam_ne_zero hA hLB hmemO
      have hv := hvel_tr b x w i₁ i₂ hx hi1 hi2
      have hu0 := (hsec 0).2.1 b w i₁ i₂ (by simpa only [Matrix.mulVec_zero, add_zero] using hi1)
        (by simpa only [Matrix.mulVec_zero, add_zero] using hi2)
      have hu1 := (hsec 1).2.1 b w i₁ i₂ (by simpa only [Matrix.mulVec_zero, add_zero] using hi1)
        (by simpa only [Matrix.mulVec_zero, add_zero] using hi2)
      simp only [Matrix.mulVec_zero, add_zero] at hu0 hu1
      have hk_tr := hcal_x.2.1 b w i₁ i₂ hi1 hi2
      have haK_eq := haK_tr i₁ i₂ _ hmemO
      simp only [Dval, ← obx3_atlasCoord_trans hA hi1 hi2, hk_tr, hv, hu0, hu1,
        ← Matrix.mulVec_smul, obx3_det_mulVec]
      calc aK i₁ (atlasCoord φ (ℓ x b w) i₁) * k x b w i₁ ^ 4 *
            (Matrix.of ![(if b then (1 : ℂ) else -1) • curveVel φ (ℓ x) b w i₁,
              uN x 0 b w i₁, uN x 1 b w i₁]).det
          = (lam i₁ i₂ (atlasCoord φ (ℓ x b w) i₁) ^ 4 * aK i₁ (atlasCoord φ (ℓ x b w) i₁)) *
            ((lam i₁ i₂ (atlasCoord φ (ℓ x b w) i₁))⁻¹ * k x b w i₁) ^ 4 *
            (Matrix.of ![(if b then (1 : ℂ) else -1) • curveVel φ (ℓ x) b w i₁,
              uN x 0 b w i₁, uN x 1 b w i₁]).det := by field_simp [hlam_ne]
        _ = (aK i₂ (φ i₁ i₂ (atlasCoord φ (ℓ x b w) i₁)) *
            (transJac (φ i₁ i₂) (atlasCoord φ (ℓ x b w) i₁)).det) *
            ((lam i₁ i₂ (atlasCoord φ (ℓ x b w) i₁))⁻¹ * k x b w i₁) ^ 4 *
            (Matrix.of ![(if b then (1 : ℂ) else -1) • curveVel φ (ℓ x) b w i₁,
              uN x 0 b w i₁, uN x 1 b w i₁]).det := by rw [← haK_eq]
        _ = aK i₂ (φ i₁ i₂ (atlasCoord φ (ℓ x b w) i₁)) *
            ((lam i₁ i₂ (atlasCoord φ (ℓ x b w) i₁))⁻¹ * k x b w i₁) ^ 4 *
            ((Matrix.of ![(if b then (1 : ℂ) else -1) • curveVel φ (ℓ x) b w i₁,
              uN x 0 b w i₁, uN x 1 b w i₁]).det *
              (transJac (φ i₁ i₂) (atlasCoord φ (ℓ x b w) i₁)).det) := by ring
    let gN : ℂ → ℂ := fun w => Dval x false w (ℓ x false w).1
    let gS : ℂ → ℂ := fun w => Dval x true w (ℓ x true w).1
    have hg_diff : ∀ b : Bool, Differentiable ℂ (fun w => Dval x b w (ℓ x b w).1) := by
      intro b w₀
      let i₀ := (ℓ x b w₀).1
      have hi₀ : AtlasInChart O (ℓ x b w₀) i₀ := hown_chart x hx b w₀
      have hc : AnalyticAt ℂ (fun w : ℂ => (x, w)) w₀ := analyticAt_const.prod analyticAt_id
      have hFw_an : AnalyticAt ℂ (fun w : ℂ => atlasCoord φ (ℓ x b w) i₀) w₀ :=
        (hF_an b i₀ (x, w₀) ⟨hx, hi₀⟩).comp
          (g := fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 b p.2) i₀)
          (f := fun w : ℂ => (x, w)) hc
      have haK_w : AnalyticAt ℂ (fun w => aK i₀ (atlasCoord φ (ℓ x b w) i₀)) w₀ := by
        have hU : atlasCoord φ (ℓ x b w₀) i₀ ∈ U i₀ := by
          have hmem := obx3_atlasCoord_mem_O hA hi₀ hi₀; rwa [(hA.2.2.1 _).1] at hmem
        exact (hOsg (Fin 3 → ℂ) (U i₀) (aK i₀) (hA.1 i₀) (haK_diff i₀).1 _ hU).comp
          (g := aK i₀) (f := fun w : ℂ => atlasCoord φ (ℓ x b w) i₀) hFw_an
      have hk_w : AnalyticAt ℂ (fun w => k x b w i₀) w₀ :=
        (hk_an b i₀ (x, w₀) ⟨hx, hi₀⟩).comp
          (g := fun p : MPt × ℂ => k p.1 b p.2 i₀) (f := fun w : ℂ => (x, w)) hc
      have hvel_w : AnalyticAt ℂ (fun w => curveVel φ (ℓ x) b w i₀) w₀ :=
        (hvel_an b i₀ (x, w₀) ⟨hx, hi₀⟩).comp
          (g := fun p : MPt × ℂ => curveVel φ (ℓ p.1) b p.2 i₀) (f := fun w : ℂ => (x, w)) hc
      have huN_w : ∀ A, AnalyticAt ℂ (fun w => uN x A b w i₀) w₀ := fun A =>
        (huN_an A b i₀ (x, w₀) ⟨hx, hi₀⟩).comp
          (g := fun p : MPt × ℂ => uN p.1 A b p.2 i₀) (f := fun w : ℂ => (x, w)) hc
      have hdet_w : AnalyticAt ℂ (fun w =>
          (Matrix.of ![(if b then (1 : ℂ) else -1) • curveVel φ (ℓ x) b w i₀,
            uN x 0 b w i₀, uN x 1 b w i₀]).det) w₀ := by
        refine AnalyticMatrixInverse.analyticAt_det _ fun r c => ?_
        fin_cases r
        · exact analyticAt_const.fun_mul
            (((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp hvel_w)
        · exact ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp (huN_w 0)
        · exact ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp (huN_w 1)
      have hev : (fun w => Dval x b w (ℓ x b w).1) =ᶠ[𝓝 w₀] fun w => Dval x b w i₀ := by
        have hct : ContinuousAt (fun w : ℂ => (x, w)) w₀ := continuousAt_const.prodMk continuousAt_id
        filter_upwards [hct.preimage_mem_nhds ((hS3_open b i₀).mem_nhds ⟨hx, hi₀⟩)] with w hw
        exact hD_chart b w (ℓ x b w).1 i₀ (hown_chart x hx b w) hw.2
      exact (((haK_w.fun_mul (hk_w.pow 4)).fun_mul hdet_w).congr hev.symm).differentiableAt
    have hoverlap : ∀ w : ℂ, w ≠ 0 → gN w = gS w⁻¹ := by
      intro w hw0
      let j := (ℓ x false w).1
      have hj : AtlasInChart O (ℓ x false w) j := hown_chart x hx false w
      have hsame := (hmark1 x (hB₃_sub1 hx)).1.1 false w true w⁻¹
        (Or.inr ⟨by decide, hw0, rfl⟩)
      have ⟨hj', hcoord⟩ := obx3_atlasSame_inChart hA hsame hj
      rw [show gN w = Dval x false w j from rfl,
        show gS w⁻¹ = Dval x true w⁻¹ j from
          hD_chart true w⁻¹ (ℓ x true w⁻¹).1 j (hown_chart x hx true w⁻¹) hj']
      have hv := hvel_p1 x w j hx hw0 hj
      have hu0 := (hsec 0).2.2 w j hw0 (by simpa only [Matrix.mulVec_zero, add_zero] using hj)
        (by simpa only [Matrix.mulVec_zero, add_zero] using hj')
      have hu1 := (hsec 1).2.2 w j hw0 (by simpa only [Matrix.mulVec_zero, add_zero] using hj)
        (by simpa only [Matrix.mulVec_zero, add_zero] using hj')
      have hk_ov := hcal_x.2.2.1 w j hw0 hj hj'
      simp only [Dval, Bool.false_eq_true, ite_false, ite_true, ← hcoord, hk_ov, hv, hu0, hu1,
        zpow_neg_one, smul_smul, one_smul]
      have hneg : (-1 : ℂ) * -(w ^ 2)⁻¹ = (w ^ 2)⁻¹ := by ring
      rw [hneg, obx3_det_smul_rows, mul_pow]
      field_simp [hw0]
    have hgN_const : ∀ w : ℂ, gN w = gN 0 := by
      intro w
      have hpoly := hPoly 0 gN gS (hg_diff false) (hg_diff true).continuous
        (fun z hz => by simpa only [pow_zero, one_mul] using hoverlap z hz) w
      simpa only [Nat.zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
        iteratedDeriv_zero, one_mul, pow_zero, mul_one] using hpoly
    have hgN0 : gN 0 = Dfn x :=
      hD_chart false 0 (ℓ x false 0).1 iN (hown_chart x hx false 0) hiNx
    rw [hD_chart a ζ i (ℓ x a ζ).1 hi (hown_chart x hx a ζ)]
    cases a
    · exact (hgN_const ζ).trans hgN0
    · by_cases hζ : ζ = 0
      · subst hζ
        have heq_punc : gS =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => gN 0 := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have h1 := hoverlap w⁻¹ (inv_ne_zero hw)
          rw [inv_inv] at h1
          rw [← h1, hgN_const w⁻¹]
        have hval := tendsto_nhds_unique
          ((hg_diff true).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' heq_punc.symm)
        exact hval.trans hgN0
      · have h1 := hoverlap ζ⁻¹ (inv_ne_zero hζ)
        rw [inv_inv] at h1
        change gS ζ = Dfn x
        rw [← h1, hgN_const ζ⁻¹, hgN0]
  -- Take local square root sfn(x) = sq(Dfn x).
  obtain ⟨δ, sq, hδ_pos, _hδ_le, hsq1, hsq_an, hsq_prop⟩ :=
    hRoot 2 (by norm_num) (1 / 4) (by norm_num)
  let sfn : MPt → ℂ := fun x => sq (Dfn x)
  let E : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ := fun x => (sfn x)⁻¹ • E₀ x
  let u_phys : MPt → FixedTangent.SpinIndex → Bool → ℂ → ι → Fin 3 → ℂ :=
    fun x A a ζ i => (sfn x)⁻¹ • uN x A a ζ i
  let g : MetricField := fun x => ((E x)⁻¹).transpose * FixedTangent.metric * (E x)⁻¹
  have hsfn0 : sfn 0 = 1 := by simp only [sfn, hDfn0, hsq1]
  have hE0 : E 0 = 1 := by simp only [E, hsfn0, inv_one, one_smul, hE₀_0]
  have hE0_det : (E 0).det ≠ 0 := by rw [hE0, Matrix.det_one]; exact one_ne_zero
  have hsfn_an0 : AnalyticAt ℂ sfn 0 :=
    AnalyticAt.comp_of_eq (hsq_an 1 (Metric.mem_ball_self hδ_pos)) hDfn_an hDfn0
  have hE_an0 : ∀ i j, AnalyticAt ℂ (fun x => E x i j) 0 := by
    intro i j
    exact (hsfn_an0.fun_inv (by rw [hsfn0]; exact one_ne_zero)).fun_mul
      (hE₀_an i j 0 (Metric.mem_ball_self hr₁_pos))
  have hB_ev : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ B₃ ∧ AtlasInChart O (ℓ x false 0) iN ∧
      Dfn x ∈ Metric.ball (1 : ℂ) δ ∧ sfn x ≠ 0 ∧
      AnalyticAt ℂ (fun y => (sfn y)⁻¹) x ∧
      (E x).det ≠ 0 ∧ (∀ i j, AnalyticAt ℂ (fun y => E y i j) x) ∧
      (∀ i j, AnalyticAt ℂ (fun y => (E y)⁻¹ i j) x) := by
    have h1 := Metric.ball_mem_nhds (0 : MPt) hr₃_pos
    have h1b : ∀ᶠ x in 𝓝 (0 : MPt), (x, (0 : ℂ)) ∈ S3 false iN :=
      (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        ((hS3_open false iN).mem_nhds ⟨h0B₃, hiN0⟩)
    have h2 : ∀ᶠ x in 𝓝 (0 : MPt), Dfn x ∈ Metric.ball (1 : ℂ) δ :=
      hDfn_an.continuousAt.preimage_mem_nhds (by rw [hDfn0]; exact Metric.ball_mem_nhds 1 hδ_pos)
    have h3 : ∀ᶠ x in 𝓝 (0 : MPt), sfn x ≠ 0 :=
      hsfn_an0.continuousAt.eventually_ne (by rw [hsfn0]; exact one_ne_zero)
    have h4 : ∀ᶠ x in 𝓝 (0 : MPt), AnalyticAt ℂ (fun y => (sfn y)⁻¹) x :=
      (hsfn_an0.fun_inv (by rw [hsfn0]; exact one_ne_zero)).eventually_analyticAt
    have h5 : ∀ᶠ x in 𝓝 (0 : MPt), (E x).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det E hE_an0).continuousAt.eventually_ne hE0_det
    have h6 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ i j, AnalyticAt ℂ (fun y => E y i j) x :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => (hE_an0 i j).eventually_analyticAt
    have h7 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ i j, AnalyticAt ℂ (fun y => (E y)⁻¹ i j) x :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (AnalyticMatrixInverse.analyticAt_inverse_component E hE_an0 hE0_det i j).eventually_analyticAt
    filter_upwards [h1, h1b, h2, h3, h4, h5, h6, h7] with x hx1 hx1b hx2 hx3 hx4 hx5 hx6 hx7
    exact ⟨hx1, hx1b.2, hx2, hx3, hx4, hx5, hx6, hx7⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hB_ev
  let B : Set MPt := Metric.ball (0 : MPt) r
  have hB_sub3 : B ⊆ B₃ := fun x hx => (hr_sub hx).1
  refine ⟨r, g, E, u_phys, k, hr_pos, ?_, ?_, ?_, ?_, ?_, hE0, ?_, ?_, hk0_eq, ?_, ?_⟩
  · intro a p hp; exact hℓ_hol a p ⟨hB_sub3 hp.1, hp.2⟩
  · intro i j x hx
    have hinv_an := (hr_sub hx).2.2.2.2.2.2.2
    simp only [g, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.analyticAt_fun_sum _ fun c _ => ?_
    exact (Finset.analyticAt_fun_sum _ fun d _ =>
      (hinv_an d i).fun_mul analyticAt_const).fun_mul (hinv_an c j)
  · intro x _ i j
    have hsym : (g x).transpose = g x := by
      have hmT : FixedTangent.metric.transpose = FixedTangent.metric := by
        ext a b; exact FixedTangent.metric_symmetric b a
      simp only [g, Matrix.transpose_mul, Matrix.transpose_transpose, hmT, Matrix.mul_assoc]
    exact congrFun (congrFun hsym j) i
  · have h1inv : (1 : Matrix FixedTangent.Index FixedTangent.Index ℂ)⁻¹ = 1 := by
      rw [← Matrix.mul_one (1⁻¹), Matrix.nonsing_inv_mul _ (by rw [Matrix.det_one]; exact isUnit_one)]
    simp only [g, hE0, h1inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · intro i j x hx; exact (hr_sub hx).2.2.2.2.2.2.1 i j
  · intro x hx
    have hunit : IsUnit (E x).det := isUnit_iff_ne_zero.mpr (hr_sub hx).2.2.2.2.2.1
    refine ⟨hunit, ?_⟩
    have hlinv : (E x)⁻¹ * E x = 1 := Matrix.nonsing_inv_mul (E x) hunit
    have hT : (E x).transpose * ((E x)⁻¹).transpose = 1 := by
      rw [← Matrix.transpose_mul, hlinv, Matrix.transpose_one]
    calc (E x).transpose * g x * E x
        = ((E x).transpose * ((E x)⁻¹).transpose) * FixedTangent.metric * ((E x)⁻¹ * E x) := by
            simp only [g, Matrix.mul_assoc]
      _ = FixedTangent.metric := by rw [hT, hlinv, Matrix.one_mul, Matrix.mul_one]
  · intro x hx
    have hx3 := hB_sub3 hx
    have hD_in := (hr_sub hx).2.2.1
    have hs_ne : sfn x ≠ 0 := (hr_sub hx).2.2.2.1
    have hs_sq : sfn x ^ 2 = Dfn x := (hsq_prop _ hD_in).1
    have hmark0 := (hmark1 x (hB₃_sub1 hx3)).2
    have hm0_eq : (fun y => ℓ (x + (E x).mulVec y)) 0 = ℓ x := by
      simp only [Matrix.mulVec_zero, add_zero]
    refine ⟨(hmark1 x (hB₃_sub1 hx3)).1, ?_, (hcal2 x (hB₃_sub2 hx3)).2, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro A
        rw [hm0_eq]
        have hsec := hmark0.1 A
        simp only [Matrix.mulVec_zero, add_zero] at hsec
        refine ⟨fun a i => (hsec.1 a i).const_smul (sfn x)⁻¹,
          fun a ζ i j hi hj => by simp only [u_phys, hsec.2.1 a ζ i j hi hj, Matrix.mulVec_smul],
          fun ζ i hζ hi hi' => by
            dsimp only [u_phys]
            rw [hsec.2.2 ζ i hζ hi hi']
            exact smul_comm _ _ _⟩
      · intro a ζ j hj
        rw [hm0_eq] at hj ⊢
        have hdet0 : (Matrix.of ![curveVel φ (ℓ x) a ζ j, uN x 0 a ζ j, uN x 1 a ζ j]).det ≠ 0 :=
          (obx3_det_ne_zero_iff_li _ _ _).mpr
            (by simpa only [Matrix.mulVec_zero, add_zero] using
              hmark0.2.1 a ζ j (by simpa only [Matrix.mulVec_zero, add_zero] using hj))
        have hdet_s : (Matrix.of ![curveVel φ (ℓ x) a ζ j, u_phys x 0 a ζ j, u_phys x 1 a ζ j]).det ≠ 0 := by
          have heq := obx3_det_smul_rows 1 (sfn x)⁻¹ (sfn x)⁻¹
            (curveVel φ (ℓ x) a ζ j) (uN x 0 a ζ j) (uN x 1 a ζ j)
          simp only [one_smul, one_mul] at heq
          change (Matrix.of ![curveVel φ (ℓ x) a ζ j, (sfn x)⁻¹ • uN x 0 a ζ j,
            (sfn x)⁻¹ • uN x 1 a ζ j]).det ≠ 0
          rw [heq]
          exact mul_ne_zero (mul_ne_zero (inv_ne_zero hs_ne) (inv_ne_zero hs_ne)) hdet0
        exact (obx3_det_ne_zero_iff_li _ _ _).mp hdet_s
      · intro v a ζ j hj
        rw [hm0_eq] at hj ⊢
        obtain ⟨t, ht⟩ := hmark0.2.2 v a ζ j (by simpa only [Matrix.mulVec_zero, add_zero] using hj)
        simp only [Matrix.mulVec_zero, add_zero] at ht
        have hchain : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + (E x).mulVec (s • v)) a ζ) j) 0 =
            (sfn x)⁻¹ • deriv (fun s : ℂ => atlasCoord φ (ℓ (x + (E₀ x).mulVec (s • v)) a ζ) j) 0 := by
          have h1 : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + (E x).mulVec (s • v)) a ζ) j) 0 =
              deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • (E x).mulVec v) a ζ) j) 0 := by
            congr 1; funext s; rw [Matrix.mulVec_smul]
          have h2 : deriv (fun s : ℂ => atlasCoord φ (ℓ (x + (E₀ x).mulVec (s • v)) a ζ) j) 0 =
              deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • (E₀ x).mulVec v) a ζ) j) 0 := by
            congr 1; funext s; rw [Matrix.mulVec_smul]
          rw [h1, h2, hdir_eq a j x ζ _ hx3 hj, hdir_eq a j x ζ _ hx3 hj]
          have hpair : ((E x).mulVec v, (0 : ℂ)) = (sfn x)⁻¹ • ((E₀ x).mulVec v, (0 : ℂ)) := by
            ext <;> simp [E, Matrix.smul_mulVec]
          rw [hpair, map_smul]
        refine ⟨(sfn x)⁻¹ * t, ?_⟩
        rw [hchain]
        have hsum_s : ∑ A, (∑ A', v (A, A') * p1LinearCoeff a ζ A') • u_phys x A a ζ j =
            (sfn x)⁻¹ • ∑ A, (∑ A', v (A, A') * p1LinearCoeff a ζ A') • uN x A a ζ j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          exact smul_comm _ (sfn x)⁻¹ (uN x A a ζ j)
        rw [hsum_s, ← smul_sub, ht, smul_smul]
    · intro a ζ i hi
      rw [hm0_eq] at hi ⊢
      have hD := hDval_const x hx3 (hr_sub hx).2.1 a ζ i hi
      have hdet_s : (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ i,
          u_phys x 0 a ζ i, u_phys x 1 a ζ i]).det =
          (sfn x)⁻¹ * (sfn x)⁻¹ *
            (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ i,
              uN x 0 a ζ i, uN x 1 a ζ i]).det := by
        simpa only [one_smul, one_mul, u_phys] using obx3_det_smul_rows 1 (sfn x)⁻¹ (sfn x)⁻¹
          ((if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ i) (uN x 0 a ζ i) (uN x 1 a ζ i)
      rw [hdet_s]
      calc aK i (atlasCoord φ (ℓ x a ζ) i) * k x a ζ i ^ 4 *
            ((sfn x)⁻¹ * (sfn x)⁻¹ *
              (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ i,
                uN x 0 a ζ i, uN x 1 a ζ i]).det)
          = (sfn x ^ 2)⁻¹ * Dval x a ζ i := by simp only [Dval]; field_simp [hs_ne]
        _ = (Dfn x)⁻¹ * Dfn x := by rw [hs_sq, hD]
        _ = 1 := inv_mul_cancel₀ (by rw [← hs_sq]; exact pow_ne_zero 2 hs_ne)
  · intro a i p hp
    exact (hk_an a i p ⟨hB_sub3 hp.1, hp.2⟩).differentiableAt.differentiableWithinAt
  · intro A a i p hp
    have hs_an : AnalyticAt ℂ (fun q : MPt × ℂ => (sfn q.1)⁻¹) p :=
      ((hr_sub hp.1).2.2.2.2.1).comp analyticAt_fst
    exact (hs_an.smul (huN_an A a i p ⟨hB_sub3 hp.1, hp.2⟩)).differentiableAt.differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
