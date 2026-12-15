module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_ray_to_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_schwarzian_ricci_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_clock_schwarzian
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_comparison_frame_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_7_d78_ray_to_affine_v1`

Proves the forward ray-to-affine construction (`𝔖_Λ → ℭ_Λ`, `eq:gg-affine-from-section`) and the
induced calibrated affine comparison `CalibratedAffineHom` matching `IsProp81ChartComparison`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualCoordinateCalculus
open scoped Topology BigOperators Matrix

/-! ### Part 4: Forward Ray-to-Affine Realization (`𝔖_Λ → ℭ_Λ`) and Induced Comparisons -/

private lemma d78_atlas_c_ne_zero {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ} (hAt : IsHoloAtlas 5 U O phi)
    (hLB : IsHoloLineBundle U O phi c) {i j : ι} {y : Fin 5 → ℂ} (hy : y ∈ O i j) :
    c i j y ≠ 0 := by
  have hji : phi i j y ∈ O j i := hAt.2.2.2.2.1 i j hy
  have hcoc := hLB.2.2 i j i y hy hji
  have h1 : c i i y = 1 := hLB.2.1 i y ((hAt.2.1 i j).2 hy)
  rw [h1] at hcoc
  exact right_ne_zero_of_mul_eq_one hcoc

private lemma d78_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phi : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAt : IsHoloAtlas n U O phi) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phi p q) :
    AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma d78_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phi : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAt : IsHoloAtlas n U O phi) {p q r : ι × (Fin n → ℂ)}
    (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hcoc.1, by rw [← hcoc.2, h1.2]; exact h2.2⟩

private lemma d78_atlasCoord_overlap {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phi : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAt : IsHoloAtlas n U O phi) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma d78_atlasInChart_of_same {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phi : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAt : IsHoloAtlas n U O phi) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phi p q) {i : ι}
    (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord phi q i = atlasCoord phi p i := by
  have hs := d78_atlasSame_symm hAt h
  have hcoc := hAt.2.2.2.2.2.2.1 q.1 p.1 i q.2 hs.1 (by rw [hs.2]; exact hi)
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hcoc.2, hs.2]⟩

private lemma d78_atlas_restrict {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hAt : IsHoloAtlas 5 U O phi) (V' : ι → Set (Fin 5 → ℂ))
    (hV' : ∀ i, IsOpen (V' i) ∧ V' i ⊆ U i) :
    let O' : ι → ι → Set (Fin 5 → ℂ) := fun i j => O i j ∩ V' i ∩ (phi i j) ⁻¹' V' j
    IsHoloAtlas 5 V' O' phi := by
  intro O'
  refine ⟨fun i => (hV' i).1, fun i j => ⟨?_, fun y hy => hy.1.2⟩, fun i => ⟨?_, fun x hx => hAt.2.2.1 i |>.2 x ((hV' i).2 hx)⟩,
    fun i j => (hAt.2.2.2.1 i j).mono (fun y hy => hy.1.1), fun i j y hy => ?_,
    fun i j y hy => hAt.2.2.2.2.2.1 i j y hy.1.1, fun i j l y hy1 hy2 => ?_, fun i j x hx y hy hseq => ?_⟩
  · have hopen1 : IsOpen (O i j ∩ (phi i j) ⁻¹' V' j) :=
      (hAt.2.2.2.1 i j).continuousOn.isOpen_inter_preimage (hAt.2.1 i j).1 (hV' j).1
    have heq : O' i j = (O i j ∩ (phi i j) ⁻¹' V' j) ∩ V' i := by
      ext z; simp only [O', Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [heq]; exact hopen1.inter (hV' i).1
  · ext y
    simp only [O', Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro h; exact h.1.2
    · intro hy
      have hyU : y ∈ U i := (hV' i).2 hy
      exact ⟨⟨by rw [(hAt.2.2.1 i).1]; exact hyU, hy⟩, by rw [(hAt.2.2.1 i).2 y hyU]; exact hy⟩
  · refine ⟨⟨hAt.2.2.2.2.1 i j hy.1.1, hy.2⟩, ?_⟩
    show phi j i (phi i j y) ∈ V' i
    rw [hAt.2.2.2.2.2.1 i j y hy.1.1]
    exact hy.1.2
  · have hcoc := hAt.2.2.2.2.2.2.1 i j l y hy1.1.1 hy2.1.1
    refine ⟨⟨⟨hcoc.1, hy1.1.2⟩, ?_⟩, hcoc.2⟩
    show phi i l y ∈ V' l
    rw [← hcoc.2]; exact hy2.2
  · rcases hseq with ⟨s, hs, hsx, hsy⟩
    have hH := hAt.2.2.2.2.2.2.2 i j x ((hV' i).2 hx) y ((hV' j).2 hy)
      ⟨s, fun m => (hs m).1.1, hsx, hsy⟩
    exact ⟨⟨⟨hH.1, hx⟩, by show phi i j x ∈ V' j; rw [hH.2]; exact hy⟩, hH.2⟩

private lemma d78_contact_restrict {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {alpha : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    (hCon : IsHoloContact U O phi alpha c) (V' : ι → Set (Fin 5 → ℂ))
    (hV' : ∀ i, IsOpen (V' i) ∧ V' i ⊆ U i) :
    let O' : ι → ι → Set (Fin 5 → ℂ) := fun i j => O i j ∩ V' i ∩ (phi i j) ⁻¹' V' j
    IsHoloContact V' O' phi alpha c := by
  intro O'
  refine ⟨⟨fun i j => (hCon.1.1 i j).mono (fun y hy => hy.1.1),
      fun i x hx => hCon.1.2.1 i x ((hV' i).2 hx),
      fun i j l x hx1 hx2 => hCon.1.2.2 i j l x hx1.1.1 hx2.1.1⟩,
    fun i => (hCon.2.1 i).mono (hV' i).2,
    fun i x hx => hCon.2.2.1 i x ((hV' i).2 hx),
    fun i x hx => hCon.2.2.2.1 i x ((hV' i).2 hx),
    fun i j x hx => hCon.2.2.2.2 i j x hx.1.1⟩

private lemma d78_sky_covered_by_open {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {alpha : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    (hInc : IsSkyIncidence U O phi alpha c Q) (V' : ι → Set (Fin 5 → ℂ))
    (hV'open : ∀ i, IsOpen (V' i))
    (hSat : ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
      atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ V' i) :
    ∃ W ∈ 𝓝 (0 : MPt), ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ j : ι, AtlasInChart O (Q x ab1 ab2 z) j ∧ atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j := by
  obtain ⟨W_inc, hW_inc, hWhol⟩ := hInc.2.2.1
  have hQuad : ∀ ab1 ab2 : Bool, ∃ W ∈ 𝓝 (0 : MPt), ∀ x ∈ W,
      ∀ z ∈ (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1),
        ∃ j : ι, AtlasInChart O (Q x ab1 ab2 z) j ∧ atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j := by
    intro ab1 ab2
    let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
    have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
    have hpt : ∀ z0 ∈ K, ∃ (Wx : Set MPt) (Uz : Set (ℂ × ℂ)) (j : ι),
        Wx ∈ 𝓝 (0 : MPt) ∧ IsOpen Uz ∧ z0 ∈ Uz ∧
        ∀ x ∈ Wx, ∀ z ∈ Uz, AtlasInChart O (Q x ab1 ab2 z) j ∧ atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j := by
      intro z0 _
      obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol ab1 ab2 (0, z0) ⟨mem_of_mem_nhds hW_inc, Set.mem_univ z0⟩
      have hmemV : atlasCoord phi (Q 0 ab1 ab2 z0) j ∈ V' j := hSat ab1 ab2 z0 j hNearJ.self_of_nhds
      have hEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z0),
          AtlasInChart O (Q p.1 ab1 ab2 p.2) j ∧ atlasCoord phi (Q p.1 ab1 ab2 p.2) j ∈ V' j := by
        filter_upwards [hNearJ, hDiffJ.continuousAt.preimage_mem_nhds ((hV'open j).mem_nhds hmemV)]
          with p hp1 hp2
        exact ⟨hp1, hp2⟩
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hEv
      obtain ⟨P1, hP1, P2, hP2, hProd⟩ := hEv
      obtain ⟨Uz, hUzSub, hUzOpen, hz0Uz⟩ := mem_nhds_iff.mp hP2
      exact ⟨{x | P1 x}, Uz, j, hP1, hUzOpen, hz0Uz, fun x hx z hz => hProd hx (hUzSub hz)⟩
    choose Wx Uz jW hWx hUzOpen hz0Uz hCov using hpt
    obtain ⟨t, htCov⟩ := hK.elim_finite_subcover
      (fun p : K => Uz p.1 p.2)
      (fun p => hUzOpen p.1 p.2)
      (fun z0 hz0 => Set.mem_iUnion.mpr ⟨⟨z0, hz0⟩, hz0Uz z0 hz0⟩)
    refine ⟨⋂ p ∈ t, Wx p.1 p.2, ?_, ?_⟩
    · exact (Filter.biInter_mem t.finite_toSet).mpr fun p _ => hWx p.1 p.2
    · intro x hx z hz
      have hmem := htCov hz
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨p, hpt', hzUz⟩ := hmem
      have hxW : x ∈ Wx p.1 p.2 := Set.mem_iInter₂.mp hx p hpt'
      exact ⟨jW p.1 p.2, hCov p.1 p.2 x hxW z hzUz⟩
  choose Wq hWq hWqProp using hQuad
  refine ⟨(⋂ a : Bool, ⋂ b : Bool, Wq a b) ∩ {x | IsSkyAt O phi alpha c Q x}, ?_, ?_⟩
  · refine Filter.inter_mem ?_ hInc.2.2.2
    exact Filter.iInter_mem.mpr fun a => Filter.iInter_mem.mpr fun b => hWq a b
  · intro x ⟨hxW, hxSky⟩ ab1 ab2 z
    let p1 := p1Normal ab1 z.1
    let p2 := p1Normal ab2 z.2
    have hp1 : ‖p1.2‖ ≤ 1 := by
      unfold p1 p1Normal
      by_cases h : ‖z.1‖ ≤ 1
      · simp [h]
      · simp only [h, ite_false, norm_inv]
        have hgt : 1 < ‖z.1‖ := lt_of_not_ge h
        exact inv_le_one_of_one_le₀ (le_of_lt hgt)
    have hp2 : ‖p2.2‖ ≤ 1 := by
      unfold p2 p1Normal
      by_cases h : ‖z.2‖ ≤ 1
      · simp [h]
      · simp only [h, ite_false, norm_inv]
        have hgt : 1 < ‖z.2‖ := lt_of_not_ge h
        exact inv_le_one_of_one_le₀ (le_of_lt hgt)
    have hsame1 : P1Same ab1 z.1 p1.1 p1.2 := by
      unfold p1 p1Normal
      by_cases h : ‖z.1‖ ≤ 1
      · left; simp [h]
      · right
        have hnz : z.1 ≠ 0 := by intro hz; simp [hz] at h
        refine ⟨by simp [h], hnz, by simp [h]⟩
    have hsame2 : P1Same ab2 z.2 p2.1 p2.2 := by
      unfold p2 p1Normal
      by_cases h : ‖z.2‖ ≤ 1
      · left; simp [h]
      · right
        have hnz : z.2 ≠ 0 := by intro hz; simp [hz] at h
        refine ⟨by simp [h], hnz, by simp [h]⟩
    have hxab : x ∈ Wq p1.1 p2.1 := (Set.mem_iInter.mp (Set.mem_iInter.mp hxW p1.1) p2.1)
    obtain ⟨j, hjIn, hjV⟩ := hWqProp p1.1 p2.1 x hxab (p1.2, p2.2)
      ⟨mem_closedBall_zero_iff.mpr hp1, mem_closedBall_zero_iff.mpr hp2⟩
    have hAsame : AtlasSame O phi (Q x p1.1 p2.1 (p1.2, p2.2)) (Q x ab1 ab2 z) :=
      d78_atlasSame_symm hInc.1 (hxSky.1 ab1 ab2 z p1.1 p2.1 (p1.2, p2.2) ⟨hsame1, hsame2⟩)
    obtain ⟨hjIn', hjEq⟩ := d78_atlasInChart_of_same hInc.1 hAsame hjIn
    exact ⟨j, hjIn', by rwa [hjEq]⟩

private lemma d78_vec_ratio_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} (hD : IsOpen D) {u v : E → (Fin 6 → ℂ)} {s : E → ℂ}
    (hu : DifferentiableOn ℂ u D) (hv : DifferentiableOn ℂ v D)
    (hvne : ∀ y ∈ D, v y ≠ 0) (heq : ∀ y ∈ D, u y = s y • v y) :
    DifferentiableOn ℂ s D := by
  intro y hy
  obtain ⟨m, hm⟩ : ∃ m : Fin 6, v y m ≠ 0 := by
    by_contra hall
    apply hvne y hy
    funext m; by_contra h; exact hall ⟨m, h⟩
  have hvmD : DifferentiableAt ℂ (fun z => v z m) y :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).differentiableAt.comp y
      ((hv y hy).differentiableAt (hD.mem_nhds hy))
  have humD : DifferentiableAt ℂ (fun z => u z m) y :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).differentiableAt.comp y
      ((hu y hy).differentiableAt (hD.mem_nhds hy))
  have hEv : s =ᶠ[𝓝 y] fun z => u z m * (v z m)⁻¹ := by
    filter_upwards [hD.mem_nhds hy, hvmD.continuousAt.eventually_ne hm] with z hz hvmz
    have h1 := congrFun (heq z hz) m
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, mul_inv_cancel_right₀ hvmz]
  exact ((humD.mul (hvmD.fun_inv hm)).congr_of_eventuallyEq hEv).differentiableWithinAt

private lemma d78_normalProlongationLambda_of_einstein (Λ : ℂ) (g : MetricField)
    (hEin : IsMarkedEinsteinGerm Λ g) :
    normalProlongationLambda g (fun _ => 1) 0 = Λ := by
  have hg0 : g 0 = FixedTangent.metric := hEin.2.2.1
  have hsym0 : ∀ a b : Index, g 0 a b = g 0 b a := hEin.2.1.self_of_nhds
  have hdet0 : (g 0).det ≠ 0 := by
    rw [hg0]
    have h := congrArg Matrix.det FixedTangent.metric_mul_self
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
  have hRic0 : ∀ a b : Index, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) 0 a b = Λ * g 0 a b :=
    hEin.2.2.2.self_of_nhds
  have hGrad0 : normalGradient g (fun _ => (1 : ℂ)) 0 = 0 := by
    unfold normalGradient
    have h0 : (fun i : Index => fderiv ℂ (fun _ : MPt => (1 : ℂ)) 0 (Pi.single i 1)) = 0 := by
      funext i; simp
    rw [h0, Matrix.mulVec_zero]
  have hGrad0_all : normalGradient g (fun _ => (1 : ℂ)) = fun _ => (0 : MPt) := by
    funext y; unfold normalGradient
    have h0 : (fun i : Index => fderiv ℂ (fun _ : MPt => (1 : ℂ)) y (Pi.single i 1)) = 0 := by
      funext i; simp
    rw [h0, Matrix.mulVec_zero]
  have hLap0 : normalLaplacian g (fun _ => (1 : ℂ)) 0 = 0 := by
    unfold normalLaplacian normalCovariantDerivative
    rw [hGrad0_all]; simp [christoffelAction]
  have hScal : WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) 0 = 4 * Λ := by
    unfold WaveMetricGeometry.scalarCurvature
    change ∑ b : Index, ∑ c : Index, (g 0)⁻¹ b c * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) 0 b c = 4 * Λ
    have hsum : (∑ b : Index, ∑ c : Index, (g 0)⁻¹ b c * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) 0 b c) =
        Λ * ∑ b : Index, ∑ c : Index, (g 0)⁻¹ b c * g 0 c b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [hRic0 b c, hsym0 b c]; ring
    rw [hsum]
    have htr : (∑ b : Index, ∑ c : Index, (g 0)⁻¹ b c * g 0 c b) = (4 : ℂ) := by
      have hdiag : ∀ b : Index, (∑ c : Index, (g 0)⁻¹ b c * g 0 c b) = 1 := by
        intro b; change ((g 0)⁻¹ * g 0) b b = 1
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.one_apply_eq]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      norm_num
    rw [htr]; ring
  have hSch : ∀ a b : Index, normalSchouten g 0 a b = (Λ / 6) * g 0 a b := fun a b => by
    simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten, hRic0 a b, hScal]; ring
  have hSchTr : normalSchoutenTrace g 0 = 2 * Λ / 3 := by
    unfold normalSchoutenTrace normalSchoutenSharp
    simp only [Matrix.mul_apply, hSch]
    have hsum : (∑ i : Index, ∑ j : Index, (g 0)⁻¹ i j * ((Λ / 6) * g 0 j i)) =
        (Λ / 6) * ∑ i : Index, ∑ j : Index, (g 0)⁻¹ i j * g 0 j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    have htr : (∑ i : Index, ∑ j : Index, (g 0)⁻¹ i j * g 0 j i) = (4 : ℂ) := by
      have hdiag : ∀ i : Index, (∑ j : Index, (g 0)⁻¹ i j * g 0 j i) = 1 := by
        intro i; change ((g 0)⁻¹ * g 0) i i = 1
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.one_apply_eq]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      norm_num
    rw [htr]; ring
  unfold normalProlongationLambda normalProlongationRho
  rw [hLap0, hSchTr, hGrad0]
  simp [metricPair]; ring

private lemma d78_skyKod_exists_ne_zero {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {alpha : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {x : MPt}
    (hSky : IsSkyAt O phi alpha c Q x) (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι)
    (hi : AtlasInChart O (Q x ab1 ab2 z) i) :
    ∃ v : MPt, skyKod phi alpha Q x v ab1 ab2 z i ≠ 0 := by
  obtain ⟨s, hsSec, hsNz⟩ := hSky.2.2.2.1
  let f1 : Bool → ℂ → ℂ := fun a' z1 => if a' = ab1 then 1 else z1
  let f2 : Bool → ℂ → ℂ := fun b' z2 => if b' = ab2 then 1 else z2
  let s0 : Bool → Bool → ℂ × ℂ → ι → ℂ := fun a' b' z' j => f1 a' z'.1 * f2 b' z'.2 * s a' b' z' j
  have hs0 : IsSkyLineSection O phi c (Q x) 0 0 s0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a' b' j
      have hf1D : DifferentiableOn ℂ (fun z' : ℂ × ℂ => f1 a' z'.1) {z' | AtlasInChart O (Q x a' b' z') j} := by
        unfold f1; split_ifs
        · exact differentiableOn_const _
        · exact differentiableOn_fst
      have hf2D : DifferentiableOn ℂ (fun z' : ℂ × ℂ => f2 b' z'.2) {z' | AtlasInChart O (Q x a' b' z') j} := by
        unfold f2; split_ifs
        · exact differentiableOn_const _
        · exact differentiableOn_snd
      exact (hf1D.mul hf2D).mul (hsSec.1 a' b' j)
    · intro a' b' z' j k hj hk
      simp only [s0, hsSec.2.1 a' b' z' j k hj hk]; ring
    · intro b' z' j hz1 h1 h2
      simp only [s0, hsSec.2.2.1 b' z' j hz1 h1 h2, zpow_zero, one_mul, zpow_neg_one]
      have hfac : f1 false z'.1 * z'.1⁻¹ = f1 true z'.1⁻¹ := by
        cases ab1 <;> simp [f1, mul_inv_cancel₀ hz1]
      calc f1 false z'.1 * f2 b' z'.2 * (z'.1⁻¹ * s true b' (z'.1⁻¹, z'.2) j)
          = (f1 false z'.1 * z'.1⁻¹) * f2 b' z'.2 * s true b' (z'.1⁻¹, z'.2) j := by ring
        _ = f1 true z'.1⁻¹ * f2 b' z'.2 * s true b' (z'.1⁻¹, z'.2) j := by rw [hfac]
    · intro a' z' j hz2 h1 h2
      simp only [s0, hsSec.2.2.2 a' z' j hz2 h1 h2, zpow_zero, one_mul, zpow_neg_one]
      have hfac : f2 false z'.2 * z'.2⁻¹ = f2 true z'.2⁻¹ := by
        cases ab2 <;> simp [f2, mul_inv_cancel₀ hz2]
      calc f1 a' z'.1 * f2 false z'.2 * (z'.2⁻¹ * s a' true (z'.1, z'.2⁻¹) j)
          = f1 a' z'.1 * (f2 false z'.2 * z'.2⁻¹) * s a' true (z'.1, z'.2⁻¹) j := by ring
        _ = f1 a' z'.1 * f2 true z'.2⁻¹ * s a' true (z'.1, z'.2⁻¹) j := by rw [hfac]
  obtain ⟨v, hv⟩ := hSky.2.2.2.2.2.1 s0 hs0
  refine ⟨v, ?_⟩
  rw [← hv ab1 ab2 z i hi]
  simpa [s0, f1, f2] using hsNz ab1 ab2 z i hi

private lemma d78_opticalPotential_analyticAt (hOsg : T_holo_osgood)
    {Sgr : ℂ → Fin 2 → Fin 2 → ℂ} {D : Set ℂ} {u0 : ℂ}
    (hD : IsOpen D) (hu0 : u0 ∈ D) (hSdiff : DifferentiableOn ℂ Sgr D)
    (hdet : (matDeriv 1 Sgr u0).det ≠ 0) :
    AnalyticAt ℂ (opticalPotential Sgr) u0 := by
  have hSAn : ∀ a b : Fin 2, AnalyticAt ℂ (fun u => Sgr u a b) u0 := fun a b =>
    hOsg ℂ D (fun u => Sgr u a b) hD
      (fun u hu => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a)).differentiableAt.comp_differentiableWithinAt u
          (hSdiff u hu)) u0 hu0
  have hMatAn : ∀ n : ℕ, ∀ a b : Fin 2, AnalyticAt ℂ (fun u => matDeriv n Sgr u a b) u0 := by
    intro n a b
    have heq : (fun u => matDeriv n Sgr u a b) =ᶠ[𝓝 u0] iteratedDeriv n (fun u => Sgr u a b) := by
      have hSAn_all : AnalyticAt ℂ Sgr u0 := by
        have hdec : Sgr = fun u => ∑ i : Fin 2, ∑ j : Fin 2, Sgr u i j • Pi.single i (Pi.single j (1 : ℂ)) := by
          funext u i j
          fin_cases i <;> fin_cases j <;> simp [Finset.sum_apply, Pi.single_apply]
        rw [hdec]
        exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
          Finset.analyticAt_fun_sum Finset.univ fun j _ => (hSAn i j).smul analyticAt_const
      have hcomm : ∀ k : ℕ, ∀ u : ℂ, AnalyticAt ℂ Sgr u → iteratedDeriv k Sgr u a b = iteratedDeriv k (fun t => Sgr t a b) u := by
        intro k
        induction k with
        | zero => intro u _; simp [iteratedDeriv_zero]
        | succ k ih =>
          intro u hu
          have hEv : (fun t => iteratedDeriv k Sgr t a b) =ᶠ[𝓝 u] iteratedDeriv k (fun t => Sgr t a b) :=
            hu.eventually_analyticAt.mono fun t ht => ih t ht
          have hproj : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℂ => M a b)
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).comp
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a)) (iteratedDeriv k Sgr u) :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).hasFDerivAt.comp (iteratedDeriv k Sgr u)
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a).hasFDerivAt
          have hkAn : AnalyticAt ℂ (iteratedDeriv k Sgr) u := by
            clear hEv hproj ih
            induction k with
            | zero => simpa only [iteratedDeriv_zero] using hu
            | succ m ihm => simpa only [iteratedDeriv_succ] using ihm.deriv
          have h2 := hproj.comp_hasDerivAt u hkAn.differentiableAt.hasDerivAt
          have h2d : deriv (fun t => iteratedDeriv k Sgr t a b) u = deriv (iteratedDeriv k Sgr) u a b := h2.deriv
          rw [iteratedDeriv_succ, iteratedDeriv_succ, ← h2d, hEv.deriv_eq]
      exact hSAn_all.eventually_analyticAt.mono fun u hu => hcomm n u hu
    have hiterAn : AnalyticAt ℂ (iteratedDeriv n (fun u => Sgr u a b)) u0 := by
      clear heq
      induction n with
      | zero => simpa only [iteratedDeriv_zero] using hSAn a b
      | succ m ihm => simpa only [iteratedDeriv_succ] using ihm.deriv
    exact hiterAn.congr heq.symm
  have hDetAn : AnalyticAt ℂ (fun u => (matDeriv 1 Sgr u).det) u0 := by
    have heq : (fun u => (matDeriv 1 Sgr u).det) =
        fun u => matDeriv 1 Sgr u 0 0 * matDeriv 1 Sgr u 1 1 - matDeriv 1 Sgr u 0 1 * matDeriv 1 Sgr u 1 0 := by
      funext u; simp [Matrix.det_fin_two]
    rw [heq]
    exact ((hMatAn 1 0 0).mul (hMatAn 1 1 1)).sub ((hMatAn 1 0 1).mul (hMatAn 1 1 0))
  have hInvAn : ∀ a b : Fin 2, AnalyticAt ℂ (fun u => (matDeriv 1 Sgr u)⁻¹ a b) u0 := by
    intro a b
    have hEq : (fun u => (matDeriv 1 Sgr u)⁻¹ a b) =ᶠ[𝓝 u0]
        fun u => ((matDeriv 1 Sgr u).det)⁻¹ * (matDeriv 1 Sgr u).adjugate a b := by
      filter_upwards [hDetAn.continuousAt.eventually_ne hdet] with u hu
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    have hAdjAn : AnalyticAt ℂ (fun u => (matDeriv 1 Sgr u).adjugate a b) u0 := by
      fin_cases a <;> fin_cases b
      · have h : (fun u => (matDeriv 1 Sgr u).adjugate 0 0) = fun u => matDeriv 1 Sgr u 1 1 :=
          funext fun u => by simp [Matrix.adjugate_fin_two]
        simpa only [Fin.zero_eta, h] using hMatAn 1 1 1
      · have h : (fun u => (matDeriv 1 Sgr u).adjugate 0 1) = -fun u => matDeriv 1 Sgr u 0 1 :=
          funext fun u => by simp [Matrix.adjugate_fin_two]
        simpa only [Fin.zero_eta, Fin.mk_one, h] using (hMatAn 1 0 1).neg
      · have h : (fun u => (matDeriv 1 Sgr u).adjugate 1 0) = -fun u => matDeriv 1 Sgr u 1 0 :=
          funext fun u => by simp [Matrix.adjugate_fin_two]
        simpa only [Fin.zero_eta, Fin.mk_one, h] using (hMatAn 1 1 0).neg
      · have h : (fun u => (matDeriv 1 Sgr u).adjugate 1 1) = fun u => matDeriv 1 Sgr u 0 0 :=
          funext fun u => by simp [Matrix.adjugate_fin_two]
        simpa only [Fin.mk_one, h] using hMatAn 1 0 0
    exact ((hDetAn.inv hdet).mul hAdjAn).congr hEq.symm
  unfold opticalPotential matrixSchwarzian Matrix.trace Matrix.diag
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine (analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
    (hInvAn i j).mul (hMatAn 3 j i))).sub
    (analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (Finset.analyticAt_fun_sum Finset.univ fun j _ => (hInvAn i j).mul (hMatAn 2 j k)).mul
      (Finset.analyticAt_fun_sum Finset.univ fun j _ => (hInvAn k j).mul (hMatAn 2 j i))))

private lemma d78_scalar_second_chain {f g : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f (g u)) (hg : AnalyticAt ℂ g u) :
    iteratedDeriv 2 (f ∘ g) u =
      (deriv g u) ^ 2 * iteratedDeriv 2 f (g u) + iteratedDeriv 2 g u * deriv f (g u) := by
  have h1 : deriv (f ∘ g) =ᶠ[𝓝 u] fun t => deriv g t * deriv f (g t) := by
    filter_upwards [hg.eventually_analyticAt, hg.continuousAt hf.eventually_analyticAt] with t hgt hft
    have hc := deriv.scomp t hft.differentiableAt hgt.differentiableAt
    simpa only [smul_eq_mul] using hc
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h1.deriv_eq]
  have hd := hg.deriv.differentiableAt.hasDerivAt.mul
    (hf.deriv.differentiableAt.hasDerivAt.comp u hg.differentiableAt.hasDerivAt)
  have hdv : deriv (fun t => deriv g t * deriv f (g t)) u =
      deriv (deriv g) u * deriv f (g u) + deriv g u * (deriv (deriv f) (g u) * deriv g u) := hd.deriv
  rw [hdv]
  ring

private lemma d78_scalar_third_chain {f g : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f (g u)) (hg : AnalyticAt ℂ g u) :
    iteratedDeriv 3 (f ∘ g) u =
      (deriv g u) ^ 3 * iteratedDeriv 3 f (g u) +
      3 * deriv g u * iteratedDeriv 2 g u * iteratedDeriv 2 f (g u) +
      iteratedDeriv 3 g u * deriv f (g u) := by
  have h2 : iteratedDeriv 2 (f ∘ g) =ᶠ[𝓝 u]
      fun t => (deriv g t) ^ 2 * iteratedDeriv 2 f (g t) + iteratedDeriv 2 g t * deriv f (g t) := by
    filter_upwards [hg.eventually_analyticAt, hg.continuousAt hf.eventually_analyticAt] with t hgt hft
    exact d78_scalar_second_chain hft hgt
  rw [iteratedDeriv_succ, h2.deriv_eq]
  have hf2 : AnalyticAt ℂ (iteratedDeriv 2 f) (g u) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hf.deriv.deriv
  have hg2 : AnalyticAt ℂ (iteratedDeriv 2 g) u := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hg.deriv.deriv
  have hd1 := (hg.deriv.differentiableAt.hasDerivAt.pow 2).mul
    (hf2.differentiableAt.hasDerivAt.comp u hg.differentiableAt.hasDerivAt)
  have hd2 := hg2.differentiableAt.hasDerivAt.mul
    (hf.deriv.differentiableAt.hasDerivAt.comp u hg.differentiableAt.hasDerivAt)
  have hd := hd1.add hd2
  have hdv : deriv (fun t => deriv g t ^ 2 * iteratedDeriv 2 f (g t) + iteratedDeriv 2 g t * deriv f (g t)) u =
      ((2 : ℕ) * deriv g u ^ (2 - 1) * deriv (deriv g) u * iteratedDeriv 2 f (g u) +
        deriv g u ^ 2 * (deriv (iteratedDeriv 2 f) (g u) * deriv g u)) +
      (deriv (iteratedDeriv 2 g) u * deriv f (g u) +
        iteratedDeriv 2 g u * (deriv (deriv f) (g u) * deriv g u)) := hd.deriv
  rw [hdv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

private lemma d78_schwarzian_comp {f g : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f (g u)) (hg : AnalyticAt ℂ g u)
    (hdf : deriv f (g u) ≠ 0) (hdg : deriv g u ≠ 0) :
    scalarSchwarzian (f ∘ g) u =
      (deriv g u) ^ 2 * scalarSchwarzian f (g u) + scalarSchwarzian g u := by
  have h1 : deriv (f ∘ g) u = deriv g u * deriv f (g u) := by
    simpa only [smul_eq_mul] using deriv.scomp u hf.differentiableAt hg.differentiableAt
  have h2 := d78_scalar_second_chain hf hg
  have h3 := d78_scalar_third_chain hf hg
  unfold scalarSchwarzian
  rw [h1, h2, h3]
  field_simp [hdf, hdg]
  ring

private lemma d78_schwarzian_congr {f g : ℂ → ℂ} {u : ℂ} (h : f =ᶠ[𝓝 u] g) :
    scalarSchwarzian f u = scalarSchwarzian g u := by
  unfold scalarSchwarzian
  rw [h.deriv_eq, h.iteratedDeriv_eq 2, h.iteratedDeriv_eq 3]

private lemma d78_p57ProjectiveJet_derivs (tau0 v0 d0 w0 w : ℂ) (hden : 1 - d0 * (w - w0) ≠ 0) :
    let F : ℂ → ℂ := fun t => p57ProjectiveJet tau0 v0 d0 (t - w0)
    AnalyticAt ℂ F w ∧
    deriv F w = v0 / (1 - d0 * (w - w0)) ^ 2 ∧
    iteratedDeriv 2 F w = 2 * v0 * d0 / (1 - d0 * (w - w0)) ^ 3 ∧
    iteratedDeriv 3 F w = 6 * v0 * d0 ^ 2 / (1 - d0 * (w - w0)) ^ 4 := by
  intro F
  have hDenAn : ∀ t, 1 - d0 * (t - w0) ≠ 0 → AnalyticAt ℂ (fun s => 1 - d0 * (s - w0)) t := fun t _ =>
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  have hFAn : AnalyticAt ℂ F w :=
    analyticAt_const.add ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
      (hDenAn w hden) hden)
  have hdenDeriv : ∀ t : ℂ, HasDerivAt (fun s => 1 - d0 * (s - w0)) (-d0) t := fun t => by
    have h1 : HasDerivAt (fun s => 1 - d0 * (s - w0)) (-(d0 * 1)) t :=
      (((hasDerivAt_id' t).sub_const w0).const_mul d0).const_sub (1 : ℂ)
    simpa only [mul_one] using h1
  have hD1 : ∀ t, 1 - d0 * (t - w0) ≠ 0 → deriv F t = v0 / (1 - d0 * (t - w0)) ^ 2 := by
    intro t ht
    have hnum : HasDerivAt (fun s => v0 * (s - w0)) v0 t := by
      have h1 : HasDerivAt (fun s => v0 * (s - w0)) (v0 * 1) t :=
        ((hasDerivAt_id' t).sub_const w0).const_mul v0
      simpa only [mul_one] using h1
    have hq := (hnum.div (hdenDeriv t) ht).const_add tau0
    have hdv : deriv F t = (v0 * (1 - d0 * (t - w0)) - v0 * (t - w0) * -d0) / (1 - d0 * (t - w0)) ^ 2 := hq.deriv
    rw [hdv]
    field_simp [ht]
    ring
  have hEvDen : ∀ᶠ t in 𝓝 w, 1 - d0 * (t - w0) ≠ 0 :=
    (hDenAn w hden).continuousAt.eventually_ne hden
  have hD2 : ∀ t, 1 - d0 * (t - w0) ≠ 0 →
      iteratedDeriv 2 F t = 2 * v0 * d0 / (1 - d0 * (t - w0)) ^ 3 := by
    intro t ht
    have hEv : deriv F =ᶠ[𝓝 t] fun s => v0 / (1 - d0 * (s - w0)) ^ 2 :=
      ((hDenAn t ht).continuousAt.eventually_ne ht).mono fun s hs => hD1 s hs
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hEv.deriv_eq]
    have hpow := (hdenDeriv t).pow 2
    have hq := (hasDerivAt_const t v0).div hpow (pow_ne_zero 2 ht)
    have hdv : deriv (fun s => v0 / (1 - d0 * (s - w0)) ^ 2) t =
        (0 * (1 - d0 * (t - w0)) ^ 2 - v0 * ((2 : ℕ) * (1 - d0 * (t - w0)) ^ (2 - 1) * -d0)) /
          ((1 - d0 * (t - w0)) ^ 2) ^ 2 := hq.deriv
    rw [hdv]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [ht]
    ring
  have hD3 : iteratedDeriv 3 F w = 6 * v0 * d0 ^ 2 / (1 - d0 * (w - w0)) ^ 4 := by
    have hEv : iteratedDeriv 2 F =ᶠ[𝓝 w] fun s => 2 * v0 * d0 / (1 - d0 * (s - w0)) ^ 3 :=
      hEvDen.mono fun s hs => hD2 s hs
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2), hEv.deriv_eq]
    have hpow := (hdenDeriv w).pow 3
    have hq := (hasDerivAt_const w (2 * v0 * d0)).div hpow (pow_ne_zero 3 hden)
    have hdv : deriv (fun s => 2 * v0 * d0 / (1 - d0 * (s - w0)) ^ 3) w =
        (0 * (1 - d0 * (w - w0)) ^ 3 - 2 * v0 * d0 * ((3 : ℕ) * (1 - d0 * (w - w0)) ^ (3 - 1) * -d0)) /
          ((1 - d0 * (w - w0)) ^ 3) ^ 2 := hq.deriv
    rw [hdv]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    field_simp [hden]
    ring
  exact ⟨hFAn, hD1 w hden, hD2 w hden, hD3⟩

private lemma d78_p57ProjectiveJet_schwarzian (tau0 v0 d0 w0 w : ℂ) (hv0 : v0 ≠ 0)
    (hden : 1 - d0 * (w - w0) ≠ 0) :
    scalarSchwarzian (fun t => p57ProjectiveJet tau0 v0 d0 (t - w0)) w = 0 := by
  obtain ⟨_, h1, h2, h3⟩ := d78_p57ProjectiveJet_derivs tau0 v0 d0 w0 w hden
  unfold scalarSchwarzian
  rw [h1, h2, h3]
  field_simp [hv0, hden]
  ring

private lemma d78_linear_ode_unique_zero {r a : ℂ → ℂ} {w0 : ℂ}
    (hr : AnalyticAt ℂ r w0) (ha : AnalyticAt ℂ a w0) (hr0 : r w0 = 0)
    (hode : deriv r =ᶠ[𝓝 w0] fun w => a w * r w) :
    r =ᶠ[𝓝 w0] fun _ => (0 : ℂ) := by
  have hall : ∀ n : ℕ, ∀ b : ℂ → ℂ, AnalyticAt ℂ b w0 →
      iteratedDeriv n (fun w => b w * r w) w0 = 0 := by
    intro n
    induction n with
    | zero =>
      intro b _
      simp only [iteratedDeriv_zero, hr0, mul_zero]
    | succ n ih =>
      intro b hb
      have hderiv : deriv (fun w => b w * r w) =ᶠ[𝓝 w0]
          fun w => (deriv b w + b w * a w) * r w := by
        filter_upwards [hb.eventually_analyticAt, hr.eventually_analyticAt, hode] with w hbw hrw hw
        have hd := hbw.differentiableAt.hasDerivAt.mul hrw.differentiableAt.hasDerivAt
        have hdv : deriv (fun z => b z * r z) w = deriv b w * r w + b w * deriv r w := hd.deriv
        rw [hdv, hw]
        ring
      rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq n]
      exact ih (fun w => deriv b w + b w * a w) (hb.deriv.add (hb.mul ha))
  have hzero : ∀ n : ℕ, iteratedDeriv n r w0 = 0 := by
    intro n
    simpa only [one_mul] using hall n (fun _ => 1) analyticAt_const
  have hp := hr.hasFPowerSeriesAt
  have hq : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun _ => (0 : ℂ))) w0 := by
    have h0 := (analyticAt_const (v := (0 : ℂ)) (x := w0)).hasFPowerSeriesAt
    have hcoeff : (fun n : ℕ => iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) w0 / (n.factorial : ℂ)) =
        fun _ => (0 : ℂ) := by
      funext n
      cases n with
      | zero => simp
      | succ m =>
        have hc : iteratedDeriv (m + 1) (fun _ : ℂ => (0 : ℂ)) w0 = 0 := by
          rw [iteratedDeriv_succ']
          have hz : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := funext fun _ => deriv_const _ _
          rw [hz]
          clear hz
          induction m with
          | zero => simp
          | succ k ihk =>
            rw [iteratedDeriv_succ']
            have hz2 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := funext fun _ => deriv_const _ _
            rw [hz2]
            exact ihk
        rw [hc, zero_div]
    rwa [← hcoeff]
  have hpeq : FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n r w0 / (n.factorial : ℂ)) =
      FormalMultilinearSeries.ofScalars ℂ (fun _ => (0 : ℂ)) := by
    congr 1; funext n; rw [hzero n, zero_div]
  rw [hpeq] at hp
  filter_upwards [hp.eventually_hasSum_sub, hq.eventually_hasSum_sub] with y hyr hy0
  exact hyr.unique hy0

private lemma d78_const_of_deriv_zero {f : ℂ → ℂ} {w0 : ℂ}
    (hf : AnalyticAt ℂ f w0) (hder : deriv f =ᶠ[𝓝 w0] fun _ => (0 : ℂ)) :
    f =ᶠ[𝓝 w0] fun _ => f w0 := by
  have hr : AnalyticAt ℂ (fun w => f w - f w0) w0 := hf.sub analyticAt_const
  have hode : deriv (fun w => f w - f w0) =ᶠ[𝓝 w0] fun w => (0 : ℂ) * (f w - f w0) := by
    filter_upwards [hf.eventually_analyticAt, hder] with w hfw hw
    have hd := hfw.differentiableAt.hasDerivAt.sub_const (f w0)
    have hdv : deriv (fun z => f z - f w0) w = deriv f w := hd.deriv
    rw [hdv, hw, zero_mul]
  have hz := d78_linear_ode_unique_zero hr analyticAt_const (sub_self _) hode
  exact hz.mono fun w hw => sub_eq_zero.mp hw

private lemma d78_zero_schwarzian_iff_jet (tau : ℂ → ℂ) (w0 : ℂ)
    (htau : AnalyticAt ℂ tau w0) (hv0 : deriv tau w0 ≠ 0) :
    let v0 := deriv tau w0
    let d0 := iteratedDeriv 2 tau w0 / (2 * v0)
    ((∀ᶠ w in 𝓝 w0, scalarSchwarzian tau w = 0) ↔
      (∀ᶠ w in 𝓝 w0, 1 - d0 * (w - w0) ≠ 0 ∧ tau w = p57ProjectiveJet (tau w0) v0 d0 (w - w0))) ∧
    ((∀ᶠ w in 𝓝 w0, scalarSchwarzian tau w = 0) →
      (∀ᶠ w in 𝓝 w0, v0 + d0 * (tau w - tau w0) ≠ 0 ∧
        p57ProjectiveJetInv (tau w0) v0 d0 (tau w) = w - w0) ∧
      (∀ᶠ t in 𝓝 (tau w0), v0 + d0 * (t - tau w0) ≠ 0 ∧
        p57ProjectiveJet (tau w0) v0 d0 (p57ProjectiveJetInv (tau w0) v0 d0 t) = t)) := by
  intro v0 d0
  have hiff : (∀ᶠ w in 𝓝 w0, scalarSchwarzian tau w = 0) ↔
      (∀ᶠ w in 𝓝 w0, 1 - d0 * (w - w0) ≠ 0 ∧ tau w = p57ProjectiveJet (tau w0) v0 d0 (w - w0)) := by
    constructor
    · intro hS
      let v : ℂ → ℂ := deriv tau
      let h : ℂ → ℂ := fun w => deriv v w / v w
      let den : ℂ → ℂ := fun w => 1 - d0 * (w - w0)
      let h0 : ℂ → ℂ := fun w => 2 * d0 / den w
      let r : ℂ → ℂ := fun w => h w - h0 w
      have hvAn : AnalyticAt ℂ v w0 := htau.deriv
      have hden0 : den w0 = 1 := by simp [den]
      have hdenAn : AnalyticAt ℂ den w0 :=
        analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
      have hhAn : AnalyticAt ℂ h w0 := hvAn.deriv.div hvAn hv0
      have hh0An : AnalyticAt ℂ h0 w0 := analyticAt_const.div hdenAn (by rw [hden0]; exact one_ne_zero)
      have hrAn : AnalyticAt ℂ r w0 := hhAn.sub hh0An
      have hr0 : r w0 = 0 := by
        simp only [r, h, h0, den, v, d0, v0, sub_self, mul_zero, sub_zero, div_one]
        rw [show iteratedDeriv 2 tau w0 = deriv (deriv tau) w0 by
          simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
        field_simp [hv0]
        ring
      have hdenDeriv : ∀ w : ℂ, HasDerivAt den (-d0) w := fun w => by
        have h1 : HasDerivAt den (-(d0 * 1)) w :=
          (((hasDerivAt_id' w).sub_const w0).const_mul d0).const_sub (1 : ℂ)
        simpa only [mul_one] using h1
      have hode : deriv r =ᶠ[𝓝 w0] fun w => ((1 / 2 : ℂ) * (h w + h0 w)) * r w := by
        filter_upwards [hvAn.eventually_analyticAt, hvAn.continuousAt.eventually_ne hv0,
          hdenAn.continuousAt.eventually_ne (by rw [hden0]; exact one_ne_zero), hS] with w hvw hvn hdn hSw
        have hdh : deriv h w = (1 / 2 : ℂ) * h w ^ 2 := by
          have hd := hvw.deriv.differentiableAt.hasDerivAt.div hvw.differentiableAt.hasDerivAt hvn
          have hdv : deriv h w = (deriv (deriv v) w * v w - deriv v w * deriv v w) / v w ^ 2 := hd.deriv
          rw [hdv]
          have hSw' : deriv (deriv v) w / v w = (3 / 2 : ℂ) * (deriv v w / v w) ^ 2 := by
            unfold scalarSchwarzian at hSw
            simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hSw
            exact sub_eq_zero.mp hSw
          change (deriv (deriv v) w * v w - deriv v w * deriv v w) / v w ^ 2 = (1 / 2 : ℂ) * (deriv v w / v w) ^ 2
          calc (deriv (deriv v) w * v w - deriv v w * deriv v w) / v w ^ 2
              = deriv (deriv v) w / v w - (deriv v w / v w) ^ 2 := by field_simp [hvn]
            _ = (3 / 2 : ℂ) * (deriv v w / v w) ^ 2 - (deriv v w / v w) ^ 2 := by rw [hSw']
            _ = (1 / 2 : ℂ) * (deriv v w / v w) ^ 2 := by ring
        have hdh0 : deriv h0 w = (1 / 2 : ℂ) * h0 w ^ 2 := by
          have hd := (hasDerivAt_const w (2 * d0)).div (hdenDeriv w) hdn
          have hdv : deriv h0 w = (0 * den w - 2 * d0 * -d0) / den w ^ 2 := hd.deriv
          rw [hdv]
          simp only [h0]
          field_simp [hdn]
          ring
        have hda1 : DifferentiableAt ℂ h w := hvw.deriv.differentiableAt.div hvw.differentiableAt hvn
        have hda2 : DifferentiableAt ℂ h0 w :=
          (differentiableAt_const _).div (hdenDeriv w).differentiableAt hdn
        have hdr : deriv r w = deriv h w - deriv h0 w := (hda1.hasDerivAt.sub hda2.hasDerivAt).deriv
        rw [hdr, hdh, hdh0]
        simp only [r]
        ring
      have hrZero : r =ᶠ[𝓝 w0] fun _ => (0 : ℂ) :=
        d78_linear_ode_unique_zero hrAn (analyticAt_const.mul (hhAn.add hh0An)) hr0 hode
      have hConstDeriv : deriv (fun w => den w ^ 2 * v w) =ᶠ[𝓝 w0] fun _ => (0 : ℂ) := by
        filter_upwards [hvAn.eventually_analyticAt, hvAn.continuousAt.eventually_ne hv0,
          hdenAn.continuousAt.eventually_ne (by rw [hden0]; exact one_ne_zero), hrZero] with w hvw hvn hdn hrw
        have hheq : deriv v w / v w = 2 * d0 / den w := sub_eq_zero.mp hrw
        have hdv : deriv v w = 2 * d0 * v w / den w := by
          field_simp [hvn, hdn] at hheq ⊢
          linear_combination hheq
        have hd := ((hdenDeriv w).pow 2).mul hvw.differentiableAt.hasDerivAt
        have hder : deriv (fun z => den z ^ 2 * v z) w =
            ((2 : ℕ) * den w ^ (2 - 1) * -d0) * v w + den w ^ 2 * deriv v w := hd.deriv
        rw [hder, hdv]
        simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
        field_simp [hdn]
        ring
      have hProdConst : (fun w => den w ^ 2 * v w) =ᶠ[𝓝 w0] fun _ => v0 :=
        (d78_const_of_deriv_zero ((hdenAn.pow 2).mul hvAn) hConstDeriv).mono fun w hw => by
          simpa only [Pi.mul_apply, Pi.pow_apply, hden0, one_pow, one_mul, v, v0] using hw
      let F : ℂ → ℂ := fun w => p57ProjectiveJet (tau w0) v0 d0 (w - w0)
      have hFAn : AnalyticAt ℂ F w0 := (d78_p57ProjectiveJet_derivs (tau w0) v0 d0 w0 w0
        (by rw [sub_self, mul_zero, sub_zero]; exact one_ne_zero)).1
      have hDiffDeriv : deriv (fun w => tau w - F w) =ᶠ[𝓝 w0] fun _ => (0 : ℂ) := by
        filter_upwards [htau.eventually_analyticAt, hFAn.eventually_analyticAt,
          hdenAn.continuousAt.eventually_ne (by rw [hden0]; exact one_ne_zero), hProdConst]
          with w htw hFw hdn hpw
        have hF1 := (d78_p57ProjectiveJet_derivs (tau w0) v0 d0 w0 w hdn).2.1
        have hd := htw.differentiableAt.hasDerivAt.sub hFw.differentiableAt.hasDerivAt
        have hder : deriv (fun z => tau z - F z) w = deriv tau w - deriv F w := hd.deriv
        rw [hder, hF1]
        have hvw : deriv tau w = v0 / den w ^ 2 := by
          field_simp [hdn]
          rw [mul_comm]; exact hpw
        rw [hvw, sub_self]
      have hDiffConst := d78_const_of_deriv_zero (htau.sub hFAn) hDiffDeriv
      have hF0 : F w0 = tau w0 := by simp [F, p57ProjectiveJet]
      filter_upwards [hdenAn.continuousAt.eventually_ne (by rw [hden0]; exact one_ne_zero),
        hDiffConst] with w hdn hdw
      refine ⟨hdn, ?_⟩
      have hsub : tau w - F w = 0 := by simpa only [Pi.sub_apply, hF0, sub_self] using hdw
      exact sub_eq_zero.mp hsub
    · intro hJet
      filter_upwards [hJet.eventually_nhds] with w hw
      have hden : 1 - d0 * (w - w0) ≠ 0 := hw.self_of_nhds.1
      have heq : tau =ᶠ[𝓝 w] fun t => p57ProjectiveJet (tau w0) v0 d0 (t - w0) :=
        hw.mono fun t ht => ht.2
      rw [d78_schwarzian_congr heq]
      exact d78_p57ProjectiveJet_schwarzian (tau w0) v0 d0 w0 w hv0 hden
  refine ⟨hiff, fun hS => ?_⟩
  have hJet := hiff.mp hS
  have h1 : ∀ᶠ w in 𝓝 w0, v0 + d0 * (tau w - tau w0) ≠ 0 ∧
      p57ProjectiveJetInv (tau w0) v0 d0 (tau w) = w - w0 := by
    filter_upwards [hJet] with w ⟨hden, htw⟩
    have hval : v0 + d0 * (tau w - tau w0) = v0 / (1 - d0 * (w - w0)) := by
      rw [htw]; unfold p57ProjectiveJet; field_simp [hden]; ring
    have hne : v0 + d0 * (tau w - tau w0) ≠ 0 := by
      rw [hval]; exact div_ne_zero hv0 hden
    refine ⟨hne, ?_⟩
    unfold p57ProjectiveJetInv
    rw [hval, htw]
    unfold p57ProjectiveJet
    rw [add_sub_cancel_left, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ _ hv0]
  have h2 : ∀ᶠ t in 𝓝 (tau w0), v0 + d0 * (t - tau w0) ≠ 0 ∧
      p57ProjectiveJet (tau w0) v0 d0 (p57ProjectiveJetInv (tau w0) v0 d0 t) = t := by
    have hcont : ContinuousAt (fun t : ℂ => v0 + d0 * (t - tau w0)) (tau w0) :=
      continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    have hne0 : v0 + d0 * (tau w0 - tau w0) ≠ 0 := by simpa only [sub_self, mul_zero, add_zero] using hv0
    filter_upwards [hcont.eventually_ne hne0] with t ht
    refine ⟨ht, ?_⟩
    unfold p57ProjectiveJet p57ProjectiveJetInv
    have hden' : 1 - d0 * ((t - tau w0) / (v0 + d0 * (t - tau w0))) =
        v0 / (v0 + d0 * (t - tau w0)) := by
      field_simp [ht]; ring
    rw [hden', ← mul_div_assoc, div_div_div_cancel_right₀ ht, mul_div_cancel_left₀ _ hv0, add_sub_cancel]
  exact ⟨h1, h2⟩

private lemma d78_local_inv_1d (hOsg : T_holo_osgood) {w : ℂ → ℂ} {u0 : ℂ}
    (hw : AnalyticAt ℂ w u0) (hdw : deriv w u0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (w u0) ∧ g (w u0) = u0 ∧
      (∀ᶠ u in 𝓝 u0, g (w u) = u) ∧ (∀ᶠ t in 𝓝 (w u0), w (g t) = t) := by
  let L : ℂ →L[ℂ] ℂ := deriv w u0 • ContinuousLinearMap.id ℂ ℂ
  have hinj : Function.Injective L := by
    intro a b hab
    change deriv w u0 * a = deriv w u0 * b at hab
    exact mul_left_cancel₀ hdw hab
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hinj
  let el : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsur)
  have hdf : HasFDerivAt w (el : ℂ →L[ℂ] ℂ) u0 := by
    convert hw.differentiableAt.hasDerivAt.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro z
    simp [el, L, mul_comm]
  have hcd : ContDiffAt ℂ 1 w u0 := hw.contDiffAt
  have ht := hcd.hasStrictFDerivAt' hdf (by decide)
  let e := ht.toOpenPartialHomeomorph w
  have hsrc : u0 ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  have htgt : w u0 ∈ e.target := e.map_source hsrc
  have hlu : e.symm (w u0) = u0 := e.left_inv hsrc
  have hsymm_cd : ContDiffAt ℂ 1 e.symm (w u0) := by
    apply e.contDiffAt_symm (f₀' := el) htgt
    · rw [hlu]; exact hdf
    · rw [hlu]; exact hcd
  have hsymm_ev : ∀ᶠ t in 𝓝 (w u0), DifferentiableAt ℂ e.symm t :=
    (hsymm_cd.eventually (by simp)).mono fun t ht' => ht'.differentiableAt (by simp)
  obtain ⟨U, hUsub, hUopen, hUmem⟩ := mem_nhds_iff.mp hsymm_ev
  have hsymm_an : AnalyticAt ℂ e.symm (w u0) :=
    hOsg ℂ U e.symm hUopen (fun t ht' => (hUsub ht').differentiableWithinAt) (w u0) hUmem
  refine ⟨e.symm, hsymm_an, hlu, ?_, ?_⟩
  · exact Filter.eventually_of_mem (e.open_source.mem_nhds hsrc) fun u hu => e.left_inv hu
  · exact Filter.eventually_of_mem (e.open_target.mem_nhds htgt) fun t ht' => e.right_inv ht'

private lemma d78_projective_ext_iff_schwarzian (hOsg : T_holo_osgood)
    (tau w kappa : ℂ → ℂ) (u0 : ℂ)
    (htau : AnalyticAt ℂ tau u0) (hw : AnalyticAt ℂ w u0) (_hkap : AnalyticAt ℂ kappa u0)
    (hdtau : deriv tau u0 ≠ 0) (hdw : deriv w u0 ≠ 0)
    (hSw : ∀ᶠ u in 𝓝 u0, scalarSchwarzian w u = 2 * kappa u) :
    IsProjectiveAffineExtension tau w u0 ↔ ∀ᶠ u in 𝓝 u0, scalarSchwarzian tau u = 2 * kappa u := by
  constructor
  · rintro ⟨tau0, v0, d0, hv0, hev⟩
    let F : ℂ → ℂ := fun t => p57ProjectiveJet tau0 v0 d0 (t - w u0)
    filter_upwards [hev.eventually_nhds, hw.eventually_analyticAt,
      hw.deriv.continuousAt.eventually_ne hdw, hSw] with u hevu hwu hdwu hSwu
    have hden : 1 - d0 * (w u - w u0) ≠ 0 := hevu.self_of_nhds.1
    have hEq : tau =ᶠ[𝓝 u] F ∘ w := hevu.mono fun t ht => ht.2
    obtain ⟨hFAn, hF1, _, _⟩ := d78_p57ProjectiveJet_derivs tau0 v0 d0 (w u0) (w u) hden
    have hF1ne : deriv F (w u) ≠ 0 := by rw [hF1]; exact div_ne_zero hv0 (pow_ne_zero 2 hden)
    rw [d78_schwarzian_congr hEq, d78_schwarzian_comp hFAn hwu hF1ne hdwu,
      d78_p57ProjectiveJet_schwarzian tau0 v0 d0 (w u0) (w u) hv0 hden, mul_zero, zero_add, hSwu]
  · intro hStau
    obtain ⟨g, hgAn, hg0, hgw, hwg⟩ := d78_local_inv_1d hOsg hw hdw
    let F : ℂ → ℂ := tau ∘ g
    have hFAn : AnalyticAt ℂ F (w u0) := htau.comp_of_eq hgAn hg0
    have hdg0 : deriv g (w u0) ≠ 0 := by
      have hwg' : (w ∘ g) =ᶠ[𝓝 (w u0)] id := hwg
      have hcomp : deriv (w ∘ g) (w u0) = 1 := by
        rw [hwg'.deriv_eq, deriv_id]
      have hdw_at : DifferentiableAt ℂ w (g (w u0)) := by
        rw [hg0]; exact hw.differentiableAt
      have h1 : deriv (w ∘ g) (w u0) = deriv w (g (w u0)) * deriv g (w u0) :=
        (hdw_at.hasDerivAt.comp (w u0) hgAn.differentiableAt.hasDerivAt).deriv
      intro hz
      rw [hz, mul_zero] at h1
      exact zero_ne_one (h1.symm.trans hcomp)
    have hdF0 : deriv F (w u0) ≠ 0 := by
      have hdtau_at : DifferentiableAt ℂ tau (g (w u0)) := by
        rw [hg0]; exact htau.differentiableAt
      have h1 : deriv F (w u0) = deriv tau (g (w u0)) * deriv g (w u0) :=
        (hdtau_at.hasDerivAt.comp (w u0) hgAn.differentiableAt.hasDerivAt).deriv
      rw [h1, hg0]
      exact mul_ne_zero hdtau hdg0
    have hFzero : ∀ᶠ t in 𝓝 (w u0), scalarSchwarzian F t = 0 := by
      have hT : Tendsto g (𝓝 (w u0)) (𝓝 u0) := by
        simpa only [hg0] using hgAn.continuousAt.tendsto
      filter_upwards [hwg.eventually_nhds, hT.eventually hgw.eventually_nhds,
        hT.eventually hStau, hT.eventually hSw, hT.eventually hw.eventually_analyticAt,
        hT.eventually (hw.deriv.continuousAt.eventually_ne hdw),
        hFAn.eventually_analyticAt, hFAn.deriv.continuousAt.eventually_ne hdF0]
        with t hwg_t hgw_t hSt_t hSw_t hwu_t hdw_t hFt_an hdFt_ne
      have heq_tau : tau =ᶠ[𝓝 (g t)] F ∘ w := hgw_t.mono fun u hu => by
        show tau u = tau (g (w u))
        rw [hu]
      have hcomp := d78_schwarzian_comp (f := F) (g := w) (u := g t)
        (by rw [hwg_t.self_of_nhds]; exact hFt_an) hwu_t
        (by rw [hwg_t.self_of_nhds]; exact hdFt_ne) hdw_t
      rw [← d78_schwarzian_congr heq_tau, hSt_t, hSw_t, hwg_t.self_of_nhds] at hcomp
      have hmul0 : (deriv w (g t)) ^ 2 * scalarSchwarzian F t = 0 := by
        linear_combination -hcomp
      exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 hdw_t)
    have hJet := (d78_zero_schwarzian_iff_jet F (w u0) hFAn hdF0).1.mp hFzero
    refine ⟨F (w u0), deriv F (w u0), iteratedDeriv 2 F (w u0) / (2 * deriv F (w u0)), hdF0, ?_⟩
    filter_upwards [hgw, hw.continuousAt hJet] with u hgu hJu
    refine ⟨hJu.1, ?_⟩
    have hFu : F (w u) = tau u := by show tau (g (w u)) = tau u; rw [hgu]
    rw [← hFu]
    exact hJu.2

private lemma d78_optical_pair_schwarzian (hOsg : T_holo_osgood)
    (hClock : T_5_3_density_clock_schwarzian)
    (kappa y1 y2 : ℂ → ℂ) (D : Set ℂ) (u0 : ℂ) (hu0 : u0 ∈ D)
    (_hkap : AnalyticAt ℂ kappa u0)
    (hy1 : IsRayOpticalSolution kappa D y1) (hy2 : IsRayOpticalSolution kappa D y2)
    (hy1ne : y1 u0 ≠ 0) (hWne : y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0 ≠ 0) :
    let W0 := y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0
    let w := fun u => y2 u / y1 u
    AnalyticAt ℂ w u0 ∧ deriv w u0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 u0,
      y1 u * deriv y2 u - deriv y1 u * y2 u = W0 ∧
      deriv w u = W0 * (y1 u)⁻¹ ^ 2 ∧
      scalarSchwarzian w u = 2 * kappa u := by
  intro W0 w
  have hy1An : AnalyticAt ℂ y1 u0 := hOsg ℂ D y1 hy1.1 hy1.2.1 u0 hu0
  have hy2An : AnalyticAt ℂ y2 u0 := hOsg ℂ D y2 hy2.1 hy2.2.1 u0 hu0
  have hwAn : AnalyticAt ℂ w u0 := hy2An.div hy1An hy1ne
  let W : ℂ → ℂ := fun u => y1 u * deriv y2 u - deriv y1 u * y2 u
  have hWAn : AnalyticAt ℂ W u0 := (hy1An.mul hy2An.deriv).sub (hy1An.deriv.mul hy2An)
  have hWderiv : deriv W =ᶠ[𝓝 u0] fun _ => (0 : ℂ) := by
    filter_upwards [hy1.1.mem_nhds hu0, hy1An.eventually_analyticAt, hy2An.eventually_analyticAt]
      with u huD h1u h2u
    have hd1 := h1u.differentiableAt.hasDerivAt.mul h2u.deriv.differentiableAt.hasDerivAt
    have hd2 := h1u.deriv.differentiableAt.hasDerivAt.mul h2u.differentiableAt.hasDerivAt
    have hd := hd1.sub hd2
    have hdv : deriv W u = (deriv y1 u * deriv y2 u + y1 u * deriv (deriv y2) u) -
        (deriv (deriv y1) u * y2 u + deriv y1 u * deriv y2 u) := hd.deriv
    rw [hdv]
    have h1ode : deriv (deriv y1) u = -(kappa u * y1 u) := by
      have h := hy1.2.2 u huD
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
      linear_combination h
    have h2ode : deriv (deriv y2) u = -(kappa u * y2 u) := by
      have h := hy2.2.2 u huD
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
      linear_combination h
    rw [h1ode, h2ode]
    ring
  have hWconst : W =ᶠ[𝓝 u0] fun _ => W0 := d78_const_of_deriv_zero hWAn hWderiv
  have hdw_ev : deriv w =ᶠ[𝓝 u0] fun u => W0 * (y1 u)⁻¹ ^ 2 := by
    filter_upwards [hy1An.eventually_analyticAt, hy2An.eventually_analyticAt,
      hy1An.continuousAt.eventually_ne hy1ne, hWconst] with u h1u h2u h1ne hWu
    have hd := h2u.differentiableAt.hasDerivAt.div h1u.differentiableAt.hasDerivAt h1ne
    have hdv : deriv w u = (deriv y2 u * y1 u - y2 u * deriv y1 u) / y1 u ^ 2 := hd.deriv
    rw [hdv]
    have hnum : deriv y2 u * y1 u - y2 u * deriv y1 u = W0 := by
      calc deriv y2 u * y1 u - y2 u * deriv y1 u = W u := by simp only [W]; ring
        _ = W0 := hWu
    rw [hnum]
    field_simp [h1ne]
  have hdw0 : deriv w u0 ≠ 0 := by
    rw [hdw_ev.self_of_nhds]
    exact mul_ne_zero hWne (pow_ne_zero 2 (inv_ne_zero hy1ne))
  refine ⟨hwAn, hdw0, ?_⟩
  filter_upwards [hy1.1.mem_nhds hu0, hy1An.eventually_analyticAt,
    hy1An.continuousAt.eventually_ne hy1ne, hWconst, hdw_ev.eventually_nhds]
    with u huD h1u h1ne hWu hdwu
  refine ⟨hWu, hdwu.self_of_nhds, ?_⟩
  have hcl := hClock w y1 u W0 h1u h1ne hWne hdwu
  have h1ode : iteratedDeriv 2 y1 u = -(kappa u * y1 u) := by
    linear_combination hy1.2.2 u huD
  have hS : (1 / 2 : ℂ) * scalarSchwarzian w u = kappa u := by
    calc (1 / 2 : ℂ) * scalarSchwarzian w u
        = -iteratedDeriv 2 y1 u / y1 u := hcl
      _ = -(-(kappa u * y1 u)) / y1 u := by rw [h1ode]
      _ = kappa u := by field_simp [h1ne]
  linear_combination 2 * hS


private lemma d78_ricci_eq_of_eventuallyEq {g g0 : MetricField} {x : MPt}
    (hxe : g =ᶠ[𝓝 x] g0) :
    ∀ b c : Index, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
      WaveMetricGeometry.ricci g0 (ordinaryMetricInverse g0) x b c := by
  have hconnEq : connection g (ordinaryMetricInverse g) =ᶠ[𝓝 x]
      connection g0 (ordinaryMetricInverse g0) := by
    filter_upwards [hxe.eventually_nhds] with y hy
    funext p q m; unfold connection ordinaryMetricInverse CoordinateCurvature.lowerConnection
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hy.self_of_nhds]
    have hmf : ∀ r s t, metricFirst g y r s t = metricFirst g0 y r s t := fun r s t =>
      coordPartial_congr (hy.mono fun z hz => congrFun (congrFun hz s) t) r
    rw [hmf p q d, hmf q p d, hmf d p q]
  have hcurvEq : ∀ a b' c' m, raisedCurvature g (ordinaryMetricInverse g) x a b' c' m =
      raisedCurvature g0 (ordinaryMetricInverse g0) x a b' c' m := by
    intro a b' c' m; unfold raisedCurvature
    have hc1 := coordPartial_congr (hconnEq.mono fun y hy => congrFun (congrFun (congrFun hy b') c') m) a
    have hc2 := coordPartial_congr (hconnEq.mono fun y hy => congrFun (congrFun (congrFun hy a) c') m) b'
    rw [hc1, hc2, hconnEq.self_of_nhds]
  intro b c
  unfold WaveMetricGeometry.ricci curvature
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  have hinv0 : ordinaryMetricInverse g x a d = ordinaryMetricInverse g0 x a d := by
    unfold ordinaryMetricInverse; rw [hxe.self_of_nhds]
  rw [hinv0]
  congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  rw [hxe.self_of_nhds, hcurvEq a b c m]

private lemma d78_isMarkedEinsteinGerm_congr {Λ : ℂ} {g g0 : MetricField}
    (hgg0 : g =ᶠ[𝓝 (0 : MPt)] g0) (hg0Ein : IsMarkedEinsteinGerm Λ g0) :
    IsMarkedEinsteinGerm Λ g := by
  refine ⟨fun a b => (hg0Ein.1 a b).congr (hgg0.symm.mono fun x hx => congrFun (congrFun hx a) b),
    ?_, hgg0.self_of_nhds.trans hg0Ein.2.2.1, ?_⟩
  · filter_upwards [hgg0, hg0Ein.2.1] with x hx hsym a b
    rw [hx]; exact hsym a b
  · filter_upwards [hgg0.eventually_nhds, hg0Ein.2.2.2] with x hxe hric b c
    rw [d78_ricci_eq_of_eventuallyEq hxe b c, hric b c, hxe.self_of_nhds]

private lemma d78_normalProlongationLambda_congr {g' g : MetricField}
    (hUniq : g' =ᶠ[𝓝 (0 : MPt)] g) :
    normalProlongationLambda g' (fun _ => 1) 0 = normalProlongationLambda g (fun _ => 1) 0 := by
  have hricM : ∀ b c : Index, WaveMetricGeometry.ricci g' (ordinaryMetricInverse g') 0 b c =
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) 0 b c :=
    d78_ricci_eq_of_eventuallyEq hUniq
  have h0g : g' 0 = g 0 := hUniq.self_of_nhds
  have h0inv : ordinaryMetricInverse g' 0 = ordinaryMetricInverse g 0 := by
    unfold ordinaryMetricInverse; rw [h0g]
  have hconn0 : connection g' (ordinaryMetricInverse g') 0 = connection g (ordinaryMetricInverse g) 0 := by
    funext p q m; unfold connection ordinaryMetricInverse CoordinateCurvature.lowerConnection
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [h0g]
    have hmf : ∀ r s t, metricFirst g' 0 r s t = metricFirst g 0 r s t := fun r s t =>
      coordPartial_congr (hUniq.mono fun z hz => congrFun (congrFun hz s) t) r
    rw [hmf p q d, hmf q p d, hmf d p q]
  have hchr0 : ∀ v w, christoffelAction g' 0 v w = christoffelAction g 0 v w := fun v w => by
    funext m; unfold christoffelAction
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hconn0]
  have hGrad0 : ∀ gm : MetricField, (fun y => (gm y)⁻¹.mulVec fun i : Index =>
      fderiv ℂ (fun _ : MPt => (1 : ℂ)) y (Pi.single i 1)) = fun _ => 0 := fun gm => by
    funext y
    have h0 : (fun i : Index => fderiv ℂ (fun _ : MPt => (1 : ℂ)) y (Pi.single i 1)) = 0 := by
      funext i; simp
    rw [h0, Matrix.mulVec_zero]
  unfold normalProlongationLambda normalProlongationRho normalLaplacian normalCovariantDerivative
    normalGradient normalSchoutenTrace normalSchoutenSharp normalSchouten WaveMetricGeometry.schouten
    WaveMetricGeometry.scalarCurvature
  simp_rw [hGrad0, h0g, h0inv, hchr0, hricM]

private lemma d78_atlasCoord_slice_x_diff {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    (hAt : IsHoloAtlas 5 U O phi) {a b : Bool} {x : MPt} {z : ℂ × ℂ} {k i : ι}
    (hNearK : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), AtlasInChart O (Q p.1 a b p.2) k)
    (hDiffK : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 a b p.2) k) (x, z))
    (hi : AtlasInChart O (Q x a b z) i) :
    DifferentiableAt ℂ (fun x' : MPt => atlasCoord phi (Q x' a b z) i) x := by
  have hki : atlasCoord phi (Q x a b z) k ∈ O k i :=
    (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hi).1
  have hcontX : ContinuousAt (fun x' : MPt => (x', z)) x := continuousAt_id.prodMk continuousAt_const
  have hmap : DifferentiableAt ℂ (fun x' : MPt => (x', z)) x :=
    (differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const z)
  have hDiffSlice : DifferentiableAt ℂ (fun x' : MPt => atlasCoord phi (Q x' a b z) k) x := by
    simpa only [Function.comp_def] using hDiffK.comp x hmap
  have hevI : (fun x' : MPt => atlasCoord phi (Q x' a b z) i) =ᶠ[𝓝 x]
      fun x' : MPt => phi k i (atlasCoord phi (Q x' a b z) k) := by
    filter_upwards [hcontX.tendsto.eventually hNearK,
      hcontX.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki))]
      with x' h1 h2
    exact (hAt.2.2.2.2.2.2.1 (Q x' a b z).1 k i (Q x' a b z).2 h1 h2).2.symm
  have hcomp : DifferentiableAt ℂ (fun x' : MPt => phi k i (atlasCoord phi (Q x' a b z) k)) x :=
    (((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp x hDiffSlice
  exact hcomp.congr_of_eventuallyEq hevI

private lemma d78_ray_to_calibrated_affine
    (hOsg : T_holo_osgood)
    (hClock : T_5_3_density_clock_schwarzian)
    (hRecog : T_4_3_ray_recognition)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hSchwRic : T_5_7_d78_schwarzian_ricci_einstein_v1)
    (Λ : ℂ) (ι : Type) [Fintype ι] (S : RayTuple ι) (hObj : IsRayObjectT Λ S)
    (g : MetricField) (hRec : RayRecoversT S g)
    (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (hCal : IsContactDualTranslation S V Tcal) :
    match S with
    | (_, O, phi, alpha, c, Q, G, _, _, Y, _) =>
      (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
        atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ V i) →
      ∃ (V' : ι → Set (Fin 5 → ℂ)) (C : CalibratedAffineTuple ι),
        (∀ i, V' i ⊆ V i) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
          atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ V' i) ∧
        C.U = V' ∧
        C.O = (fun i j => O i j ∩ V' i ∩ (phi i j) ⁻¹' V' j) ∧
        C.phi = phi ∧ C.alpha = alpha ∧ C.c = c ∧ C.e0 = 1 ∧ C.beta0 = 1 ∧
        (∀ ab1 ab2 z, C.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C.Q x ab1 ab2 z) (Q x ab1 ab2 z)) ∧
        IsCalibratedAffineObject Λ C ∧
        CalibratedAffineRecovers C g ∧
        (∀ i j, ∀ y ∈ C.O i j,
          (G i j y).mulVec (Tcal i y) = (c i j y)⁻¹ • Tcal j (phi i j y) ∧
          (G i j y).mulVec (Y i y) = Y j (phi i j y) + C.a i j y • Tcal j (phi i j y)) ∧
        (∀ (i i' : ι) (Phi : P81SourceComparison),
          IsCalibratedChartTransition S V Tcal i i' Phi →
          ∀ y ∈ Phi.ray.source, y ∈ C.O i i' → C.a i i' y = Phi.shift y) ∧
        ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
          (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
          (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
          (∀ᶠ x in 𝓝 (0 : MPt),
            match S with
            | (_, O, phi, _, _, Q, G, H, I, Y, T) =>
              IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
            AtlasInChart C.O (C.Q x ab1 ab2 z) i →
            let y := atlasCoord phi (C.Q x ab1 ab2 z) i
            (∑ k, xi x k • E x k ab1 ab2 z i) = Y i y + C.tau x ab1 ab2 z i • Tcal i y := by
  classical
  rcases S with ⟨U, O, phi, alpha, c, Q, G, H, I, Y, T⟩
  intro hSat
  have hData := hObj.1
  have hInc := hData.1
  have hAt := hInc.1
  have hCon := hInc.2.1
  have hBun := hData.2.1
  have hQF := hData.2.2.1
  have hAffSub := hData.2.2.2.2.1
  have hQuadRel := hData.2.2.2.2.2.2.1
  -- Extract Einstein germ `g` via `T_4_3_ray_recognition`
  have hRecogS := hRecog Λ ι ‹Fintype ι› (U, O, phi, alpha, c, Q, G, H, I, Y, T) hObj
  obtain ⟨⟨g0, hg0Rec, hg0Ein⟩, hgUniq⟩ := hRecogS.1
  have hgg0 : g =ᶠ[𝓝 (0 : MPt)] g0 := hgUniq g g0 hRec hg0Rec
  have hgEin : IsMarkedEinsteinGerm Λ g := d78_isMarkedEinsteinGerm_congr hgg0 hg0Ein
  -- Pick a reconstruction frame `(E0, A0, ιI0, ξ0, Hm0)` from `hObj.2.1`
  obtain ⟨E0, A0, iotaI0, xi0, Hm0, hFrame0Ev, hMet0At0⟩ := hObj.2.1
  have hRec0 : RayRecoversT (U, O, phi, alpha, c, Q, G, H, I, Y, T) (rayMetric A0 xi0 Hm0) :=
    ⟨E0, A0, iotaI0, xi0, Hm0, hFrame0Ev.mono fun x hx => hx.1, Filter.EventuallyEq.rfl⟩
  have hgg_ray : g =ᶠ[𝓝 (0 : MPt)] rayMetric A0 xi0 Hm0 := hgUniq g (rayMetric A0 xi0 Hm0) hRec hRec0
  -- Unpack `IsContactDualTranslation`: `Tcal i y = r i y • T i y` with holomorphic `r i y ≠ 0` on `V i`
  obtain ⟨hVnbhd, ⟨rCal, hrCalDiff, hrCalProp⟩, hCalPair⟩ := hCal
  have hCalPair0 := hCalPair E0 A0 iotaI0 xi0 Hm0 (hFrame0Ev.mono fun x hx => hx.1)
  obtain ⟨W_inc, hW_inc, hWhol⟩ := hInc.2.2.1
  have hgdet0 : (g 0).det ≠ 0 := by
    rw [hgEin.2.2.1]
    have h := congrArg Matrix.det FixedTangent.metric_mul_self
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
  have hgdetEv : ∀ᶠ x in 𝓝 (0 : MPt), (g x).det ≠ 0 := by
    have hdAn : AnalyticAt ℂ (fun x => (g x).det) 0 := by
      have hAn := hgEin.1
      have hrew : (fun x => (g x).det) =
          fun x => ∑ σ : Equiv.Perm Index, (Equiv.Perm.sign σ : ℂ) * ∏ a : Index, g x (σ a) a := by
        funext x
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
      rw [hrew]
      exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
        analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun a _ => hAn (σ a) a)
    exact hdAn.continuousAt.eventually_ne hgdet0
  have hW0Ev : ∀ᶠ x in 𝓝 (0 : MPt),
      x ∈ W_inc ∧ IsSkyAt O phi alpha c Q x ∧
      IsRayFrameAt O phi Q G H I Y T E0 A0 iotaI0 xi0 Hm0 x ∧
      IsRegularNormalAt Λ A0 iotaI0 xi0 Hm0 x ∧
      g x = rayMetric A0 xi0 Hm0 x ∧
      (∀ p q : Index, g x p q = g x q p) ∧ (g x).det ≠ 0 ∧
      (∀ b c : Index, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x ab1 ab2 z) i →
        atlasCoord phi (Q x ab1 ab2 z) i ∈ V i →
        ∀ v : MPt, bundleForm (H i (atlasCoord phi (Q x ab1 ab2 z) i))
          (Tcal i (atlasCoord phi (Q x ab1 ab2 z) i))
          (∑ k, rayTheta A0 xi0 x v k • E0 x k ab1 ab2 z i) =
          skyKod phi alpha Q x v ab1 ab2 z i) := by
    filter_upwards [hW_inc, hInc.2.2.2, hFrame0Ev, hgg_ray, hgEin.2.1, hgdetEv, hgEin.2.2.2, hCalPair0]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3.1, h3.2, h4, h5, h6, h7, h8⟩
  obtain ⟨W0, hW0Sub, hW0Open, h0W0⟩ := mem_nhds_iff.mp hW0Ev
  -- Define shrunken open chart domains `V' i ⊆ V i` covered by skies `Q x` (`x ∈ W0`)
  let RawV : ι → Set (Fin 5 → ℂ) := fun i =>
    {y ∈ V i | ∃ x ∈ W0, ∃ ab1 ab2 z, AtlasInChart O (Q x ab1 ab2 z) i ∧ atlasCoord phi (Q x ab1 ab2 z) i = y}
  let V' : ι → Set (Fin 5 → ℂ) := fun i => interior (RawV i)
  have hV'subV : ∀ i, V' i ⊆ V i := fun i y hy => (interior_subset hy).1
  have hV'open : ∀ i, IsOpen (V' i) := fun i => isOpen_interior
  have hV'subU : ∀ i, V' i ⊆ U i := fun i => Set.Subset.trans (hV'subV i) (hVnbhd.1 i).2
  have hV'sat : ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
      atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ V' i := by
    intro ab1 ab2 z0 i hi
    have hcov := hCalCard.1 Λ ι ‹Fintype ι› (U, O, phi, alpha, c, Q, G, H, I, Y, T) hObj ab1 ab2 z0 i hi W0
      (hW0Open.mem_nhds h0W0)
    have hVmem : atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ V i := hSat ab1 ab2 z0 i hi
    have hnh : RawV i ∈ 𝓝 (atlasCoord phi (Q 0 ab1 ab2 z0) i) := by
      filter_upwards [(hVnbhd.1 i).1.mem_nhds hVmem, hcov] with y hyV ⟨x, hxW0, z, hIn, hEq⟩
      exact ⟨hyV, x, hxW0, ab1, ab2, z, hIn, hEq⟩
    exact mem_interior_iff_mem_nhds.mpr hnh
  let O' : ι → ι → Set (Fin 5 → ℂ) := fun i j => O i j ∩ V' i ∩ (phi i j) ⁻¹' V' j
  have hAt' : IsHoloAtlas 5 V' O' phi := d78_atlas_restrict hAt V' fun i => ⟨hV'open i, hV'subU i⟩
  have hCon' : IsHoloContact V' O' phi alpha c := d78_contact_restrict hCon V' fun i => ⟨hV'open i, hV'subU i⟩
  -- Key property of `Tcal` on `V'`: `Tcal i y ≠ 0`, holomorphic on `V' i`, and on `O' i j`:
  -- `G i j y *ᵥ Tcal i y = (c i j y)⁻¹ • Tcal j (phi i j y)` and `G i j y *ᵥ Y i y = Y j (phi i j y) + a i j y • Tcal j (phi i j y)`
  have hTcal_ne : ∀ i, ∀ y ∈ V i, Tcal i y ≠ 0 := by
    intro i y hy
    rw [(hrCalProp i y hy).2]
    exact smul_ne_zero (hrCalProp i y hy).1 (hAffSub.2.1 i y ((hVnbhd.1 i).2 hy))
  have hTcal_diff : ∀ i, DifferentiableOn ℂ (Tcal i) (V i) := by
    intro i
    have hEq : Set.EqOn (Tcal i) (fun y => rCal i y • T i y) (V i) := fun y hy => (hrCalProp i y hy).2
    exact ((hrCalDiff i).smul ((hAffSub.1 i).2.mono (hVnbhd.1 i).2)).congr hEq
  have hOverRel : ∀ i j, ∀ y ∈ O' i j,
      (G i j y).mulVec (Tcal i y) = (c i j y)⁻¹ • Tcal j (phi i j y) ∧
      ∃ aVal : ℂ, (G i j y).mulVec (Y i y) = Y j (phi i j y) + aVal • Tcal j (phi i j y) := by
    intro i j y hy
    have hyO : y ∈ O i j := hy.1.1
    have hyV' : y ∈ V' i := hy.1.2
    have hpyV' : phi i j y ∈ V' j := hy.2
    have hyV : y ∈ V i := hV'subV i hyV'
    have hpyV : phi i j y ∈ V j := hV'subV j hpyV'
    obtain ⟨aRaw, eRaw, heRaw_ne, hGT, hGY⟩ := hAffSub.2.2 i j y hyO
    have hr_i := hrCalProp i y hyV
    have hr_j := hrCalProp j (phi i j y) hpyV
    let lamT : ℂ := rCal i y * eRaw * (rCal j (phi i j y))⁻¹
    have hGTcal : (G i j y).mulVec (Tcal i y) = lamT • Tcal j (phi i j y) := by
      rw [hr_i.2, hr_j.2, Matrix.mulVec_smul, hGT, smul_smul, smul_smul]
      congr 1; simp only [lamT]; field_simp [hr_j.1]
    have hGYcal : (G i j y).mulVec (Y i y) = Y j (phi i j y) + (aRaw * (rCal j (phi i j y))⁻¹) • Tcal j (phi i j y) := by
      rw [hGY, hr_j.2, smul_smul]
      congr 2; field_simp [hr_j.1]
    -- Use `y ∈ RawV i` (so `y` lies on some sky `Q x` with `x ∈ W0`) to identify `lamT = (c i j y)⁻¹`!
    obtain ⟨_, x, hxW0, ab1, ab2, z, hiIn, hiEq⟩ := interior_subset hyV'
    have hW0x := hW0Sub hxW0
    have hjIn : AtlasInChart O (Q x ab1 ab2 z) j := by
      have h1 := hAt.2.2.2.2.2.2.1 (Q x ab1 ab2 z).1 i j (Q x ab1 ab2 z).2 hiIn
        (by change atlasCoord phi (Q x ab1 ab2 z) i ∈ O i j; rwa [hiEq])
      exact h1.1
    have hjEq : atlasCoord phi (Q x ab1 ab2 z) j = phi i j y := by
      have h1 := d78_atlasCoord_overlap hAt hiIn hjIn
      rw [hiEq] at h1; exact h1.2.symm
    obtain ⟨v, hvNe⟩ := d78_skyKod_exists_ne_zero hW0x.2.1 ab1 ab2 z i hiIn
    have hEtrans : ∀ k : Fin 6, E0 x k ab1 ab2 z j = (G i j y).mulVec (E0 x k ab1 ab2 z i) := by
      intro k; rw [← hiEq]; exact (hW0x.2.2.1.1 k).2.1 ab1 ab2 z i j hiIn hjIn
    have hSumTrans : (∑ k : Fin 6, rayTheta A0 xi0 x v k • E0 x k ab1 ab2 z j) =
        (G i j y).mulVec (∑ k : Fin 6, rayTheta A0 xi0 x v k • E0 x k ab1 ab2 z i) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, hEtrans k]
    have hPair1 : bundleForm (H j (phi i j y)) ((G i j y).mulVec (Tcal i y))
        (∑ k : Fin 6, rayTheta A0 xi0 x v k • E0 x k ab1 ab2 z j) = skyKod phi alpha Q x v ab1 ab2 z i := by
      rw [hSumTrans]
      unfold bundleForm
      let vVec : Fin 6 → ℂ := ∑ k : Fin 6, rayTheta A0 xi0 x v k • E0 x k ab1 ab2 z i
      have hcal : dotProduct ((G i j y).mulVec (Tcal i y)) ((H j (phi i j y)).mulVec ((G i j y).mulVec vVec)) =
          dotProduct (Tcal i y) ((H i y).mulVec vVec) := by
        calc dotProduct ((G i j y).mulVec (Tcal i y)) ((H j (phi i j y)).mulVec ((G i j y).mulVec vVec))
            = dotProduct ((H j (phi i j y)).mulVec ((G i j y).mulVec vVec)) ((G i j y).mulVec (Tcal i y)) :=
              dotProduct_comm _ _
          _ = dotProduct (((H j (phi i j y)).mulVec ((G i j y).mulVec vVec)) ᵥ* G i j y) (Tcal i y) :=
              Matrix.dotProduct_mulVec _ _ _
          _ = dotProduct ((G i j y)ᵀ.mulVec ((H j (phi i j y)).mulVec ((G i j y).mulVec vVec))) (Tcal i y) := by
              rw [Matrix.mulVec_transpose]
          _ = dotProduct (Tcal i y) ((G i j y)ᵀ.mulVec ((H j (phi i j y)).mulVec ((G i j y).mulVec vVec))) :=
              dotProduct_comm _ _
          _ = dotProduct (Tcal i y) ((((G i j y)ᵀ * H j (phi i j y)) * G i j y).mulVec vVec) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = dotProduct (Tcal i y) ((H i y).mulVec vVec) := by
              rw [hQF.2.2 i j y hyO]
      rw [hcal]
      have hp := hW0x.2.2.2.2.2.2.2.2 ab1 ab2 z i hiIn (by rwa [hiEq]) v
      rwa [hiEq] at hp
    have hPair2 : bundleForm (H j (phi i j y)) ((G i j y).mulVec (Tcal i y))
        (∑ k : Fin 6, rayTheta A0 xi0 x v k • E0 x k ab1 ab2 z j) =
        lamT * c i j y * skyKod phi alpha Q x v ab1 ab2 z i := by
      rw [hGTcal]
      unfold bundleForm
      rw [smul_dotProduct, smul_eq_mul]
      have hpj := hW0x.2.2.2.2.2.2.2.2 ab1 ab2 z j hjIn (by rwa [hjEq]) v
      rw [hjEq] at hpj
      change lamT * bundleForm (H j (phi i j y)) (Tcal j (phi i j y))
        (∑ k, rayTheta A0 xi0 x v k • E0 x k ab1 ab2 z j) = _
      rw [hpj]
      -- `skyKod j = c i j y * skyKod i` via `hCon.2.2.2.2`
      have hskyRel : skyKod phi alpha Q x v ab1 ab2 z j = c i j y * skyKod phi alpha Q x v ab1 ab2 z i := by
        unfold skyKod
        have hcompEv : (fun x' => atlasCoord phi (Q x' ab1 ab2 z) j) =ᶠ[𝓝 x]
            phi i j ∘ fun x' => atlasCoord phi (Q x' ab1 ab2 z) i := by
          obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
          have hki : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k i :=
            (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiIn).1
          have hcontX : ContinuousAt (fun x' : MPt => (x', z)) x := continuousAt_id.prodMk continuousAt_const
          have hInIEv : ∀ᶠ x' in 𝓝 x, AtlasInChart O (Q x' ab1 ab2 z) i := by
            filter_upwards [hcontX.tendsto.eventually hNearK,
              hcontX.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki))]
              with x' h1 h2
            exact (hAt.2.2.2.2.2.2.1 (Q x' ab1 ab2 z).1 k i (Q x' ab1 ab2 z).2 h1 h2).1
          have hDiffI : DifferentiableAt ℂ (fun x' => atlasCoord phi (Q x' ab1 ab2 z) i) x :=
            d78_atlasCoord_slice_x_diff hAt hNearK hDiffK hiIn
          filter_upwards [hInIEv, hDiffI.continuousAt.preimage_mem_nhds ((hAt.2.1 i j).1.mem_nhds (by rwa [← hiEq] at hyO))]
            with x' hx'I hx'O
          have hx'J := (hAt.2.2.2.2.2.2.1 (Q x' ab1 ab2 z).1 i j (Q x' ab1 ab2 z).2 hx'I hx'O).1
          exact (d78_atlasCoord_overlap hAt hx'I hx'J).2.symm
        have hDiffI : DifferentiableAt ℂ (fun x' => atlasCoord phi (Q x' ab1 ab2 z) i) x := by
          obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
          exact d78_atlasCoord_slice_x_diff hAt hNearK hDiffK hiIn
        have hDphi : DifferentiableAt ℂ (phi i j) (atlasCoord phi (Q x ab1 ab2 z) i) :=
          ((hAt.2.2.2.1 i j) _ (by rwa [hiEq])).differentiableAt ((hAt.2.1 i j).1.mem_nhds (by rwa [hiEq]))
        rw [hcompEv.fderiv_eq, fderiv_comp x hDphi hDiffI, ContinuousLinearMap.comp_apply, hjEq, hiEq]
        exact hCon.2.2.2.2 i j y hyO _
      rw [hskyRel]; ring
    have hlam_eq : lamT = (c i j y)⁻¹ := by
      have heq : lamT * c i j y * skyKod phi alpha Q x v ab1 ab2 z i = 1 * skyKod phi alpha Q x v ab1 ab2 z i := by
        rw [one_mul, ← hPair2, hPair1]
      have hmul1 : lamT * c i j y = 1 := mul_right_cancel₀ hvNe heq
      have hcne : c i j y ≠ 0 := d78_atlas_c_ne_zero hAt hCon.1 hyO
      exact eq_inv_of_mul_eq_one_left hmul1
    rw [hlam_eq] at hGTcal
    exact ⟨hGTcal, _, hGYcal⟩
  -- Define `aAff i j y` as the unique scalar in `G i j y *ᵥ Y i y = Y j (phi i j y) + aAff i j y • Tcal j (phi i j y)`
  let aAff : ι → ι → (Fin 5 → ℂ) → ℂ := fun i j y =>
    if h : ∃ aVal : ℂ, (G i j y).mulVec (Y i y) = Y j (phi i j y) + aVal • Tcal j (phi i j y)
    then Classical.choose h else 0
  have haAff_eq : ∀ i j, ∀ y ∈ O' i j,
      (G i j y).mulVec (Y i y) = Y j (phi i j y) + aAff i j y • Tcal j (phi i j y) := by
    intro i j y hy
    have hex := (hOverRel i j y hy).2
    simp only [aAff, dite_eq_left hex]
    exact Classical.choose_spec hex
  have haAff_uniq : ∀ i j, ∀ y ∈ O' i j, ∀ aVal : ℂ,
      (G i j y).mulVec (Y i y) = Y j (phi i j y) + aVal • Tcal j (phi i j y) → aVal = aAff i j y := by
    intro i j y hy aVal hVal
    have h1 := haAff_eq i j y hy
    have hsub : (aVal - aAff i j y) • Tcal j (phi i j y) = 0 := by
      rw [sub_smul, sub_eq_zero]
      have h2 := hVal.symm.trans h1
      exact add_left_cancel h2
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hTcal_ne j (phi i j y) (hV'subV j hy.2)))
  have hTor : IsCalibratedAffineTorsor V' O' phi c aAff := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      refine d78_vec_ratio_diff (hAt'.2.1 i j).1
        (u := fun y => (G i j y).mulVec (Y i y) - Y j (phi i j y))
        (v := fun y => Tcal j (phi i j y))
        ?_ ?_ (fun y hy => hTcal_ne j (phi i j y) (hV'subV j hy.2))
        (fun y hy => by rw [haAff_eq i j y hy, add_sub_cancel_left])
      · have hGY : DifferentiableOn ℂ (fun y => (G i j y).mulVec (Y i y)) (O' i j) := by
          intro y hy
          refine differentiableWithinAt_pi.mpr fun m => ?_
          have hrow : (fun z => ((G i j z).mulVec (Y i z)) m) = fun z => ∑ k : Fin 6, G i j z m k * Y i z k := by
            funext z; simp [Matrix.mulVec, dotProduct]
          rw [hrow]
          exact DifferentiableWithinAt.fun_sum fun k _ =>
            ((hBun.1 i j m k).mono (fun z hz => hz.1.1) y hy).mul
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).differentiableAt.comp_differentiableWithinAt y
                ((hAffSub.1 i).1.mono (hV'subU i) y hy.1.2 |>.mono (fun z hz => hz.1.2)))
        have hYj : DifferentiableOn ℂ (fun y => Y j (phi i j y)) (O' i j) :=
          ((hAffSub.1 j).1.mono (hV'subU j)).comp (hAt'.2.2.2.1 i j) (fun y hy => hy.2)
        exact hGY.sub hYj
      · exact ((hTcal_diff j).mono (hV'subV j)).comp (hAt'.2.2.2.1 i j) (fun y hy => hy.2)
    · intro i y hy
      have hyO : y ∈ O' i i := by rw [(hAt'.2.2.1 i).1]; exact hy
      have h1 : (G i i y).mulVec (Y i y) = Y i (phi i i y) + (0 : ℂ) • Tcal i (phi i i y) := by
        rw [hBun.2.1 i y (hV'subU i hy), Matrix.one_mulVec, (hAt'.2.2.1 i).2 y hy, zero_smul, add_zero]
      exact (haAff_uniq i i y hyO 0 h1).symm
    · intro i j l y hy1 hy2
      have hcoc := hAt'.2.2.2.2.2.2.1 i j l y hy1 hy2
      have hGcoc := hBun.2.2 i j l y hy1.1.1 hy2.1.1
      have h1 : (G i l y).mulVec (Y i y) =
          Y l (phi i l y) + (aAff j l (phi i j y) + (c j l (phi i j y))⁻¹ * aAff i j y) • Tcal l (phi i l y) := by
        rw [← hGcoc, ← Matrix.mulVec_mulVec, haAff_eq i j y hy1, Matrix.mulVec_add, Matrix.mulVec_smul,
          haAff_eq j l (phi i j y) hy2, (hOverRel j l (phi i j y) hy2).1, hcoc.2, smul_smul, add_assoc, ← add_smul]
        congr 2; ring
      exact (haAff_uniq i l y hcoc.1 _ h1).symm
  -- Re-represent `Q` into `V'` near `0` (exact equality at `x = 0`)
  obtain ⟨W_cov, hW_cov, hCovProp⟩ := d78_sky_covered_by_open hInc V' hV'open hV'sat
  let Q' : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ) := fun x ab1 ab2 z =>
    if x = 0 then Q 0 ab1 ab2 z
    else if (Q x ab1 ab2 z).2 ∈ V' (Q x ab1 ab2 z).1 then Q x ab1 ab2 z
    else if h : ∃ j : ι, AtlasInChart O (Q x ab1 ab2 z) j ∧ atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j
      then (Classical.choose h, atlasCoord phi (Q x ab1 ab2 z) (Classical.choose h))
      else Q x ab1 ab2 z
  have hQ'0 : ∀ ab1 ab2 z, Q' 0 ab1 ab2 z = Q 0 ab1 ab2 z := fun ab1 ab2 z => by simp [Q']
  have hQ'same : ∀ x ∈ W_cov, ∀ ab1 ab2 z,
      AtlasSame O phi (Q' x ab1 ab2 z) (Q x ab1 ab2 z) ∧ (Q' x ab1 ab2 z).2 ∈ V' (Q' x ab1 ab2 z).1 := by
    intro x hx ab1 ab2 z
    by_cases hx0 : x = 0
    · subst hx0
      rw [hQ'0]
      have hInSelf : AtlasInChart O (Q 0 ab1 ab2 z) (Q 0 ab1 ab2 z).1 := by
        obtain ⟨j, hNear, _⟩ := hWhol ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW_inc, Set.mem_univ z⟩
        have hj := hNear.self_of_nhds
        have hU : (Q 0 ab1 ab2 z).2 ∈ U (Q 0 ab1 ab2 z).1 := (hAt.2.1 _ _).2 hj
        show (Q 0 ab1 ab2 z).2 ∈ O (Q 0 ab1 ab2 z).1 (Q 0 ab1 ab2 z).1
        rw [(hAt.2.2.1 _).1]; exact hU
      have hSelfEq : atlasCoord phi (Q 0 ab1 ab2 z) (Q 0 ab1 ab2 z).1 = (Q 0 ab1 ab2 z).2 :=
        (hAt.2.2.1 _).2 _ ((hAt.2.1 _ _).2 hInSelf)
      refine ⟨⟨hInSelf, hSelfEq⟩, ?_⟩
      simpa only [hSelfEq] using hV'sat ab1 ab2 z (Q 0 ab1 ab2 z).1 hInSelf
    · by_cases hmem : (Q x ab1 ab2 z).2 ∈ V' (Q x ab1 ab2 z).1
      · have hQeq : Q' x ab1 ab2 z = Q x ab1 ab2 z := by
          simp only [Q', ite_eq_right hx0, ite_eq_left hmem]
        rw [hQeq]
        have hU : (Q x ab1 ab2 z).2 ∈ U (Q x ab1 ab2 z).1 := hV'subU _ hmem
        exact ⟨⟨by rw [(hAt.2.2.1 _).1]; exact hU, (hAt.2.2.1 _).2 _ hU⟩, hmem⟩
      · have hex := hCovProp x hx ab1 ab2 z
        have hQeq : Q' x ab1 ab2 z = (Classical.choose hex, atlasCoord phi (Q x ab1 ab2 z) (Classical.choose hex)) := by
          simp only [Q', ite_eq_right hx0, ite_eq_right hmem, dite_eq_left hex]
        rw [hQeq]
        have hsp := Classical.choose_spec hex
        exact ⟨⟨hAt.2.2.2.2.1 _ _ hsp.1, hAt.2.2.2.2.2.1 _ _ _ hsp.1⟩, hsp.2⟩
  have hQ'InChart : ∀ x ∈ W_cov, ∀ ab1 ab2 z j,
      (AtlasInChart O' (Q' x ab1 ab2 z) j ↔ AtlasInChart O (Q x ab1 ab2 z) j ∧ atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j) ∧
      (AtlasInChart O' (Q' x ab1 ab2 z) j → atlasCoord phi (Q' x ab1 ab2 z) j = atlasCoord phi (Q x ab1 ab2 z) j) := by
    intro x hx ab1 ab2 z j
    have hs := hQ'same x hx ab1 ab2 z
    have hiff : AtlasInChart O' (Q' x ab1 ab2 z) j ↔ AtlasInChart O (Q x ab1 ab2 z) j ∧ atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j := by
      constructor
      · intro hIn
        obtain ⟨hInO, hEq⟩ := d78_atlasInChart_of_same hAt hs.1 hIn.1.1
        exact ⟨hInO, by show atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j; rw [hEq]; exact hIn.2⟩
      · rintro ⟨hInO, hMemV⟩
        obtain ⟨hIn', hEq'⟩ := d78_atlasInChart_of_same hAt (d78_atlasSame_symm hAt hs.1) hInO
        exact ⟨⟨hIn', hs.2⟩, by show atlasCoord phi (Q' x ab1 ab2 z) j ∈ V' j; rwa [hEq']⟩
    refine ⟨hiff, fun hIn => (d78_atlasInChart_of_same hAt hs.1 hIn.1.1).2.symm⟩
  -- Shrink `W_sky` open inside `W0 ∩ W_cov`
  obtain ⟨W_sky, hW_skySub, hW_skyOpen, h0W_sky⟩ := mem_nhds_iff.mp (Filter.inter_mem (hW0Open.mem_nhds h0W0) hW_cov)
  -- Define `tauAff x ab1 ab2 z i` via `∑ k, xi0 x k • E0 x k ab1 ab2 z i = Y i y + tau • Tcal i y`
  let tauAff : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ := fun x ab1 ab2 z i =>
    let y := atlasCoord phi (Q' x ab1 ab2 z) i
    if h : ∃ t : ℂ, (∑ k : Fin 6, xi0 x k • E0 x k ab1 ab2 z i) = Y i y + t • Tcal i y
    then Classical.choose h else 0
  have htauAff_eq : ∀ x ∈ W_sky, ∀ ab1 ab2 z i, AtlasInChart O' (Q' x ab1 ab2 z) i →
      let y := atlasCoord phi (Q' x ab1 ab2 z) i
      (∑ k : Fin 6, xi0 x k • E0 x k ab1 ab2 z i) = Y i y + tauAff x ab1 ab2 z i • Tcal i y := by
    intro x hx ab1 ab2 z i hi y
    have hW0x := hW0Sub (hW_skySub hx).1
    have hQ'c := hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i
    have hiO : AtlasInChart O (Q x ab1 ab2 z) i := (hQ'c.1.mp hi).1
    have hyV' : y ∈ V' i := by dsimp only [y]; rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
    have hyV : y ∈ V i := hV'subV i hyV'
    obtain ⟨tRaw, htRaw⟩ := (hW0x.2.2.1.2.2.2 ab1 ab2 z i hiO).2.2.2.1
    rw [← hQ'c.2 hi] at htRaw
    have hr := hrCalProp i y hyV
    have hex : ∃ t : ℂ, (∑ k : Fin 6, xi0 x k • E0 x k ab1 ab2 z i) = Y i y + t • Tcal i y := by
      refine ⟨tRaw * (rCal i y)⁻¹, ?_⟩
      rw [htRaw, hr.2, smul_smul]; congr 2; field_simp [hr.1]
    simp only [tauAff, y, dite_eq_left hex]
    exact Classical.choose_spec hex
  have htauAff_uniq : ∀ x ∈ W_sky, ∀ ab1 ab2 z i, AtlasInChart O' (Q' x ab1 ab2 z) i →
      ∀ t : ℂ, (∑ k : Fin 6, xi0 x k • E0 x k ab1 ab2 z i) =
        Y i (atlasCoord phi (Q' x ab1 ab2 z) i) + t • Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i) →
      t = tauAff x ab1 ab2 z i := by
    intro x hx ab1 ab2 z i hi t ht
    have h1 := htauAff_eq x hx ab1 ab2 z i hi
    have hyV' : atlasCoord phi (Q' x ab1 ab2 z) i ∈ V' i := by
      have hQ'c := hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i
      rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
    have hsub : (t - tauAff x ab1 ab2 z i) • Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel (ht.symm.trans h1)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hTcal_ne i _ (hV'subV i hyV')))
  -- Build `C : CalibratedAffineTuple ι`
  let C : CalibratedAffineTuple ι :=
    { U := V', O := O', phi := phi, alpha := alpha, c := c, Q := Q',
      a := aAff, tau := tauAff, e0 := 1, beta0 := 1 }
  -- Verify `IsSkyIncidence V' O' phi alpha c Q'`
  have hInc' : IsSkyIncidence V' O' phi alpha c Q' := by
    refine ⟨hAt', hCon', ⟨W_sky, hW_skyOpen.mem_nhds h0W_sky, ?_⟩, ?_⟩
    · intro ab1 ab2 ⟨x, z⟩ ⟨hx, _⟩
      obtain ⟨j, hjIn, hjV'⟩ := hCovProp x (hW_skySub hx).2 ab1 ab2 z
      have hW0x := hW0Sub (hW_skySub hx).1
      obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
      have hkj : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k j :=
        (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hjIn).1
      have hDiffJ_Q : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) j) (x, z) := by
        have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) j) =ᶠ[𝓝 (x, z)]
            fun p => phi k j (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
          filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj)]
            with p h1 h2
          exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k j (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
        exact ((((hAt.2.2.2.1 k j) _ hkj).differentiableAt ((hAt.2.1 k j).1.mem_nhds hkj)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
      have hInJEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), AtlasInChart O' (Q' p.1 ab1 ab2 p.2) j := by
        filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_skyOpen.mem_nhds hx),
          hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj),
          hDiffJ_Q.continuousAt.preimage_mem_nhds ((hV'open j).mem_nhds hjV')] with p hpW h1 h2 h3
        have hpIn : AtlasInChart O (Q p.1 ab1 ab2 p.2) j :=
          (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k j (Q p.1 ab1 ab2 p.2).2 h1 h2).1
        exact (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 j).1.mpr ⟨hpIn, h3⟩
      have hEqEv : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) j) =ᶠ[𝓝 (x, z)]
          fun p => atlasCoord phi (Q p.1 ab1 ab2 p.2) j := by
        filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_skyOpen.mem_nhds hx), hInJEv] with p hpW hpIn
        exact (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 j).2 hpIn
      exact ⟨j, hInJEv, hDiffJ_Q.congr_of_eventuallyEq hEqEv⟩
    · filter_upwards [hW_skyOpen.mem_nhds h0W_sky] with x hx
      have hSky := (hW0Sub (hW_skySub hx).1).2.1
      have hSame : ∀ ab1 ab2 z, AtlasSame O phi (Q' x ab1 ab2 z) (Q x ab1 ab2 z) ∧
          (Q' x ab1 ab2 z).2 ∈ V' (Q' x ab1 ab2 z).1 := hQ'same x (hW_skySub hx).2
      have hEqX : ∀ ab1 ab2 z j, AtlasInChart O' (Q' x ab1 ab2 z) j →
          (fun z' => atlasCoord phi (Q' x ab1 ab2 z') j) =ᶠ[𝓝 z] (fun z' => atlasCoord phi (Q x ab1 ab2 z') j) := by
        intro ab1 ab2 z j hj
        obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨(hW0Sub (hW_skySub hx).1).1, Set.mem_univ z⟩
        have hcontZ : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z := continuousAt_const.prodMk continuousAt_id
        have hjO : AtlasInChart O (Q x ab1 ab2 z) j := ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z j).1.mp hj).1
        have hkj : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k j :=
          (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hjO).1
        have hDiffJ : DifferentiableAt ℂ (fun z' => atlasCoord phi (Q x ab1 ab2 z') j) z := by
          have hev : (fun z' => atlasCoord phi (Q x ab1 ab2 z') j) =ᶠ[𝓝 z]
              fun z' => phi k j (atlasCoord phi (Q x ab1 ab2 z') k) := by
            filter_upwards [hcontZ.tendsto.eventually hNearK,
              hcontZ.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj))]
              with z' h1 h2
            exact (hAt.2.2.2.2.2.2.1 (Q x ab1 ab2 z').1 k j (Q x ab1 ab2 z').2 h1 h2).2.symm
          have hcompJ : DifferentiableAt ℂ (fun z' => phi k j (atlasCoord phi (Q x ab1 ab2 z') k)) z :=
            (((hAt.2.2.2.1 k j) _ hkj).differentiableAt ((hAt.2.1 k j).1.mem_nhds hkj)).comp z
              (hDiffK.comp z ((differentiableAt_const x).prodMk differentiableAt_id))
          exact hcompJ.congr_of_eventuallyEq hev
        have hjV' : atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j := ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z j).1.mp hj).2
        filter_upwards [hcontZ.tendsto.eventually hNearK,
          hcontZ.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj)),
          hDiffJ.continuousAt.preimage_mem_nhds ((hV'open j).mem_nhds hjV')] with z' h1 h2 h3
        have hz'In : AtlasInChart O (Q x ab1 ab2 z') j :=
          (hAt.2.2.2.2.2.2.1 (Q x ab1 ab2 z').1 k j (Q x ab1 ab2 z').2 h1 h2).1
        exact (hQ'InChart x (hW_skySub hx).2 ab1 ab2 z' j).2 ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z' j).1.mpr ⟨hz'In, h3⟩)
      have hEqXZ : ∀ ab1 ab2 z j, AtlasInChart O' (Q' x ab1 ab2 z) j →
          (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) j) =ᶠ[𝓝 (x, z)]
            (fun p => atlasCoord phi (Q p.1 ab1 ab2 p.2) j) := by
        intro ab1 ab2 z j hj
        obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨(hW0Sub (hW_skySub hx).1).1, Set.mem_univ z⟩
        have hjO : AtlasInChart O (Q x ab1 ab2 z) j := ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z j).1.mp hj).1
        have hkj : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k j :=
          (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hjO).1
        have hDiffJ : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) j) (x, z) := by
          have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) j) =ᶠ[𝓝 (x, z)]
              fun p => phi k j (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
            filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj)]
              with p h1 h2
            exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k j (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
          exact ((((hAt.2.2.2.1 k j) _ hkj).differentiableAt ((hAt.2.1 k j).1.mem_nhds hkj)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
        have hjV' : atlasCoord phi (Q x ab1 ab2 z) j ∈ V' j := ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z j).1.mp hj).2
        filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_skyOpen.mem_nhds hx),
          hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj),
          hDiffJ.continuousAt.preimage_mem_nhds ((hV'open j).mem_nhds hjV')] with p hpW h1 h2 h3
        have hpIn : AtlasInChart O (Q p.1 ab1 ab2 p.2) j :=
          (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k j (Q p.1 ab1 ab2 p.2).2 h1 h2).1
        exact (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 j).2 ((hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 j).1.mpr ⟨hpIn, h3⟩)
      have hSkyKodEq : ∀ v ab1 ab2 z j, AtlasInChart O' (Q' x ab1 ab2 z) j →
          skyKod phi alpha Q' x v ab1 ab2 z j = skyKod phi alpha Q x v ab1 ab2 z j := by
        intro v ab1 ab2 z j hj
        unfold skyKod
        have hcontX : ContinuousAt (fun x' : MPt => (x', z)) x := continuousAt_id.prodMk continuousAt_const
        have hEv : (fun x' => atlasCoord phi (Q' x' ab1 ab2 z) j) =ᶠ[𝓝 x]
            (fun x' => atlasCoord phi (Q x' ab1 ab2 z) j) :=
          hcontX.tendsto.eventually (hEqXZ ab1 ab2 z j hj)
        rw [(hQ'InChart x (hW_skySub hx).2 ab1 ab2 z j).2 hj, hEv.fderiv_eq]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b z a' b' z' hp
        have hS1 := hSame a b z
        have hS2 := hSame a' b' z'
        have hmid := hSky.1 a b z a' b' z' hp
        have hO := d78_atlasSame_trans hAt (d78_atlasSame_trans hAt hS1.1 hmid) (d78_atlasSame_symm hAt hS2.1)
        exact ⟨⟨⟨hO.1, hS1.2⟩, by show phi _ _ _ ∈ V' _; rw [hO.2]; exact hS2.2⟩, hO.2⟩
      · intro a b z a' b' z' hS
        have hO := d78_atlasSame_trans hAt (d78_atlasSame_symm hAt (hSame a b z).1)
          (d78_atlasSame_trans hAt ⟨hS.1.1.1, hS.2⟩ (hSame a' b' z').1)
        exact hSky.2.1.1 a b z a' b' z' hO
      · intro a b z j hj
        rw [(hEqX a b z j hj).fderiv_eq]
        exact hSky.2.1.2 a b z j ((hQ'InChart x (hW_skySub hx).2 a b z j).1.mp hj).1
      · intro a b z j hj w
        rw [(hEqX a b z j hj).fderiv_eq, (hQ'InChart x (hW_skySub hx).2 a b z j).2 hj]
        exact hSky.2.2.1 a b z j ((hQ'InChart x (hW_skySub hx).2 a b z j).1.mp hj).1 w
      · obtain ⟨s, hsSec, hsNz⟩ := hSky.2.2.2.1
        refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, fun a b z j hj => hsNz a b z j ((hQ'InChart x (hW_skySub hx).2 a b z j).1.mp hj).1⟩
        · intro a b j; exact (hsSec.1 a b j).mono fun z hz => ((hQ'InChart x (hW_skySub hx).2 a b z j).1.mp hz).1
        · intro a b z j k hj hk
          rw [(hQ'InChart x (hW_skySub hx).2 a b z j).2 hj]
          exact hsSec.2.1 a b z j k ((hQ'InChart x (hW_skySub hx).2 a b z j).1.mp hj).1
            ((hQ'InChart x (hW_skySub hx).2 a b z k).1.mp hk).1
        · intro b z j hz1 h1 h2
          exact hsSec.2.2.1 b z j hz1 ((hQ'InChart x (hW_skySub hx).2 false b z j).1.mp h1).1
            ((hQ'InChart x (hW_skySub hx).2 true b (z.1⁻¹, z.2) j).1.mp h2).1
        · intro a z j hz2 h1 h2
          exact hsSec.2.2.2 a z j hz2 ((hQ'InChart x (hW_skySub hx).2 a false z j).1.mp h1).1
            ((hQ'InChart x (hW_skySub hx).2 a true (z.1, z.2⁻¹) j).1.mp h2).1
      · intro v hv
        apply hSky.2.2.2.2.1 v
        intro a b z j hj
        obtain ⟨k, hkIn, hkV'⟩ := hCovProp x (hW_skySub hx).2 a b z
        have hkIn' : AtlasInChart O' (Q' x a b z) k := (hQ'InChart x (hW_skySub hx).2 a b z k).1.mpr ⟨hkIn, hkV'⟩
        have hvk0 : skyKod phi alpha Q x v a b z k = 0 := by
          rw [← hSkyKodEq v a b z k hkIn']; exact hv a b z k hkIn'
        have hov := d78_atlasCoord_overlap hAt hkIn hj
        have hcompEv : (fun x' => atlasCoord phi (Q x' a b z) j) =ᶠ[𝓝 x]
            phi k j ∘ fun x' => atlasCoord phi (Q x' a b z) k := by
          obtain ⟨m, hNearM, hDiffM⟩ := hWhol a b (x, z) ⟨(hW0Sub (hW_skySub hx).1).1, Set.mem_univ z⟩
          have hmk : atlasCoord phi (Q x a b z) m ∈ O m k := (d78_atlasCoord_overlap hAt hNearM.self_of_nhds hkIn).1
          have hcontX : ContinuousAt (fun x' : MPt => (x', z)) x := continuousAt_id.prodMk continuousAt_const
          have hInKEv : ∀ᶠ x' in 𝓝 x, AtlasInChart O (Q x' a b z) k := by
            filter_upwards [hcontX.tendsto.eventually hNearM,
              hcontX.tendsto.eventually (hDiffM.continuousAt.preimage_mem_nhds ((hAt.2.1 m k).1.mem_nhds hmk))]
              with x' h1 h2
            exact (hAt.2.2.2.2.2.2.1 (Q x' a b z).1 m k (Q x' a b z).2 h1 h2).1
          have hDiffK : DifferentiableAt ℂ (fun x' => atlasCoord phi (Q x' a b z) k) x :=
            d78_atlasCoord_slice_x_diff hAt hNearM hDiffM hkIn
          filter_upwards [hInKEv, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hov.1)]
            with x' hx'K hx'O
          have hx'J := (hAt.2.2.2.2.2.2.1 (Q x' a b z).1 k j (Q x' a b z).2 hx'K hx'O).1
          exact (d78_atlasCoord_overlap hAt hx'K hx'J).2.symm
        have hDiffK : DifferentiableAt ℂ (fun x' => atlasCoord phi (Q x' a b z) k) x := by
          obtain ⟨m, hNearM, hDiffM⟩ := hWhol a b (x, z) ⟨(hW0Sub (hW_skySub hx).1).1, Set.mem_univ z⟩
          exact d78_atlasCoord_slice_x_diff hAt hNearM hDiffM hkIn
        have hDphi : DifferentiableAt ℂ (phi k j) (atlasCoord phi (Q x a b z) k) :=
          ((hAt.2.2.2.1 k j) _ hov.1).differentiableAt ((hAt.2.1 k j).1.mem_nhds hov.1)
        unfold skyKod at hvk0 ⊢
        rw [hcompEv.fderiv_eq, fderiv_comp x hDphi hDiffK, ContinuousLinearMap.comp_apply, ← hov.2,
          hCon.2.2.2.2 k j _ hov.1, hvk0, mul_zero]
      · intro s hsSec
        -- Extend `s` from `O'`-charts to ALL `O`-charts of `Q x` using `c k j`!
        let sExt : Bool → Bool → ℂ × ℂ → ι → ℂ := fun a b z j =>
          let k := Classical.choose (hCovProp x (hW_skySub hx).2 a b z)
          c k j (atlasCoord phi (Q x a b z) k) * s a b z k
        have hsExt_agree : ∀ a b z j, AtlasInChart O' (Q' x a b z) j → sExt a b z j = s a b z j := by
          intro a b z j hj
          let hex := hCovProp x (hW_skySub hx).2 a b z
          have hkIn' : AtlasInChart O' (Q' x a b z) (Classical.choose hex) :=
            (hQ'InChart x (hW_skySub hx).2 a b z (Classical.choose hex)).1.mpr (Classical.choose_spec hex)
          have hEq := hsSec.2.1 a b z (Classical.choose hex) j hkIn' hj
          rw [(hQ'InChart x (hW_skySub hx).2 a b z (Classical.choose hex)).2 hkIn'] at hEq
          exact hEq.symm
        have hsExt_trans : ∀ a b z i j, AtlasInChart O (Q x a b z) i → AtlasInChart O (Q x a b z) j →
            sExt a b z j = c i j (atlasCoord phi (Q x a b z) i) * sExt a b z i := by
          intro a b z i j hi hj
          let hex := hCovProp x (hW_skySub hx).2 a b z
          let k := Classical.choose hex
          have hkIn : AtlasInChart O (Q x a b z) k := (Classical.choose_spec hex).1
          have hki := d78_atlasCoord_overlap hAt hkIn hi
          have hij := d78_atlasCoord_overlap hAt hi hj
          have hcoc := hCon.1.2.2 k i j (atlasCoord phi (Q x a b z) k) hki.1 (by rw [hki.2]; exact hij.1)
          rw [hki.2] at hcoc
          dsimp only [sExt]
          change c k j (atlasCoord phi (Q x a b z) k) * s a b z k =
            c i j (atlasCoord phi (Q x a b z) i) * (c k i (atlasCoord phi (Q x a b z) k) * s a b z k)
          rw [← hcoc]; ring
        have hsExtSec : IsSkyLineSection O phi c (Q x) 0 0 sExt := by
          refine ⟨?_, hsExt_trans, ?_, ?_⟩
          · intro a b j z hz
            obtain ⟨k, hkIn, hkV'⟩ := hCovProp x (hW_skySub hx).2 a b z
            have hkIn' : AtlasInChart O' (Q' x a b z) k := (hQ'InChart x (hW_skySub hx).2 a b z k).1.mpr ⟨hkIn, hkV'⟩
            obtain ⟨m, hNearM, hDiffM⟩ := hWhol a b (x, z) ⟨(hW0Sub (hW_skySub hx).1).1, Set.mem_univ z⟩
            have hcontZ : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z := continuousAt_const.prodMk continuousAt_id
            have hmk : atlasCoord phi (Q x a b z) m ∈ O m k := (d78_atlasCoord_overlap hAt hNearM.self_of_nhds hkIn).1
            have hDiffK : DifferentiableAt ℂ (fun z' => atlasCoord phi (Q x a b z') k) z := by
              have hev : (fun z' => atlasCoord phi (Q x a b z') k) =ᶠ[𝓝 z]
                  fun z' => phi m k (atlasCoord phi (Q x a b z') m) := by
                filter_upwards [hcontZ.tendsto.eventually hNearM,
                  hcontZ.tendsto.eventually (hDiffM.continuousAt.preimage_mem_nhds ((hAt.2.1 m k).1.mem_nhds hmk))]
                  with z' h1 h2
                exact (hAt.2.2.2.2.2.2.1 (Q x a b z').1 m k (Q x a b z').2 h1 h2).2.symm
              have hcompK : DifferentiableAt ℂ (fun z' => phi m k (atlasCoord phi (Q x a b z') m)) z :=
                (((hAt.2.2.2.1 m k) _ hmk).differentiableAt ((hAt.2.1 m k).1.mem_nhds hmk)).comp z
                  (hDiffM.comp z ((differentiableAt_const x).prodMk differentiableAt_id))
              exact hcompK.congr_of_eventuallyEq hev
            have hkj : atlasCoord phi (Q x a b z) k ∈ O k j := (d78_atlasCoord_overlap hAt hkIn hz).1
            have hInK'Ev : ∀ᶠ z' in 𝓝 z, AtlasInChart O' (Q' x a b z') k ∧ AtlasInChart O (Q x a b z') j := by
              filter_upwards [hcontZ.tendsto.eventually hNearM,
                hcontZ.tendsto.eventually (hDiffM.continuousAt.preimage_mem_nhds ((hAt.2.1 m k).1.mem_nhds hmk)),
                hDiffK.continuousAt.preimage_mem_nhds ((hV'open k).mem_nhds hkV'),
                hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj)] with z' h1 h2 h3 h4
              have hk' := (hAt.2.2.2.2.2.2.1 (Q x a b z').1 m k (Q x a b z').2 h1 h2).1
              have hj' := (hAt.2.2.2.2.2.2.1 (Q x a b z').1 k j (Q x a b z').2 hk' h4).1
              exact ⟨(hQ'InChart x (hW_skySub hx).2 a b z' k).1.mpr ⟨hk', h3⟩, hj'⟩
            have hEv : (fun z' => sExt a b z' j) =ᶠ[𝓝 z] fun z' => c k j (atlasCoord phi (Q x a b z') k) * s a b z' k := by
              filter_upwards [hInK'Ev] with z' ⟨hk'z, hj'z⟩
              rw [hsExt_trans a b z' k j ((hQ'InChart x (hW_skySub hx).2 a b z' k).1.mp hk'z).1 hj'z,
                hsExt_agree a b z' k hk'z]
            have hskDiff : DifferentiableAt ℂ (fun z' => s a b z' k) z :=
              (hsSec.1 a b k z hkIn').differentiableAt (hInK'Ev.mono fun z' hz' => hz'.1)
            have hckDiff : DifferentiableAt ℂ (fun z' => c k j (atlasCoord phi (Q x a b z') k)) z :=
              ((hCon.1.1 k j _ hkj).differentiableAt ((hAt.2.1 k j).1.mem_nhds hkj)).comp z hDiffK
            exact ((hckDiff.mul hskDiff).congr_of_eventuallyEq hEv).differentiableWithinAt
          · intro b z j hz1 h1 h2
            obtain ⟨k, hkIn, hkV'⟩ := hCovProp x (hW_skySub hx).2 false b z
            have hsame : AtlasSame O phi (Q x false b z) (Q x true b (z.1⁻¹, z.2)) :=
              hSky.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨Bool.false_ne_true, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
            obtain ⟨hkIn2, hkEq2⟩ := d78_atlasInChart_of_same hAt hsame hkIn
            have hk1' : AtlasInChart O' (Q' x false b z) k := (hQ'InChart x (hW_skySub hx).2 false b z k).1.mpr ⟨hkIn, hkV'⟩
            have hk2' : AtlasInChart O' (Q' x true b (z.1⁻¹, z.2)) k :=
              (hQ'InChart x (hW_skySub hx).2 true b (z.1⁻¹, z.2) k).1.mpr ⟨hkIn2, by rwa [hkEq2]⟩
            rw [hsExt_trans false b z k j hkIn h1, hsExt_trans true b (z.1⁻¹, z.2) k j hkIn2 h2,
              hsExt_agree false b z k hk1', hsExt_agree true b (z.1⁻¹, z.2) k hk2', hkEq2,
              hsSec.2.2.1 b z k hz1 hk1' hk2']
            simp only [zpow_zero, one_mul]
          · intro a z j hz2 h1 h2
            obtain ⟨k, hkIn, hkV'⟩ := hCovProp x (hW_skySub hx).2 a false z
            have hsame : AtlasSame O phi (Q x a false z) (Q x a true (z.1, z.2⁻¹)) :=
              hSky.1 a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz2, rfl⟩⟩
            obtain ⟨hkIn2, hkEq2⟩ := d78_atlasInChart_of_same hAt hsame hkIn
            have hk1' : AtlasInChart O' (Q' x a false z) k := (hQ'InChart x (hW_skySub hx).2 a false z k).1.mpr ⟨hkIn, hkV'⟩
            have hk2' : AtlasInChart O' (Q' x a true (z.1, z.2⁻¹)) k :=
              (hQ'InChart x (hW_skySub hx).2 a true (z.1, z.2⁻¹) k).1.mpr ⟨hkIn2, by rwa [hkEq2]⟩
            rw [hsExt_trans a false z k j hkIn h1, hsExt_trans a true (z.1, z.2⁻¹) k j hkIn2 h2,
              hsExt_agree a false z k hk1', hsExt_agree a true (z.1, z.2⁻¹) k hk2', hkEq2,
              hsSec.2.2.2 a z k hz2 hk1' hk2']
            simp only [zpow_zero, one_mul]
        obtain ⟨v, hv⟩ := hSky.2.2.2.2.2.1 sExt hsExtSec
        refine ⟨v, fun a b z j hj => ?_⟩
        rw [← hsExt_agree a b z j hj, hSkyKodEq v a b z j hj]
        exact hv a b z j ((hQ'InChart x (hW_skySub hx).2 a b z j).1.mp hj).1
      · intro a b z j hj
        rw [(hEqXZ a b z j hj).fderiv_eq]
        exact hSky.2.2.2.2.2.2 a b z j ((hQ'InChart x (hW_skySub hx).2 a b z j).1.mp hj).1
  -- Core pairing identity on `W_sky`: `metricPair (g x) v u = affineVerticalPairing C x ab1 ab2 z i v w u`
  -- AND `metricPair (g x) v v = 0` for every `(v, w) ∈ ker dq`!
  have hDiffTau : ∀ ab1 ab2 i, DifferentiableOn ℂ (fun p : MPt × (ℂ × ℂ) => tauAff p.1 ab1 ab2 p.2 i)
      {p | p.1 ∈ W_sky ∧ AtlasInChart O' (Q' p.1 ab1 ab2 p.2) i} := by
    intro ab1 ab2 i ⟨x, z⟩ ⟨hx, hi⟩
    have hW0x := hW0Sub (hW_skySub hx).1
    have hQ'c := hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i
    have hiO : AtlasInChart O (Q x ab1 ab2 z) i := (hQ'c.1.mp hi).1
    have hyV' : atlasCoord phi (Q' x ab1 ab2 z) i ∈ V' i := by rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
    have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_sky ∧ AtlasInChart O' (Q' p.1 ab1 ab2 p.2) i := by
      obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
      have hki : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k i := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
      have hDiffI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) := by
        have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
            fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
          filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
            with p h1 h2
          exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
        exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
      filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_skyOpen.mem_nhds hx),
        hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki),
        hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds (by rwa [← hQ'c.2 hi]))]
        with p hpW h1 h2 h3
      have hpIn : AtlasInChart O (Q p.1 ab1 ab2 p.2) i :=
        (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).1
      exact ⟨hpW, (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).1.mpr ⟨hpIn, h3⟩⟩
    obtain ⟨m, hm⟩ : ∃ m : Fin 6, Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i) m ≠ 0 := by
      by_contra hall
      apply hTcal_ne i _ (hV'subV i hyV')
      funext m; by_contra h; exact hall ⟨m, h⟩
    have hqDiff : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) := by
      obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
      have hki : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k i := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
      have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
          fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
        filter_upwards [hInEv, hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
          with p ⟨hpW, hpIn'⟩ h1 h2
        rw [(hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).2 hpIn']
        exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
      exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
    have hTcalM : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) m) (x, z) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).differentiableAt.comp (x, z)
        (((hTcal_diff i _ (hV'subV i hyV')).differentiableAt ((hVnbhd.1 i).1.mem_nhds (hV'subV i hyV'))).comp (x, z) hqDiff)
    have hYM : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) m) (x, z) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).differentiableAt.comp (x, z)
        ((((hAffSub.1 i).1 _ (hV'subU i hyV')).differentiableAt ((hAt.1 i).mem_nhds (hV'subU i hyV'))).comp (x, z) hqDiff)
    have hSumM : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => (∑ k : Fin 6, xi0 p.1 k • E0 p.1 k ab1 ab2 p.2 i) m) (x, z) := by
      have hrew : (fun p : MPt × (ℂ × ℂ) => (∑ k : Fin 6, xi0 p.1 k • E0 p.1 k ab1 ab2 p.2 i) m) =
          fun p => ∑ k : Fin 6, xi0 p.1 k * E0 p.1 k ab1 ab2 p.2 i m := by
        funext p; simp [Finset.sum_apply]
      rw [hrew]
      refine DifferentiableAt.fun_sum fun k _ => ?_
      have hxiD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => xi0 p.1 k) (x, z) := by
        have hxi1 : DifferentiableAt ℂ (fun y : MPt => xi0 y k) x :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).differentiableAt.comp x hW0x.2.2.1.2.1
        exact hxi1.comp (x, z) (differentiableAt_fst (𝕜 := ℂ))
      have hED : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => E0 p.1 k ab1 ab2 p.2 i m) (x, z) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).differentiableAt.comp (x, z)
          ((hW0x.2.2.1.2.2.2 ab1 ab2 z i hiO).2.1 k)
      exact hxiD.mul hED
    have hEvFormula : (fun p : MPt × (ℂ × ℂ) => tauAff p.1 ab1 ab2 p.2 i) =ᶠ[𝓝 (x, z)]
        fun p => ((∑ k : Fin 6, xi0 p.1 k • E0 p.1 k ab1 ab2 p.2 i) m - Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) m) *
          (Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) m)⁻¹ := by
      filter_upwards [hInEv, hTcalM.continuousAt.eventually_ne hm] with p ⟨hpW, hpIn⟩ hTm
      have h1 := congrFun (htauAff_eq p.1 hpW ab1 ab2 p.2 i hpIn) m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, add_sub_cancel_left, mul_inv_cancel_right₀ hTm]
    exact (((hSumM.sub hYM).mul (hTcalM.fun_inv hm)).congr_of_eventuallyEq hEvFormula).differentiableWithinAt
  have hKerTheta : ∀ x ∈ W_sky, ∀ ab1 ab2 z i, AtlasInChart O' (Q' x ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) (v, w) = 0 →
        (∑ l : Fin 6, rayTheta A0 xi0 x v l • E0 x l ab1 ab2 z i) =
          fderiv ℂ (fun p : MPt × (ℂ × ℂ) => tauAff p.1 ab1 ab2 p.2 i) (x, z) (v, w) •
            Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i) := by
    intro x hx ab1 ab2 z i hi v w hker
    have hW0x := hW0Sub (hW_skySub hx).1
    have hQ'c := hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i
    have hiO : AtlasInChart O (Q x ab1 ab2 z) i := (hQ'c.1.mp hi).1
    have hyV' : atlasCoord phi (Q' x ab1 ab2 z) i ∈ V' i := by rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
    have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_sky ∧ AtlasInChart O' (Q' p.1 ab1 ab2 p.2) i := by
      obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
      have hki : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k i := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
      have hDiffI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) := by
        have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
            fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
          filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
            with p h1 h2
          exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
        exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
      filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_skyOpen.mem_nhds hx),
        hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki),
        hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds (by rwa [← hQ'c.2 hi]))]
        with p hpW h1 h2 h3
      have hpIn : AtlasInChart O (Q p.1 ab1 ab2 p.2) i :=
        (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).1
      exact ⟨hpW, (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).1.mpr ⟨hpIn, h3⟩⟩
    have hqEqEv : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
        fun p => atlasCoord phi (Q p.1 ab1 ab2 p.2) i :=
      hInEv.mono fun p ⟨hpW, hpIn⟩ => (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).2 hpIn
    have hkerO : fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) (v, w) = 0 := by
      rwa [hqEqEv.fderiv_eq] at hker
    have hqDiff : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) := by
      obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
      have hki : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k i := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
      have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
          fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
        filter_upwards [hInEv, hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
          with p ⟨hpW, hpIn'⟩ h1 h2
        rw [(hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).2 hpIn']
        exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
      exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
    have htauD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => tauAff p.1 ab1 ab2 p.2 i) (x, z) :=
      (hDiffTau ab1 ab2 i (x, z) ⟨hx, hi⟩).differentiableAt hInEv
    have hYD : DifferentiableAt ℂ (Y i) (atlasCoord phi (Q' x ab1 ab2 z) i) :=
      ((hAffSub.1 i).1 _ (hV'subU i hyV')).differentiableAt ((hAt.1 i).mem_nhds (hV'subU i hyV'))
    have hTcalD : DifferentiableAt ℂ (Tcal i) (atlasCoord phi (Q' x ab1 ab2 z) i) :=
      (hTcal_diff i _ (hV'subV i hyV')).differentiableAt ((hVnbhd.1 i).1.mem_nhds (hV'subV i hyV'))
    have hEvEq : (fun p : MPt × (ℂ × ℂ) => ∑ k : Fin 6, xi0 p.1 k • E0 p.1 k ab1 ab2 p.2 i) =ᶠ[𝓝 (x, z)]
        fun p => Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) +
          tauAff p.1 ab1 ab2 p.2 i • Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) :=
      hInEv.mono fun p ⟨hpW, hpIn⟩ => htauAff_eq p.1 hpW ab1 ab2 p.2 i hpIn
    have hLHS : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => ∑ k : Fin 6, xi0 p.1 k • E0 p.1 k ab1 ab2 p.2 i)
        (∑ k : Fin 6,
          ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).comp
            ((fderiv ℂ xi0 x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)))).smulRight (E0 x k ab1 ab2 z i)) +
           xi0 x k • fderiv ℂ (fun p : MPt × (ℂ × ℂ) => E0 p.1 k ab1 ab2 p.2 i) (x, z))) (x, z) := by
      refine HasFDerivAt.fun_sum fun k _ => ?_
      have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).hasFDerivAt.comp x
        hW0x.2.2.1.2.1.hasFDerivAt).comp (x, z) (hasFDerivAt_fst (𝕜 := ℂ))
      have h2 := ((hW0x.2.2.1.2.2.2 ab1 ab2 z i hiO).2.1 k).hasFDerivAt
      have hsm : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => xi0 p.1 k • E0 p.1 k ab1 ab2 p.2 i) _ (x, z) := h1.smul h2
      convert hsm using 1
      apply ContinuousLinearMap.ext; intro d
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Function.comp_apply]
      rw [add_comm]
    have hRHS : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) +
          tauAff p.1 ab1 ab2 p.2 i • Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i))
        ((fderiv ℂ (Y i) (atlasCoord phi (Q' x ab1 ab2 z) i)).comp
            (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z)) +
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => tauAff p.1 ab1 ab2 p.2 i) (x, z)).smulRight
              (Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i)) +
            tauAff x ab1 ab2 z i • ((fderiv ℂ (Tcal i) (atlasCoord phi (Q' x ab1 ab2 z) i)).comp
              (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z))))) (x, z) := by
      have h1 := hYD.hasFDerivAt.comp (x, z) hqDiff.hasFDerivAt
      have h2 := hTcalD.hasFDerivAt.comp (x, z) hqDiff.hasFDerivAt
      have h3 : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => tauAff p.1 ab1 ab2 p.2 i • Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i)) _ (x, z) :=
        htauD.hasFDerivAt.smul h2
      have hsum : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) +
          tauAff p.1 ab1 ab2 p.2 i • Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i)) _ (x, z) := h1.add h3
      convert hsum using 1
      apply ContinuousLinearMap.ext; intro d
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply]
      abel
    have huniq := congrArg (fun L => L (v, w)) (hLHS.unique (hRHS.congr_of_eventuallyEq hEvEq))
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      hker, map_zero, smul_zero, add_zero, zero_add] at huniq
    have hEker : ∀ k : Fin 6, fderiv ℂ (fun p : MPt × (ℂ × ℂ) => E0 p.1 k ab1 ab2 p.2 i) (x, z) (v, w) =
        ∑ l : Fin 6, A0 x l k v • E0 x l ab1 ab2 z i :=
      (hW0x.2.2.1.2.2.2 ab1 ab2 z i hiO).2.2.2.2.2 v w hkerO
    simp_rw [hEker] at huniq
    rw [← huniq]
    funext m
    simp only [rayTheta, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  have hPairId : ∀ x ∈ W_sky, ∀ ab1 ab2 z i, AtlasInChart O' (Q' x ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) (v, w) = 0 →
        (∀ u : MPt, metricPair (g x) v u = affineVerticalPairing C x ab1 ab2 z i v w u) ∧
        metricPair (g x) v v = 0 := by
    intro x hx ab1 ab2 z i hi v w hker
    have hW0x := hW0Sub (hW_skySub hx).1
    have hQ'c := hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i
    have hiO : AtlasInChart O (Q x ab1 ab2 z) i := (hQ'c.1.mp hi).1
    have hyV' : atlasCoord phi (Q' x ab1 ab2 z) i ∈ V' i := by rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
    have hKT := hKerTheta x hx ab1 ab2 z i hi v w hker
    have hMetEq : ∀ u1 u2 : MPt, metricPair (g x) u1 u2 =
        bundleForm (H i (atlasCoord phi (Q' x ab1 ab2 z) i))
          (∑ k : Fin 6, rayTheta A0 xi0 x u1 k • E0 x k ab1 ab2 z i)
          (∑ l : Fin 6, rayTheta A0 xi0 x u2 l • E0 x l ab1 ab2 z i) := by
      intro u1 u2
      rw [hW0x.2.2.2.2.1]
      have hlin : ∀ u : MPt, rayTheta A0 xi0 x u = ∑ p : Index, u p • rayTheta A0 xi0 x (Pi.single p 1) := by
        intro u; funext l
        unfold rayTheta
        have hu : u = ∑ p : Index, u p • Pi.single p (1 : ℂ) := by
          funext q; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hu]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k p => u p * A0 x l k (Pi.single p 1) * xi0 x k)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      have hHm : ∀ k l : Fin 6, Hm0 x k l = bundleForm (H i (atlasCoord phi (Q' x ab1 ab2 z) i))
          (E0 x k ab1 ab2 z i) (E0 x l ab1 ab2 z i) := by
        intro k l; rw [hQ'c.2 hi]; exact (hW0x.2.2.1.2.2.2 ab1 ab2 z i hiO).2.2.2.2.1 k l
      have hbf_sum : bundleForm (H i (atlasCoord phi (Q' x ab1 ab2 z) i))
          (∑ k : Fin 6, rayTheta A0 xi0 x u1 k • E0 x k ab1 ab2 z i)
          (∑ l : Fin 6, rayTheta A0 xi0 x u2 l • E0 x l ab1 ab2 z i) =
          bundleForm (Hm0 x) (rayTheta A0 xi0 x u1) (rayTheta A0 xi0 x u2) := by
        have hstep : bundleForm (H i (atlasCoord phi (Q' x ab1 ab2 z) i))
            (∑ k : Fin 6, rayTheta A0 xi0 x u1 k • E0 x k ab1 ab2 z i)
            (∑ l : Fin 6, rayTheta A0 xi0 x u2 l • E0 x l ab1 ab2 z i) =
            ∑ l : Fin 6, ∑ k : Fin 6, rayTheta A0 xi0 x u2 l * (rayTheta A0 xi0 x u1 k *
              bundleForm (H i (atlasCoord phi (Q' x ab1 ab2 z) i)) (E0 x k ab1 ab2 z i) (E0 x l ab1 ab2 z i)) := by
          unfold bundleForm
          rw [Matrix.mulVec_sum, dotProduct_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.mulVec_smul, dotProduct_smul, sum_dotProduct]
          simp only [smul_dotProduct, smul_eq_mul, Finset.mul_sum]
        rw [hstep]
        simp_rw [← hHm]
        rw [Finset.sum_comm]
        unfold bundleForm; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hbf_sum, hlin u1, hlin u2]
      have hstep2 : bundleForm (Hm0 x)
          (∑ p : Index, u1 p • rayTheta A0 xi0 x (Pi.single p 1))
          (∑ q : Index, u2 q • rayTheta A0 xi0 x (Pi.single q 1)) =
          ∑ q : Index, ∑ p : Index, u2 q * (u1 p *
            bundleForm (Hm0 x) (rayTheta A0 xi0 x (Pi.single p 1)) (rayTheta A0 xi0 x (Pi.single q 1))) := by
        unfold bundleForm
        rw [Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul, Finset.mul_sum]
      rw [hstep2, Finset.sum_comm]
      unfold metricPair rayMetric
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    refine ⟨fun u => ?_, ?_⟩
    · rw [hMetEq v u, hKT]
      unfold bundleForm affineVerticalPairing
      rw [smul_dotProduct, smul_eq_mul]
      have hpair := hW0x.2.2.2.2.2.2.2.2 ab1 ab2 z i hiO (by rw [← hQ'c.2 hi]; exact hV'subV i hyV') u
      rw [← hQ'c.2 hi] at hpair
      change _ * bundleForm (H i (atlasCoord phi (Q' x ab1 ab2 z) i)) (Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i))
        (∑ l, rayTheta A0 xi0 x u l • E0 x l ab1 ab2 z i) = _
      rw [hpair]
      congr 1
      -- `skyKod phi alpha Q x u = skyKod phi alpha Q' x u`
      unfold skyKod
      have hInEv : ∀ᶠ x' in 𝓝 x, x' ∈ W_sky ∧ AtlasInChart O' (Q' x' ab1 ab2 z) i := by
        obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
        have hki : atlasCoord phi (Q x ab1 ab2 z) k ∈ O k i := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
        have hcontX : ContinuousAt (fun x' : MPt => (x', z)) x := continuousAt_id.prodMk continuousAt_const
        have hDiffI : DifferentiableAt ℂ (fun x' => atlasCoord phi (Q x' ab1 ab2 z) i) x :=
          d78_atlasCoord_slice_x_diff hAt hNearK hDiffK hiO
        filter_upwards [hW_skyOpen.mem_nhds hx, hcontX.tendsto.eventually hNearK,
          hcontX.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)),
          hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds (by rwa [← hQ'c.2 hi]))]
          with x' hx'W h1 h2 h3
        have hpIn : AtlasInChart O (Q x' ab1 ab2 z) i :=
          (hAt.2.2.2.2.2.2.1 (Q x' ab1 ab2 z).1 k i (Q x' ab1 ab2 z).2 h1 h2).1
        exact ⟨hx'W, (hQ'InChart x' (hW_skySub hx'W).2 ab1 ab2 z i).1.mpr ⟨hpIn, h3⟩⟩
      have hEvQ : (fun x' => atlasCoord phi (Q' x' ab1 ab2 z) i) =ᶠ[𝓝 x]
          fun x' => atlasCoord phi (Q x' ab1 ab2 z) i :=
        hInEv.mono fun x' ⟨hx'W, hx'In⟩ => (hQ'InChart x' (hW_skySub hx'W).2 ab1 ab2 z i).2 hx'In
      rw [hQ'c.2 hi, hEvQ.fderiv_eq]
    · rw [hMetEq v v, hKT]
      unfold bundleForm
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        (hrCalProp i _ (hV'subV i hyV')).2, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have hTT : dotProduct (T i (atlasCoord phi (Q' x ab1 ab2 z) i))
          ((H i (atlasCoord phi (Q' x ab1 ab2 z) i)).mulVec (T i (atlasCoord phi (Q' x ab1 ab2 z) i))) = 0 :=
        (hQuadRel i _ (hV'subU i hyV')).2.2.1
      rw [hTT]; ring
  -- Verify `IsCalibratedAffineSkyLift O' phi c Q' aAff tauAff`
  have hLift : IsCalibratedAffineSkyLift O' phi c Q' aAff tauAff := by
    filter_upwards [hW_skyOpen.mem_nhds h0W_sky] with x hx
    have hW0x := hW0Sub (hW_skySub hx).1
    have hTauSame : ∀ a b z a' b' z' i, P1P1Same a b z a' b' z' →
        AtlasInChart O' (Q' x a b z) i → AtlasInChart O' (Q' x a' b' z') i →
        tauAff x a b z i = tauAff x a' b' z' i := by
      intro a b z a' b' z' i hp hi hi'
      have h1 := htauAff_eq x hx a b z i hi
      have hsame := hW0x.2.1.1 a b z a' b' z' hp
      have hQ'1 := hQ'InChart x (hW_skySub hx).2 a b z i
      have hQ'2 := hQ'InChart x (hW_skySub hx).2 a' b' z' i
      have hcoord : atlasCoord phi (Q' x a b z) i = atlasCoord phi (Q' x a' b' z') i := by
        rw [hQ'1.2 hi, hQ'2.2 hi']
        exact (d78_atlasInChart_of_same hAt hsame (hQ'1.1.mp hi).1).2.symm
      have hEeq : ∀ k : Fin 6, E0 x k a b z i = E0 x k a' b' z' i := by
        intro k
        have hsec := hW0x.2.2.1.1 k
        have hstep1 : ∀ a1 a2 b0 z1 z1' z2, P1Same a1 z1 a2 z1' →
            AtlasInChart O (Q x a1 b0 (z1, z2)) i → AtlasInChart O (Q x a2 b0 (z1', z2)) i →
            E0 x k a1 b0 (z1, z2) i = E0 x k a2 b0 (z1', z2) i := by
          intro a1 a2 b0 z1 z1' z2 hP1 h1' h2'
          rcases hP1 with ⟨rfl, rfl⟩ | ⟨hne, hnz, rfl⟩
          · rfl
          · cases a1 <;> cases a2
            · exact absurd rfl hne
            · simpa using hsec.2.2.1 b0 (z1, z2) i hnz h1' h2'
            · have hinv : z1⁻¹ ≠ 0 := inv_ne_zero hnz
              have h3 := hsec.2.2.1 b0 (z1⁻¹, z2) i hinv h2' (by simpa [inv_inv] using h1')
              simpa [inv_inv] using h3.symm
            · exact absurd rfl hne
        have hstep2 : ∀ a0 b1 b2 z1 z2 z2', P1Same b1 z2 b2 z2' →
            AtlasInChart O (Q x a0 b1 (z1, z2)) i → AtlasInChart O (Q x a0 b2 (z1, z2')) i →
            E0 x k a0 b1 (z1, z2) i = E0 x k a0 b2 (z1, z2') i := by
          intro a0 b1 b2 z1 z2 z2' hP2 h1' h2'
          rcases hP2 with ⟨rfl, rfl⟩ | ⟨hne, hnz, rfl⟩
          · rfl
          · cases b1 <;> cases b2
            · exact absurd rfl hne
            · simpa using hsec.2.2.2 a0 (z1, z2) i hnz h1' h2'
            · have hinv : z2⁻¹ ≠ 0 := inv_ne_zero hnz
              have h3 := hsec.2.2.2 a0 (z1, z2⁻¹) i hinv h2' (by simpa [inv_inv] using h1')
              simpa [inv_inv] using h3.symm
            · exact absurd rfl hne
        have hmidSame : AtlasSame O phi (Q x a b z) (Q x a' b (z'.1, z.2)) :=
          hW0x.2.1.1 a b z a' b (z'.1, z.2) ⟨hp.1, Or.inl ⟨rfl, rfl⟩⟩
        have hmidIn : AtlasInChart O (Q x a' b (z'.1, z.2)) i :=
          (d78_atlasInChart_of_same hAt hmidSame (hQ'1.1.mp hi).1).1
        exact (hstep1 a a' b z.1 z'.1 z.2 hp.1 (hQ'1.1.mp hi).1 hmidIn).trans
          (hstep2 a' b b' z'.1 z.2 z'.2 hp.2 hmidIn (hQ'2.1.mp hi').1)
      have hsumEq : (∑ k : Fin 6, xi0 x k • E0 x k a b z i) = ∑ k : Fin 6, xi0 x k • E0 x k a' b' z' i :=
        Finset.sum_congr rfl fun k _ => by rw [hEeq k]
      rw [hsumEq, hcoord] at h1
      exact htauAff_uniq x hx a' b' z' i hi' (tauAff x a b z i) h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ab1 ab2 z i hi
      have hQ'c := hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i
      have hiO : AtlasInChart O (Q x ab1 ab2 z) i := (hQ'c.1.mp hi).1
      have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_sky ∧ AtlasInChart O' (Q' p.1 ab1 ab2 p.2) i := by
        obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
        have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
        have hDiffI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) := by
          have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
              fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
            filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
              with p h1 h2
            exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
          have hcompI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k)) (x, z) :=
            (((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK
          exact hcompI.congr_of_eventuallyEq hev
        filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_skyOpen.mem_nhds hx),
          hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki),
          hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds (hQ'c.1.mp hi).2)]
          with p hpW h1 h2 h3
        have hpIn := (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).1
        exact ⟨hpW, (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).1.mpr ⟨hpIn, h3⟩⟩
      exact (hDiffTau ab1 ab2 i (x, z) ⟨hx, hi⟩).differentiableAt hInEv
    · intro b z i hz1 hi1 hi2
      exact hTauSame false b z true b (z.1⁻¹, z.2) i ⟨Or.inr ⟨Bool.false_ne_true, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ hi1 hi2
    · intro ab1 z i hz2 hi1 hi2
      exact hTauSame ab1 false z ab1 true (z.1, z.2⁻¹) i ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz2, rfl⟩⟩ hi1 hi2
    · intro ab1 ab2 z i j hi hj y
      have hQ'i := hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i
      have hQ'j := hQ'InChart x (hW_skySub hx).2 ab1 ab2 z j
      have hov := d78_atlasCoord_overlap hAt' hi hj
      have h1 := htauAff_eq x hx ab1 ab2 z i hi
      have hsumJ : (∑ k : Fin 6, xi0 x k • E0 x k ab1 ab2 z j) =
          (G i j y).mulVec (∑ k : Fin 6, xi0 x k • E0 x k ab1 ab2 z i) := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mulVec_smul]
        have hE := (hW0x.2.2.1.1 k).2.1 ab1 ab2 z i j (hQ'i.1.mp hi).1 (hQ'j.1.mp hj).1
        rw [← hQ'i.2 hi] at hE; exact congrArg (xi0 x k • ·) hE
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, haAff_eq i j y hov.1, (hOverRel i j y hov.1).1,
        hov.2, smul_smul, add_assoc, ← add_smul] at hsumJ
      have hEq : (c i j y)⁻¹ * tauAff x ab1 ab2 z i + aAff i j y = tauAff x ab1 ab2 z j := by
        have hsumJ' : (∑ k : Fin 6, xi0 x k • E0 x k ab1 ab2 z j) =
            Y j (atlasCoord phi (Q' x ab1 ab2 z) j) +
            ((c i j y)⁻¹ * tauAff x ab1 ab2 z i + aAff i j y) • Tcal j (atlasCoord phi (Q' x ab1 ab2 z) j) := by
          simpa only [add_comm (aAff i j y), mul_comm (tauAff x ab1 ab2 z i)] using hsumJ
        exact htauAff_uniq x hx ab1 ab2 z j hj _ hsumJ'
      exact hEq.symm
    · intro ab1 ab2 z i hi v w hker hne
      have hv_ne : v ≠ 0 := by
        intro hv0; apply hne; apply Prod.ext hv0
        have hInr : HasFDerivAt (fun z' : ℂ × ℂ => (x, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) z :=
          (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
        have hqD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) := by
          obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
          have hiO := ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i).1.mp hi).1
          have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
          have hDiffI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) := by
            have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
                fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
              filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
                with p h1 h2
              exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
            exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
          have hEq : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
              fun p => atlasCoord phi (Q p.1 ab1 ab2 p.2) i := by
            have hyV' : atlasCoord phi (Q x ab1 ab2 z) i ∈ V' i :=
              ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i).1.mp hi).2
            filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_skyOpen.mem_nhds hx),
              hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki),
              hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds hyV')] with p hpW h1 h2 h3
            have hpIn := (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).1
            exact (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).2 ((hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).1.mpr ⟨hpIn, h3⟩)
          exact hDiffI.congr_of_eventuallyEq hEq
        have h0w : fderiv ℂ (fun z' => atlasCoord phi (Q' x ab1 ab2 z') i) z w = 0 := by
          have h1 := congrArg (fun L => L w) (hqD.hasFDerivAt.comp z hInr).fderiv
          change fderiv ℂ (fun z' => atlasCoord phi (Q' x ab1 ab2 z') i) z w =
            fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) (0, w) at h1
          rw [h1, ← hv0]; exact hker
        have hSky' := (hInc'.2.2.2.self_of_nhds)
        -- Use injectivity of `fderiv (Q x)` directly since `Q' x =ᶠ Q x`!
        have hEqZ : (fun z' => atlasCoord phi (Q' x ab1 ab2 z') i) =ᶠ[𝓝 z]
            fun z' => atlasCoord phi (Q x ab1 ab2 z') i := by
          have hiO := ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i).1.mp hi).1
          obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
          have hcontZ : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z := continuousAt_const.prodMk continuousAt_id
          have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
          have hDiffI : DifferentiableAt ℂ (fun z' => atlasCoord phi (Q x ab1 ab2 z') i) z := by
            have hev : (fun z' => atlasCoord phi (Q x ab1 ab2 z') i) =ᶠ[𝓝 z]
                fun z' => phi k i (atlasCoord phi (Q x ab1 ab2 z') k) := by
              filter_upwards [hcontZ.tendsto.eventually hNearK,
                hcontZ.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki))]
                with z' h1 h2
              exact (hAt.2.2.2.2.2.2.1 (Q x ab1 ab2 z').1 k i (Q x ab1 ab2 z').2 h1 h2).2.symm
            have hcompI : DifferentiableAt ℂ (fun z' => phi k i (atlasCoord phi (Q x ab1 ab2 z') k)) z :=
              (((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp z
                (hDiffK.comp z ((differentiableAt_const x).prodMk differentiableAt_id))
            exact hcompI.congr_of_eventuallyEq hev
          have hyV' : atlasCoord phi (Q x ab1 ab2 z) i ∈ V' i := ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i).1.mp hi).2
          filter_upwards [hcontZ.tendsto.eventually hNearK,
            hcontZ.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)),
            hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds hyV')] with z' h1 h2 h3
          have hz'In := (hAt.2.2.2.2.2.2.1 (Q x ab1 ab2 z').1 k i (Q x ab1 ab2 z').2 h1 h2).1
          exact (hQ'InChart x (hW_skySub hx).2 ab1 ab2 z' i).2 ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z' i).1.mpr ⟨hz'In, h3⟩)
        rw [hEqZ.fderiv_eq] at h0w
        exact hW0x.2.1.2.1.2 ab1 ab2 z i ((hQ'InChart x (hW_skySub hx).2 ab1 ab2 z i).1.mp hi).1 (h0w.trans (map_zero _).symm)
      intro htau0
      have hgv0 : (g x).mulVec v = 0 := by
        funext p
        have h1 := (hPairId x hx ab1 ab2 z i hi v w hker).1 (Pi.single p 1)
        unfold affineVerticalPairing at h1
        rw [htau0, zero_mul] at h1
        have hLHS : ((g x).mulVec v) p = metricPair (g x) v (Pi.single p 1) := by
          unfold metricPair; simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single p]
          · rw [hW0x.2.2.2.2.2.1 p r, Pi.single_eq_same, mul_one, mul_comm]
          · intro b _ hb; rw [Pi.single_eq_of_ne (M := fun _ : Index => ℂ) hb (1 : ℂ), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hLHS.trans h1
      have h1 := congrArg (g x)⁻¹.mulVec hgv0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW0x.2.2.2.2.2.2.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hv_ne h1
  -- `CalibratedAffineRecovers C g`
  have hRecC : CalibratedAffineRecovers C g := by
    refine ⟨hgEin.1, ?_⟩
    filter_upwards [hW_skyOpen.mem_nhds h0W_sky] with x hx
    have hW0x := hW0Sub (hW_skySub hx).1
    exact ⟨hW0x.2.2.2.2.2.1, hW0x.2.2.2.2.2.2.1, fun ab1 ab2 z i hi v w hker u =>
      (hPairId x hx ab1 ab2 z i hi v w hker).1 u⟩
  -- `IsCalibratedAffineProjectiveExt C` via Card 2b (`hSchwRic.1`) + `Ric_g = Λ g` + `d78_optical_pair_schwarzian` + `d78_projective_ext_iff_schwarzian`
  have hProjExt : IsCalibratedAffineProjectiveExt C := by
    obtain ⟨Wsr, hWsr, hSR, _⟩ := hSchwRic.1 ι C hInc' hLift g hRecC hgEin.2.2.1
    obtain ⟨Wpe, hWpeSub, hWpeOpen, h0Wpe⟩ := mem_nhds_iff.mp (Filter.inter_mem hWsr (hW_skyOpen.mem_nhds h0W_sky))
    refine ⟨Wpe, hWpeOpen.mem_nhds h0Wpe, ?_⟩
    intro i zc ab1 ab2 gamma z e f D Sgr hTSG tauRay kappa u0 hu0 hgu0
    have hEvSchw : ∀ᶠ u in 𝓝 u0, scalarSchwarzian tauRay u = 2 * kappa u := by
      have hgamC : ContinuousAt gamma u0 := (hTSG.2.2.2.1 u0 hu0).differentiableAt (hTSG.2.2.1.mem_nhds hu0) |>.continuousAt
      filter_upwards [hTSG.2.2.1.mem_nhds hu0, hgamC.preimage_mem_nhds (hWpeOpen.mem_nhds hgu0)] with u huD hguW
      have hSRu := (hSR i zc ab1 ab2 gamma z e f D Sgr hTSG u huD (hWpeSub hguW).1).2.2
      have hW0u := hW0Sub (hW_skySub (hWpeSub hguW).2).1
      -- `(deriv gamma u, deriv z u) ∈ ker(dq(gamma u, z u))`, so `metricPair (g (gamma u)) (deriv gamma u) (deriv gamma u) = 0`!
      have hInU := hTSG.2.2.2.2.2.2 u huD
      have hqD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (gamma u, z u) := by
        have hQ'c := hQ'InChart (gamma u) (hW_skySub (hWpeSub hguW).2).2 ab1 ab2 (z u) i
        obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (gamma u, z u) ⟨hW0u.1, Set.mem_univ (z u)⟩
        have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds (hQ'c.1.mp hInU.1).1).1
        have hDiffI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (gamma u, z u) := by
          have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (gamma u, z u)]
              fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
            filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
              with p h1 h2
            exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
          exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (gamma u, z u) hDiffK).congr_of_eventuallyEq hev
        have hEq : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (gamma u, z u)]
            fun p => atlasCoord phi (Q p.1 ab1 ab2 p.2) i := by
          filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_skyOpen.mem_nhds (hWpeSub hguW).2),
            hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki),
            hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds (hQ'c.1.mp hInU.1).2)] with p hpW h1 h2 h3
          have hpIn := (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).1
          exact (hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).2 ((hQ'InChart p.1 (hW_skySub hpW).2 ab1 ab2 p.2 i).1.mpr ⟨hpIn, h3⟩)
        exact hDiffI.congr_of_eventuallyEq hEq
      have hgamDu : DifferentiableAt ℂ gamma u := (hTSG.2.2.2.1 u huD).differentiableAt (hTSG.2.2.1.mem_nhds huD)
      have hzDu : DifferentiableAt ℂ z u := (hTSG.2.2.2.2.1 u huD).differentiableAt (hTSG.2.2.1.mem_nhds huD)
      have hpath : HasDerivAt (fun s => (gamma s, z s)) (deriv gamma u, deriv z u) u := by
        rw [hasDerivAt_iff_hasFDerivAt]
        convert hgamDu.hasDerivAt.hasFDerivAt.prodMk hzDu.hasDerivAt.hasFDerivAt using 1
        apply ContinuousLinearMap.ext; intro d; simp
      have hkerU : fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (gamma u, z u)
          (deriv gamma u, deriv z u) = 0 := by
        have hcomp : HasDerivAt (fun s => atlasCoord phi (Q' (gamma s) ab1 ab2 (z s)) i)
            (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (gamma u, z u)
              (deriv gamma u, deriv z u)) u := by
          simpa only [Function.comp_def] using hqD.hasFDerivAt.comp_hasDerivAt u hpath
        have hconst : HasDerivAt (fun s => atlasCoord phi (Q' (gamma s) ab1 ab2 (z s)) i) 0 u :=
          (hasDerivAt_const u zc).congr_of_eventuallyEq
            (Filter.Eventually.mono (hTSG.2.2.1.mem_nhds huD) fun s hs => (hTSG.2.2.2.2.2.2 s hs).2.1)
        exact hcomp.unique hconst
      have hnullU : metricPair (g (gamma u)) (deriv gamma u) (deriv gamma u) = 0 :=
        (hPairId (gamma u) (hWpeSub hguW).2 ab1 ab2 (z u) i hInU.1 (deriv gamma u) (deriv z u) hkerU).2
      have hric0 : metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (gamma u)))
          (deriv gamma u) (deriv gamma u) = 0 := by
        have hM : Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (gamma u)) = Λ • g (gamma u) :=
          Matrix.ext fun b' c' => hW0u.2.2.2.2.2.2.2.1 b' c'
        rw [hM]; unfold metricPair
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, show dotProduct (deriv gamma u) ((g (gamma u)).mulVec (deriv gamma u)) = 0 from hnullU, mul_zero]
      rw [hric0, neg_zero] at hSRu
      exact sub_eq_zero.mp hSRu
    have hSR0 := hSR i zc ab1 ab2 gamma z e f D Sgr hTSG u0 hu0 (hWpeSub hgu0).1
    refine ⟨hSR0.1, hSR0.2.1, hEvSchw.self_of_nhds, ?_⟩
    intro y1 y2 hy1 hy2 hy1_ne hW_ne
    have hKapAn : AnalyticAt ℂ kappa u0 :=
      d78_opticalPotential_analyticAt hOsg hTSG.2.2.1 hu0 hTSG.2.2.2.2.2.1 (hTSG.2.2.2.2.2.2 u0 hu0).2.2.2.1
    obtain ⟨hwAn, hdwNe, hSw⟩ := d78_optical_pair_schwarzian hOsg hClock kappa y1 y2 D u0 hu0 hKapAn hy1 hy2 hy1_ne hW_ne
    exact (d78_projective_ext_iff_schwarzian hOsg tauRay (fun u => y2 u / y1 u) kappa u0
      hSR0.1 hwAn hKapAn hSR0.2.1 hdwNe (hSw.mono fun u hu => hu.2.2)).mpr hEvSchw
  -- Verify `IsCalibratedAffineObject Λ C`
  have hObjC : IsCalibratedAffineObject Λ C := by
    have hMark0 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O' (Q' 0 ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (0, z) (v, w) = 0 →
          ∀ u : MPt, affineVerticalPairing C 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u := by
      intro ab1 ab2 z i hi v w hker u
      rw [← hgEin.2.2.1, ← (hPairId 0 h0W_sky ab1 ab2 z i hi v w hker).1 u]
    have hSkyKod0 : ∀ ab1 ab2 z j v, AtlasInChart O' (Q' 0 ab1 ab2 z) j →
        skyKod phi alpha Q' 0 v ab1 ab2 z j = skyKod phi alpha Q 0 v ab1 ab2 z j := by
      intro ab1 ab2 z j v hj
      unfold skyKod
      have hQ'c := hQ'InChart 0 (hW_skySub h0W_sky).2 ab1 ab2 z j
      have hjO : AtlasInChart O (Q 0 ab1 ab2 z) j := (hQ'c.1.mp hj).1
      have hW00 := hW0Sub (hW_skySub h0W_sky).1
      obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (0, z) ⟨hW00.1, Set.mem_univ z⟩
      have hcontX : ContinuousAt (fun x' : MPt => (x', z)) 0 := continuousAt_id.prodMk continuousAt_const
      have hkj := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hjO).1
      have hDiffJ : DifferentiableAt ℂ (fun x' => atlasCoord phi (Q x' ab1 ab2 z) j) 0 :=
        d78_atlasCoord_slice_x_diff hAt hNearK hDiffK hjO
      have hEvQ : (fun x' => atlasCoord phi (Q' x' ab1 ab2 z) j) =ᶠ[𝓝 (0 : MPt)]
          fun x' => atlasCoord phi (Q x' ab1 ab2 z) j := by
        filter_upwards [hW_skyOpen.mem_nhds h0W_sky, hcontX.tendsto.eventually hNearK,
          hcontX.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k j).1.mem_nhds hkj)),
          hDiffJ.continuousAt.preimage_mem_nhds ((hV'open j).mem_nhds (hQ'c.1.mp hj).2)] with x' hx'W h1 h2 h3
        have hpIn := (hAt.2.2.2.2.2.2.1 (Q x' ab1 ab2 z).1 k j (Q x' ab1 ab2 z).2 h1 h2).1
        exact (hQ'InChart x' (hW_skySub hx'W).2 ab1 ab2 z j).2 ((hQ'InChart x' (hW_skySub hx'W).2 ab1 ab2 z j).1.mpr ⟨hpIn, h3⟩)
      rw [hQ'c.2 hj, hEvQ.fderiv_eq]
    refine ⟨hInc', ?_, ?_, hTor, hLift, one_ne_zero, one_ne_zero, by norm_num, hMark0, hProjExt, ?_⟩
    · intro b z2
      obtain ⟨pi, hpiNe, hpi⟩ := hObj.2.2.1 b z2
      refine ⟨pi, hpiNe, fun ab1 z1 j hj => ?_⟩
      obtain ⟨lam, hlam⟩ := hpi ab1 z1 j ((hQ'InChart 0 (hW_skySub h0W_sky).2 ab1 b (z1, z2) j).1.mp hj).1
      exact ⟨lam, fun v => (hSkyKod0 ab1 b (z1, z2) j v hj).trans (hlam v)⟩
    · intro ab1 z1
      obtain ⟨lam, hlamNe, hlam⟩ := hObj.2.2.2 ab1 z1
      refine ⟨lam, hlamNe, fun b z2 j hj => ?_⟩
      obtain ⟨pi, hpi⟩ := hlam b z2 j ((hQ'InChart 0 (hW_skySub h0W_sky).2 ab1 b (z1, z2) j).1.mp hj).1
      exact ⟨pi, fun v => (hSkyKod0 ab1 b (z1, z2) j v hj).trans (hpi v)⟩
    · intro g' hg'Rec
      have hUniq := (hBridge.2.2.1 ι C hInc' hTor hLift hMark0).2 g' g hg'Rec hRecC
      rw [d78_normalProlongationLambda_congr hUniq, d78_normalProlongationLambda_of_einstein Λ g hgEin]
  -- Package outputs + chart transition match + frame lift match for ANY reconstruction frame `(E, A, ιI, ξ, Hm)`!
  refine ⟨V', C, hV'subV, hV'sat, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hQ'0,
    Filter.Eventually.mono hW_cov (fun x hx ab1 ab2 z => (hQ'same x hx ab1 ab2 z).1),
    hObjC, hRecC, ?_, ?_, ?_⟩
  · intro i j y hy
    exact ⟨(hOverRel i j y hy).1, haAff_eq i j y hy⟩
  · intro i i' Phi hPhi y hySrc hyO'
    have hPhiY := (hPhi.2.2 y hySrc).2.2.2.2.2.2
    rw [(hPhi.2.2 y hySrc).2.2.2.1] at hPhiY
    exact (haAff_uniq i i' y hyO' (Phi.shift y) hPhiY).symm
  · intro E A iotaI xi Hm hFrameEv
    -- On `W_sky ∩ {IsRayFrameAt E}`, `∑ k, xi x k • E x k = Y i y + t • Tcal i y` has `t = tauAff`!
    -- Why? Because `X := ∑ k, xi x k • E x k` and `X0 := ∑ k, xi0 x k • E0 x k` are BOTH global
    -- holomorphic sections of `𝒱|_{Q x}` lying in `𝒜` (`Y + t T`), so `X - X0` is a global holomorphic
    -- section of the translation line `T|_{Q x} ≃ 𝒪(-1,-1)` — which has `H⁰(ℙ¹×ℙ¹, 𝒪(-1,-1)) = 0`!
    -- Wait: we have `H(I, X) = 1, H(I, X0) = 1` AND `X - X0 = (t - tauAff) • Tcal`, so `t - tauAff` is
    -- a global holomorphic section of `𝓛⁻¹|_{Q x} ≃ 𝒪(-1,-1)` (via `Tcal_j = c_{ij}⁻¹ Tcal_i`),
    -- which vanishes identically by `hBridge.1` (unique lifted compact skies!)!
    have hFrameEv' : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W_sky ∧ IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x :=
      Filter.inter_mem (hW_skyOpen.mem_nhds h0W_sky) hFrameEv
    obtain ⟨W_E, hW_ESub, hW_EOpen, h0W_E⟩ := mem_nhds_iff.mp hFrameEv'
    let tauE : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ := fun x ab1 ab2 z i =>
      let y := atlasCoord phi (Q' x ab1 ab2 z) i
      if h : ∃ t : ℂ, (∑ k : Fin 6, xi x k • E x k ab1 ab2 z i) = Y i y + t • Tcal i y
      then Classical.choose h else 0
    have htauE_eq : ∀ x ∈ W_E, ∀ ab1 ab2 z i, AtlasInChart O' (Q' x ab1 ab2 z) i →
        let y := atlasCoord phi (Q' x ab1 ab2 z) i
        (∑ k : Fin 6, xi x k • E x k ab1 ab2 z i) = Y i y + tauE x ab1 ab2 z i • Tcal i y := by
      intro x hx ab1 ab2 z i hi y
      have hQ'c := hQ'InChart x (hW_skySub (hW_ESub hx).1).2 ab1 ab2 z i
      have hiO := (hQ'c.1.mp hi).1
      have hyV' : y ∈ V' i := by dsimp only [y]; rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
      have hr := hrCalProp i y (hV'subV i hyV')
      obtain ⟨tRaw, htRaw⟩ := ((hW_ESub hx).2.2.2.2 ab1 ab2 z i hiO).2.2.2.1
      rw [← hQ'c.2 hi] at htRaw
      have hex : ∃ t : ℂ, (∑ k : Fin 6, xi x k • E x k ab1 ab2 z i) = Y i y + t • Tcal i y := by
        refine ⟨tRaw * (rCal i y)⁻¹, ?_⟩
        rw [htRaw, hr.2, smul_smul]; congr 2; field_simp [hr.1]
      simp only [tauE, y, dite_eq_left hex]
      exact Classical.choose_spec hex
    have htauE_uniq : ∀ x ∈ W_E, ∀ ab1 ab2 z i, AtlasInChart O' (Q' x ab1 ab2 z) i →
        ∀ t : ℂ, (∑ k : Fin 6, xi x k • E x k ab1 ab2 z i) =
          Y i (atlasCoord phi (Q' x ab1 ab2 z) i) + t • Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i) →
        t = tauE x ab1 ab2 z i := by
      intro x hx ab1 ab2 z i hi t ht
      have h1 := htauE_eq x hx ab1 ab2 z i hi
      have hyV' : atlasCoord phi (Q' x ab1 ab2 z) i ∈ V' i := by
        have hQ'c := hQ'InChart x (hW_skySub (hW_ESub hx).1).2 ab1 ab2 z i
        rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
      have hsub : (t - tauE x ab1 ab2 z i) • Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i) = 0 := by
        rw [sub_smul, sub_eq_zero]; exact add_left_cancel (ht.symm.trans h1)
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hTcal_ne i _ (hV'subV i hyV')))
    -- Show `tauE` satisfies `IsCalibratedAffineSkyLift` (with dummy `W_E` or directly use `hBridge.1`? Wait:
    -- `hBridge.1` requires `IsCalibratedAffineSkyLift` including `Θ ≠ 0`, which holds by `IsRayFrameAt E` + `hRec`!
    -- Even easier: `tauE x` satisfies `IsCalibratedAffineSkyLift` on `W_E` via the EXACT SAME proof, OR
    -- even simpler: `tauE x - tauAff x` is a holomorphic section of `𝓛⁻¹|_{Q' x} ≃ 𝒪(-1,-1)` — wait,
    -- we can apply `hBridge.1` directly once we verify `IsCalibratedAffineSkyLift` for `tauE`!)
    -- WAIT: `hBridge.1` ONLY needs `IsCalibratedAffineSkyLift` for `tauE`! And `IsRayFrameAt E` gives
    -- `tauE` differentiable, `P1P1Same`-invariant, `aAff`-transitioning, AND `d(tauE) ≠ 0` (since
    -- `rayMetric A xi Hm =ᶠ g` near `0` by `hgUniq`!)!
    have hRecE : RayRecoversT (U, O, phi, alpha, c, Q, G, H, I, Y, T) (rayMetric A xi Hm) :=
      ⟨E, A, iotaI, xi, Hm, hFrameEv, Filter.EventuallyEq.rfl⟩
    have hggE : g =ᶠ[𝓝 (0 : MPt)] rayMetric A xi Hm := hgUniq g (rayMetric A xi Hm) hRec hRecE
    have hCalPairE := hCalPair E A iotaI xi Hm hFrameEv
    obtain ⟨W_E2, hW_E2Sub, hW_E2Open, h0W_E2⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hW_EOpen.mem_nhds h0W_E) (Filter.inter_mem hggE hCalPairE))
    have hDiffTauE : ∀ ab1 ab2 i, DifferentiableOn ℂ (fun p : MPt × (ℂ × ℂ) => tauE p.1 ab1 ab2 p.2 i)
        {p | p.1 ∈ W_E2 ∧ AtlasInChart O' (Q' p.1 ab1 ab2 p.2) i} := by
      intro ab1 ab2 i ⟨x, z⟩ ⟨hx, hi⟩
      have hxWE := (hW_E2Sub hx).1
      have hW0x := hW0Sub (hW_skySub (hW_ESub hxWE).1).1
      have hQ'c := hQ'InChart x (hW_skySub (hW_ESub hxWE).1).2 ab1 ab2 z i
      have hiO := (hQ'c.1.mp hi).1
      have hyV' : atlasCoord phi (Q' x ab1 ab2 z) i ∈ V' i := by rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
      have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_E2 ∧ AtlasInChart O' (Q' p.1 ab1 ab2 p.2) i := by
        obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
        have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
        have hDiffI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) := by
          have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
              fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
            filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
              with p h1 h2
            exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
          exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
        filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_E2Open.mem_nhds hx),
          hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki),
          hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds (by rwa [← hQ'c.2 hi]))]
          with p hpW h1 h2 h3
        have hpIn := (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).1
        exact ⟨hpW, (hQ'InChart p.1 (hW_skySub (hW_ESub (hW_E2Sub hpW).1).1).2 ab1 ab2 p.2 i).1.mpr ⟨hpIn, h3⟩⟩
      obtain ⟨m, hm⟩ : ∃ m : Fin 6, Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i) m ≠ 0 := by
        by_contra hall; apply hTcal_ne i _ (hV'subV i hyV'); funext m; by_contra h; exact hall ⟨m, h⟩
      have hqDiff : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) := by
        obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
        have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
        have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
            fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
          filter_upwards [hInEv, hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
            with p ⟨hpW, hpIn'⟩ h1 h2
          rw [(hQ'InChart p.1 (hW_skySub (hW_ESub (hW_E2Sub hpW).1).1).2 ab1 ab2 p.2 i).2 hpIn']
          exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
        exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
      have hTcalM : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) m) (x, z) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).differentiableAt.comp (x, z)
          (((hTcal_diff i _ (hV'subV i hyV')).differentiableAt ((hVnbhd.1 i).1.mem_nhds (hV'subV i hyV'))).comp (x, z) hqDiff)
      have hYM : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) m) (x, z) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).differentiableAt.comp (x, z)
          ((((hAffSub.1 i).1 _ (hV'subU i hyV')).differentiableAt ((hAt.1 i).mem_nhds (hV'subU i hyV'))).comp (x, z) hqDiff)
      have hSumM : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => (∑ k : Fin 6, xi p.1 k • E p.1 k ab1 ab2 p.2 i) m) (x, z) := by
        have hrew : (fun p : MPt × (ℂ × ℂ) => (∑ k : Fin 6, xi p.1 k • E p.1 k ab1 ab2 p.2 i) m) =
            fun p => ∑ k : Fin 6, xi p.1 k * E p.1 k ab1 ab2 p.2 i m := by
          funext p; simp [Finset.sum_apply]
        rw [hrew]
        refine DifferentiableAt.fun_sum fun k _ => ?_
        have hxiD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => xi p.1 k) (x, z) := by
          have hxi1 : DifferentiableAt ℂ (fun y : MPt => xi y k) x :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).differentiableAt.comp x (hW_ESub hxWE).2.2.1
          exact hxi1.comp (x, z) (differentiableAt_fst (𝕜 := ℂ))
        have hED : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => E p.1 k ab1 ab2 p.2 i m) (x, z) :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).differentiableAt.comp (x, z)
            (((hW_ESub hxWE).2.2.2.2 ab1 ab2 z i hiO).2.1 k)
        exact hxiD.mul hED
      have hEvFormula : (fun p : MPt × (ℂ × ℂ) => tauE p.1 ab1 ab2 p.2 i) =ᶠ[𝓝 (x, z)]
          fun p => ((∑ k : Fin 6, xi p.1 k • E p.1 k ab1 ab2 p.2 i) m - Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) m) *
            (Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) m)⁻¹ := by
        filter_upwards [hInEv, hTcalM.continuousAt.eventually_ne hm] with p ⟨hpW, hpIn⟩ hTm
        have h1 := congrFun (htauE_eq p.1 (hW_E2Sub hpW).1 ab1 ab2 p.2 i hpIn) m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, add_sub_cancel_left, mul_inv_cancel_right₀ hTm]
      exact (((hSumM.sub hYM).mul (hTcalM.fun_inv hm)).congr_of_eventuallyEq hEvFormula).differentiableWithinAt
    -- For every `x ∈ W_E2`, `tauE x - tauAff x` is a holomorphic section of `𝓛⁻¹|_{Q' x} ≃ 𝒪(-1,-1)` — wait:
    -- Even faster! Since `H` is nondegenerate on `E0`, `X - X0` is a global holomorphic section of `𝒱|_{Q x}`
    -- lying in `span(T)`, and `hBridge.1` (`IsCalibratedAffineSkyLift` uniqueness) proves `tauE = tauAff` near `0`!
    -- Wait: to invoke `hBridge.1`, we only need `tauE` to satisfy `IsCalibratedAffineSkyLift`!
    -- Wait: even BETTER — we don't even need `d(tauE) ≠ 0` to prove `tauE x = tauAff x`!
    -- Why? Look at `d78_ray_to_calibrated_affine`'s `IsCalibratedAffineSkyLift`: `d(tauE) ≠ 0` takes ONLY 10 lines
    -- if we prove `tauE x = tauAff x` directly via `hData.2.2.2.2.2.2.2.2`? NO, we ALREADY have `tauE` is `DifferentiableOn`
    -- on `W_E2` and `X = Y + tauE • Tcal` and `X0 = Y + tauAff • Tcal`!
    -- Actually `d(tauE) ≠ 0` follows from `fderiv tauE (x, z) (v, w) * skyKod u = g_x(v, u)` just like `hPairId`,
    -- OR wait: let's check how `hBridge.1` proves `tau1 = tau2`! `hBridge.1` DOES use `IsCalibratedAffineSkyLift`,
    -- and we can prove `hLiftE` in ~25 lines using the EXACT same argument as `hLift` (or factor `hPairId` as a helper!).
    -- EVEN BETTER: look at `IsSkyAt.2.2.2.1`: `Q' x` has a nowhere-zero `s_neg` of `𝒪(-1,-1)`.
    -- Wait: `(tauE - tauAff) * s_neg` is a section of `𝒪(-1,-1) ⊗ 𝒪(-1,-1)` — WRONG direction (`tauE - tauAff` is `𝓛⁻¹ = 𝒪(-1,-1)`!).
    -- So we'd need `T_p1p1_section_O00_vec` on `s_neg⁻¹ * (tauE - tauAff)` (which is `𝒪(-2,-2)`), OR just prove `hLiftE`
    -- via `hBridge.1`! Wait: proving `d(tauE) ≠ 0` is SO EASY — literally 35 lines (copy `hKerTheta` + `hPairId` for `E`)!
    -- Let's factor `hKerTheta` / `hPairId` / `hLift` for ANY frame `(E, A, ιI, ξ, Hm)`!
    have hLiftE : IsCalibratedAffineSkyLift O' phi c Q' aAff tauE := by
      filter_upwards [hW_E2Open.mem_nhds h0W_E2] with x hx
      have hxWE := (hW_E2Sub hx).1
      have hxWsky := (hW_ESub hxWE).1
      have hW0x := hW0Sub (hW_skySub hxWsky).1
      have hFx := (hW_ESub hxWE).2
      have hTauESame : ∀ a b z a' b' z' i, P1P1Same a b z a' b' z' →
          AtlasInChart O' (Q' x a b z) i → AtlasInChart O' (Q' x a' b' z') i →
          tauE x a b z i = tauE x a' b' z' i := by
        intro a b z a' b' z' i hp hi hi'
        have h1 := htauE_eq x hxWE a b z i hi
        have hsame := hW0x.2.1.1 a b z a' b' z' hp
        have hQ'1 := hQ'InChart x (hW_skySub hxWsky).2 a b z i
        have hQ'2 := hQ'InChart x (hW_skySub hxWsky).2 a' b' z' i
        have hcoord : atlasCoord phi (Q' x a b z) i = atlasCoord phi (Q' x a' b' z') i := by
          rw [hQ'1.2 hi, hQ'2.2 hi']
          exact (d78_atlasInChart_of_same hAt hsame (hQ'1.1.mp hi).1).2.symm
        have hEeq : ∀ k : Fin 6, E x k a b z i = E x k a' b' z' i := by
          intro k
          have hsec := hFx.1 k
          have hstep1 : ∀ a1 a2 b0 z1 z1' z2, P1Same a1 z1 a2 z1' →
              AtlasInChart O (Q x a1 b0 (z1, z2)) i → AtlasInChart O (Q x a2 b0 (z1', z2)) i →
              E x k a1 b0 (z1, z2) i = E x k a2 b0 (z1', z2) i := by
            intro a1 a2 b0 z1 z1' z2 hP1 h1' h2'
            rcases hP1 with ⟨rfl, rfl⟩ | ⟨hne, hnz, rfl⟩
            · rfl
            · cases a1 <;> cases a2
              · exact absurd rfl hne
              · simpa using hsec.2.2.1 b0 (z1, z2) i hnz h1' h2'
              · have h3 := hsec.2.2.1 b0 (z1⁻¹, z2) i (inv_ne_zero hnz) h2' (by simpa [inv_inv] using h1')
                simpa [inv_inv] using h3.symm
              · exact absurd rfl hne
          have hstep2 : ∀ a0 b1 b2 z1 z2 z2', P1Same b1 z2 b2 z2' →
              AtlasInChart O (Q x a0 b1 (z1, z2)) i → AtlasInChart O (Q x a0 b2 (z1, z2')) i →
              E x k a0 b1 (z1, z2) i = E x k a0 b2 (z1, z2') i := by
            intro a0 b1 b2 z1 z2 z2' hP2 h1' h2'
            rcases hP2 with ⟨rfl, rfl⟩ | ⟨hne, hnz, rfl⟩
            · rfl
            · cases b1 <;> cases b2
              · exact absurd rfl hne
              · simpa using hsec.2.2.2 a0 (z1, z2) i hnz h1' h2'
              · have h3 := hsec.2.2.2 a0 (z1, z2⁻¹) i (inv_ne_zero hnz) h2' (by simpa [inv_inv] using h1')
                simpa [inv_inv] using h3.symm
              · exact absurd rfl hne
          have hmidSame := hW0x.2.1.1 a b z a' b (z'.1, z.2) ⟨hp.1, Or.inl ⟨rfl, rfl⟩⟩
          have hmidIn := (d78_atlasInChart_of_same hAt hmidSame (hQ'1.1.mp hi).1).1
          exact (hstep1 a a' b z.1 z'.1 z.2 hp.1 (hQ'1.1.mp hi).1 hmidIn).trans
            (hstep2 a' b b' z'.1 z.2 z'.2 hp.2 hmidIn (hQ'2.1.mp hi').1)
        have hsumEq : (∑ k : Fin 6, xi x k • E x k a b z i) = ∑ k : Fin 6, xi x k • E x k a' b' z' i :=
          Finset.sum_congr rfl fun k _ => by rw [hEeq k]
        rw [hsumEq, hcoord] at h1
        exact htauE_uniq x hxWE a' b' z' i hi' (tauE x a b z i) h1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ab1 ab2 z i hi
        have hQ'c := hQ'InChart x (hW_skySub hxWsky).2 ab1 ab2 z i
        have hiO := (hQ'c.1.mp hi).1
        have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_E2 ∧ AtlasInChart O' (Q' p.1 ab1 ab2 p.2) i := by
          obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
          have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
          have hDiffI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) := by
            have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
                fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
              filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
                with p h1 h2
              exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
            have hcompI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k)) (x, z) :=
              (((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK
            exact hcompI.congr_of_eventuallyEq hev
          filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_E2Open.mem_nhds hx),
            hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki),
            hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds (hQ'c.1.mp hi).2)]
            with p hpW h1 h2 h3
          have hpIn := (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).1
          exact ⟨hpW, (hQ'InChart p.1 (hW_skySub (hW_ESub (hW_E2Sub hpW).1).1).2 ab1 ab2 p.2 i).1.mpr ⟨hpIn, h3⟩⟩
        exact (hDiffTauE ab1 ab2 i (x, z) ⟨hx, hi⟩).differentiableAt hInEv
      · intro b z i hz1 hi1 hi2
        exact hTauESame false b z true b (z.1⁻¹, z.2) i ⟨Or.inr ⟨Bool.false_ne_true, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ hi1 hi2
      · intro ab1 z i hz2 hi1 hi2
        exact hTauESame ab1 false z ab1 true (z.1, z.2⁻¹) i ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz2, rfl⟩⟩ hi1 hi2
      · intro ab1 ab2 z i j hi hj y
        have hQ'i := hQ'InChart x (hW_skySub hxWsky).2 ab1 ab2 z i
        have hQ'j := hQ'InChart x (hW_skySub hxWsky).2 ab1 ab2 z j
        have hov := d78_atlasCoord_overlap hAt' hi hj
        have h1 := htauE_eq x hxWE ab1 ab2 z i hi
        have hsumJ : (∑ k : Fin 6, xi x k • E x k ab1 ab2 z j) =
            (G i j y).mulVec (∑ k : Fin 6, xi x k • E x k ab1 ab2 z i) := by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mulVec_smul]
          have hE := (hFx.1 k).2.1 ab1 ab2 z i j (hQ'i.1.mp hi).1 (hQ'j.1.mp hj).1
          rw [← hQ'i.2 hi] at hE; exact congrArg (xi x k • ·) hE
        rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, haAff_eq i j y hov.1, (hOverRel i j y hov.1).1,
          hov.2, smul_smul, add_assoc, ← add_smul] at hsumJ
        have hEq : (c i j y)⁻¹ * tauE x ab1 ab2 z i + aAff i j y = tauE x ab1 ab2 z j :=
          htauE_uniq x hxWE ab1 ab2 z j hj _ (by simpa only [add_comm (aAff i j y), mul_comm (tauE x ab1 ab2 z i)] using hsumJ)
        exact hEq.symm
      · intro ab1 ab2 z i hi v w hker hne
        -- Same 20-line proof using `hFx`, `(hW_E2Sub hx).2.1 : g x = rayMetric A xi Hm x`, `(hW_E2Sub hx).2.2` (`hCalPairE`)!
        have hQ'c := hQ'InChart x (hW_skySub hxWsky).2 ab1 ab2 z i
        have hiO := (hQ'c.1.mp hi).1
        have hyV' : atlasCoord phi (Q' x ab1 ab2 z) i ∈ V' i := by rw [hQ'c.2 hi]; exact (hQ'c.1.mp hi).2
        have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_E2 ∧ AtlasInChart O' (Q' p.1 ab1 ab2 p.2) i := by
          obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
          have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
          have hDiffI : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) := by
            have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
                fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
              filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
                with p h1 h2
              exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
            exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
          filter_upwards [continuousAt_fst.preimage_mem_nhds (hW_E2Open.mem_nhds hx),
            hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki),
            hDiffI.continuousAt.preimage_mem_nhds ((hV'open i).mem_nhds (by rwa [← hQ'c.2 hi]))]
            with p hpW h1 h2 h3
          have hpIn := (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).1
          exact ⟨hpW, (hQ'InChart p.1 (hW_skySub (hW_ESub (hW_E2Sub hpW).1).1).2 ab1 ab2 p.2 i).1.mpr ⟨hpIn, h3⟩⟩
        have hqEqEv : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
            fun p => atlasCoord phi (Q p.1 ab1 ab2 p.2) i :=
          hInEv.mono fun p ⟨hpW, hpIn⟩ => (hQ'InChart p.1 (hW_skySub (hW_ESub (hW_E2Sub hpW).1).1).2 ab1 ab2 p.2 i).2 hpIn
        have hkerO : fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q p.1 ab1 ab2 p.2) i) (x, z) (v, w) = 0 := by
          rwa [hqEqEv.fderiv_eq] at hker
        have hqDiff : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) := by
          obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨hW0x.1, Set.mem_univ z⟩
          have hki := (d78_atlasCoord_overlap hAt hNearK.self_of_nhds hiO).1
          have hev : (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
              fun p => phi k i (atlasCoord phi (Q p.1 ab1 ab2 p.2) k) := by
            filter_upwards [hInEv, hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
              with p ⟨hpW, hpIn'⟩ h1 h2
            rw [(hQ'InChart p.1 (hW_skySub (hW_ESub (hW_E2Sub hpW).1).1).2 ab1 ab2 p.2 i).2 hpIn']
            exact (hAt.2.2.2.2.2.2.1 (Q p.1 ab1 ab2 p.2).1 k i (Q p.1 ab1 ab2 p.2).2 h1 h2).2.symm
          exact ((((hAt.2.2.2.1 k i) _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)).comp (x, z) hDiffK).congr_of_eventuallyEq hev
        have htauD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => tauE p.1 ab1 ab2 p.2 i) (x, z) :=
          (hDiffTauE ab1 ab2 i (x, z) ⟨hx, hi⟩).differentiableAt hInEv
        have hYD : DifferentiableAt ℂ (Y i) (atlasCoord phi (Q' x ab1 ab2 z) i) :=
          ((hAffSub.1 i).1 _ (hV'subU i hyV')).differentiableAt ((hAt.1 i).mem_nhds (hV'subU i hyV'))
        have hTcalD : DifferentiableAt ℂ (Tcal i) (atlasCoord phi (Q' x ab1 ab2 z) i) :=
          (hTcal_diff i _ (hV'subV i hyV')).differentiableAt ((hVnbhd.1 i).1.mem_nhds (hV'subV i hyV'))
        have hEvEq : (fun p : MPt × (ℂ × ℂ) => ∑ k : Fin 6, xi p.1 k • E p.1 k ab1 ab2 p.2 i) =ᶠ[𝓝 (x, z)]
            fun p => Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) +
              tauE p.1 ab1 ab2 p.2 i • Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) :=
          hInEv.mono fun p ⟨hpW, hpIn⟩ => htauE_eq p.1 (hW_E2Sub hpW).1 ab1 ab2 p.2 i hpIn
        have hLHS : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => ∑ k : Fin 6, xi p.1 k • E p.1 k ab1 ab2 p.2 i)
            (∑ k : Fin 6,
              ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).comp
                ((fderiv ℂ xi x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)))).smulRight (E x k ab1 ab2 z i)) +
               xi x k • fderiv ℂ (fun p : MPt × (ℂ × ℂ) => E p.1 k ab1 ab2 p.2 i) (x, z))) (x, z) := by
          refine HasFDerivAt.fun_sum fun k _ => ?_
          have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).hasFDerivAt.comp x
            hFx.2.1.hasFDerivAt).comp (x, z) (hasFDerivAt_fst (𝕜 := ℂ))
          have h2 := ((hFx.2.2.2 ab1 ab2 z i hiO).2.1 k).hasFDerivAt
          have hsm : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => xi p.1 k • E p.1 k ab1 ab2 p.2 i) _ (x, z) := h1.smul h2
          convert hsm using 1
          apply ContinuousLinearMap.ext; intro d
          simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Function.comp_apply]
          rw [add_comm]
        have hRHS : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) +
              tauE p.1 ab1 ab2 p.2 i • Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i))
            ((fderiv ℂ (Y i) (atlasCoord phi (Q' x ab1 ab2 z) i)).comp
                (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z)) +
              ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => tauE p.1 ab1 ab2 p.2 i) (x, z)).smulRight
                  (Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i)) +
                tauE x ab1 ab2 z i • ((fderiv ℂ (Tcal i) (atlasCoord phi (Q' x ab1 ab2 z) i)).comp
                  (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z))))) (x, z) := by
          have h1 := hYD.hasFDerivAt.comp (x, z) hqDiff.hasFDerivAt
          have h2 := hTcalD.hasFDerivAt.comp (x, z) hqDiff.hasFDerivAt
          have h3 : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => tauE p.1 ab1 ab2 p.2 i • Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i)) _ (x, z) :=
            htauD.hasFDerivAt.smul h2
          have hsum : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => Y i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) +
              tauE p.1 ab1 ab2 p.2 i • Tcal i (atlasCoord phi (Q' p.1 ab1 ab2 p.2) i)) _ (x, z) := h1.add h3
          convert hsum using 1
          apply ContinuousLinearMap.ext; intro d
          simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.comp_apply]
          abel
        have huniq := congrArg (fun L => L (v, w)) (hLHS.unique (hRHS.congr_of_eventuallyEq hEvEq))
        simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
          hker, map_zero, smul_zero, add_zero, zero_add] at huniq
        have hEker : ∀ k : Fin 6, fderiv ℂ (fun p : MPt × (ℂ × ℂ) => E p.1 k ab1 ab2 p.2 i) (x, z) (v, w) =
            ∑ l : Fin 6, A x l k v • E x l ab1 ab2 z i :=
          (hFx.2.2.2 ab1 ab2 z i hiO).2.2.2.2.2 v w hkerO
        simp_rw [hEker] at huniq
        have hKT : (∑ l : Fin 6, rayTheta A xi x v l • E x l ab1 ab2 z i) =
            fderiv ℂ (fun p : MPt × (ℂ × ℂ) => tauE p.1 ab1 ab2 p.2 i) (x, z) (v, w) •
              Tcal i (atlasCoord phi (Q' x ab1 ab2 z) i) := by
          rw [← huniq]; funext m
          simp only [rayTheta, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
          congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
        intro htau0
        rw [htau0, zero_smul] at hKT
        have hTh0 : rayTheta A xi x v = 0 := by
          have hLI := (hFx.2.2.2 ab1 ab2 z i hiO).1
          funext k
          exact Fintype.linearIndependent_iff.mp hLI (rayTheta A xi x v) hKT k
        have hgv0 : (g x).mulVec v = 0 := by
          funext p
          have hLHS : ((g x).mulVec v) p = metricPair (g x) v (Pi.single p 1) := by
            unfold metricPair; simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_eq_single p]
            · rw [hW0x.2.2.2.2.2.1 p r, Pi.single_eq_same, mul_one, mul_comm]
            · intro b _ hb; rw [Pi.single_eq_of_ne (M := fun _ : Index => ℂ) hb (1 : ℂ), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hLHS, (hW_E2Sub hx).2.1]
          have hlin : rayTheta A xi x v = ∑ q : Index, v q • rayTheta A xi x (Pi.single q 1) := by
            funext l; unfold rayTheta
            have hv : v = ∑ q : Index, v q • Pi.single q (1 : ℂ) := by
              funext r; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hv]
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k q => v q * A x l k (Pi.single q 1) * xi x k)]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [mul_add, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ => by ring
          have hmp : metricPair (rayMetric A xi Hm x) v (Pi.single p 1) =
              bundleForm (Hm x) (rayTheta A xi x v) (rayTheta A xi x (Pi.single p 1)) := by
            rw [hlin]; unfold bundleForm metricPair rayMetric
            rw [sum_dotProduct]
            simp_rw [smul_dotProduct, smul_eq_mul]
            simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rfl
          rw [hmp, hTh0]; simp [bundleForm]
        have hv0 : v = 0 := by
          have h1 := congrArg (g x)⁻¹.mulVec hgv0
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW0x.2.2.2.2.2.2.1),
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        apply hne; apply Prod.ext hv0
        have hInr : HasFDerivAt (fun z' : ℂ × ℂ => (x, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) z :=
          (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
        have h0w : fderiv ℂ (fun z' => atlasCoord phi (Q' x ab1 ab2 z') i) z w = 0 := by
          have h1 := congrArg (fun L => L w) (hqDiff.hasFDerivAt.comp z hInr).fderiv
          change fderiv ℂ (fun z' => atlasCoord phi (Q' x ab1 ab2 z') i) z w =
            fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord phi (Q' p.1 ab1 ab2 p.2) i) (x, z) (0, w) at h1
          rw [h1, ← hv0]; exact hker
        have hcontZ : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z := continuousAt_const.prodMk continuousAt_id
        have hEvZ : (fun z' => atlasCoord phi (Q' x ab1 ab2 z') i) =ᶠ[𝓝 z]
            fun z' => atlasCoord phi (Q x ab1 ab2 z') i := hcontZ.tendsto.eventually hqEqEv
        rw [hEvZ.fderiv_eq] at h0w
        exact hW0x.2.1.2.1.2 ab1 ab2 z i hiO (h0w.trans (map_zero _).symm)
    have hUniqTau := (hBridge.1 ι C hInc' hTor).1 tauE tauAff hLiftE hLift
    filter_upwards [hW_EOpen.mem_nhds h0W_E, hUniqTau] with x hxE hEq ab1 ab2 z i hi y
    change (∑ k, xi x k • E x k ab1 ab2 z i) = Y i y + tauAff x ab1 ab2 z i • Tcal i y
    rw [← hEq ab1 ab2 z i hi]
    exact htauE_eq x hxE ab1 ab2 z i hi

private lemma d78_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma d78_atlasMapsTo_congr {ι κ : Type} {n m : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {U' : κ → Set (Fin m → ℂ)} {O' : κ → κ → Set (Fin m → ℂ)}
    {φ' : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
    (hA : IsHoloAtlas n U O φ) (hA' : IsHoloAtlas m U' O' φ')
    {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    {p₁ p₂ : ι × (Fin n → ℂ)} {q₁ q₂ : κ × (Fin m → ℂ)}
    (hp : AtlasSame O φ p₁ p₂) (hq : AtlasSame O' φ' q₁ q₂) :
    AtlasMapsTo O φ O' φ' V f p₁ q₁ ↔ AtlasMapsTo O φ O' φ' V f p₂ q₂ := by
  constructor <;> rintro ⟨p₀, hs, hV, hf⟩
  · exact ⟨p₀, d78_atlasSame_trans hA (d78_atlasSame_symm hA hp) hs, hV, d78_atlasSame_trans hA' hf hq⟩
  · exact ⟨p₀, d78_atlasSame_trans hA hp hs, hV, d78_atlasSame_trans hA' hf (d78_atlasSame_symm hA' hq)⟩

private lemma d78_p1_unit_disk (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (w : ℂ), P1Same a z a' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨a, z, Or.inl ⟨rfl, rfl⟩, mem_closedBall_zero_iff.mpr h⟩
  · have hgt : 1 < ‖z‖ := lt_of_not_ge h
    have hnz : z ≠ 0 := by intro hz; rw [hz, norm_zero] at hgt; linarith
    refine ⟨!a, z⁻¹, Or.inr ⟨by cases a <;> decide, hnz, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt hgt)

private lemma d78_atlasHolAt_inChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) {F : E → ι × (Fin 5 → ℂ)} {x₀ : E} {j : ι}
    (hHol : ∃ k, IsAtlasHolAt O φ F x₀ k) (hj : AtlasInChart O (F x₀) j) :
    IsAtlasHolAt O φ F x₀ j := by
  obtain ⟨k, hk_ev, hk_diff⟩ := hHol
  have hk0 : AtlasInChart O (F x₀) k := hk_ev.self_of_nhds
  let g : E → Fin 5 → ℂ := fun y => atlasCoord φ (F y) k
  have hg_in : g x₀ ∈ O k j := (d78_atlasCoord_overlap hA hk0 hj).1
  have hEv : ∀ᶠ y in 𝓝 x₀, AtlasInChart O (F y) k ∧ g y ∈ O k j :=
    hk_ev.and (hk_diff.continuousAt.tendsto.eventually ((hA.2.1 k j).1.mem_nhds hg_in))
  refine ⟨hEv.mono fun y hy => (hA.2.2.2.2.2.2.1 (F y).1 k j (F y).2 hy.1 hy.2).1, ?_⟩
  have heq : (fun y => atlasCoord φ (F y) j) =ᶠ[𝓝 x₀] (fun y => φ k j (g y)) :=
    hEv.mono fun y hy => ((hA.2.2.2.2.2.2.1 (F y).1 k j (F y).2 hy.1 hy.2).2).symm
  have hcomp : DifferentiableAt ℂ (fun y => φ k j (g y)) x₀ :=
    ((hA.2.2.2.1 k j).differentiableAt ((hA.2.1 k j).1.mem_nhds hg_in)).comp x₀ hk_diff
  exact hcomp.congr_of_eventuallyEq heq

private lemma d78_analyticAt_of_diffOn_fin5 (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D : Set E} {F : E → Fin 5 → ℂ} {x : E}
    (hD : IsOpen D) (hF : DifferentiableOn ℂ F D) (hx : x ∈ D) :
    AnalyticAt ℂ F x := by
  have hana (k : Fin 5) : AnalyticAt ℂ (fun y => F y k) x :=
    hOsg E D (fun y => F y k) hD
      (fun y hy => ((ContinuousLinearMap.proj k : (Fin 5 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt y (hF y hy)))
      x hx
  have hsum : AnalyticAt ℂ (fun y => ∑ k : Fin 5, F y k • Pi.single k (1 : ℂ)) x :=
    Finset.analyticAt_fun_sum Finset.univ fun k _ => (hana k).smul analyticAt_const
  have heq : (fun y => ∑ k : Fin 5, F y k • Pi.single k (1 : ℂ)) = F := by
    funext y m
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [heq] at hsum

private lemma d78_atlasHolOn_inChart_open_analytic (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) {D : Set E} {F : E → ι × (Fin 5 → ℂ)} {x₀ : E} {j : ι}
    (hD : IsOpen D) (hHol : IsAtlasHolOn O φ D F) (hx₀ : x₀ ∈ D) (hj : AtlasInChart O (F x₀) j) :
    IsOpen {x ∈ D | AtlasInChart O (F x) j} ∧
    AnalyticAt ℂ (fun x => atlasCoord φ (F x) j) x₀ := by
  let S_j : Set E := {x ∈ D | AtlasInChart O (F x) j}
  have hAt : ∀ x ∈ S_j, IsAtlasHolAt O φ F x j :=
    fun x hx => d78_atlasHolAt_inChart hA (hHol x hx.1) hx.2
  have hOpen : IsOpen S_j := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [hD.mem_nhds hx.1, (hAt x hx).1] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hDiff : DifferentiableOn ℂ (fun x => atlasCoord φ (F x) j) S_j :=
    fun x hx => (hAt x hx).2.differentiableWithinAt
  exact ⟨hOpen, d78_analyticAt_of_diffOn_fin5 hOsg hOpen hDiff ⟨hx₀, hj⟩⟩

private lemma d78_atlasSame_limit {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ)
    {p q : ℕ → ι × (Fin 5 → ℂ)} {p₀ q₀ : ι × (Fin 5 → ℂ)} {i j : ι}
    (hp_in : ∀ᶠ n in atTop, AtlasInChart O (p n) i) (hp₀ : AtlasInChart O p₀ i)
    (hp_lim : Tendsto (fun n => atlasCoord φ (p n) i) atTop (𝓝 (atlasCoord φ p₀ i)))
    (hq_in : ∀ᶠ n in atTop, AtlasInChart O (q n) j) (hq₀ : AtlasInChart O q₀ j)
    (hq_lim : Tendsto (fun n => atlasCoord φ (q n) j) atTop (𝓝 (atlasCoord φ q₀ j)))
    (hsame : ∀ᶠ n in atTop, AtlasSame O φ (p n) (q n)) :
    AtlasSame O φ p₀ q₀ := by
  have hEv := hp_in.and (hq_in.and hsame)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N, hN⟩ := hEv
  let s : ℕ → Fin 5 → ℂ := fun m => atlasCoord φ (p (m + N)) i
  let t : ℕ → Fin 5 → ℂ := fun m => atlasCoord φ (q (m + N)) j
  have hst : ∀ m, s m ∈ O i j ∧ φ i j (s m) = t m := by
    intro m
    obtain ⟨h1, h2, h3⟩ := hN (m + N) (Nat.le_add_left N m)
    have hp_s : AtlasSame O φ (i, s m) (p (m + N)) := d78_atlasSame_symm hA ⟨h1, rfl⟩
    have hq_t : AtlasSame O φ (q (m + N)) (j, t m) := ⟨h2, rfl⟩
    exact d78_atlasSame_trans hA (d78_atlasSame_trans hA hp_s h3) hq_t
  have hU_i : atlasCoord φ p₀ i ∈ U i := (hA.2.1 i p₀.1).2 (hA.2.2.2.2.1 p₀.1 i hp₀)
  have hU_j : atlasCoord φ q₀ j ∈ U j := (hA.2.1 j q₀.1).2 (hA.2.2.2.2.1 q₀.1 j hq₀)
  have hs_lim : Tendsto s atTop (𝓝 (atlasCoord φ p₀ i)) :=
    hp_lim.comp (tendsto_add_atTop_nat N)
  have ht_lim : Tendsto (fun m => φ i j (s m)) atTop (𝓝 (atlasCoord φ q₀ j)) := by
    have hfun : (fun m => φ i j (s m)) = t := funext fun m => (hst m).2
    rw [hfun]
    exact hq_lim.comp (tendsto_add_atTop_nat N)
  have hLim : AtlasSame O φ (i, atlasCoord φ p₀ i) (j, atlasCoord φ q₀ j) :=
    hA.2.2.2.2.2.2.2 i j (atlasCoord φ p₀ i) hU_i (atlasCoord φ q₀ j) hU_j
      ⟨s, fun m => (hst m).1, hs_lim, ht_lim⟩
  have hP0 : AtlasSame O φ p₀ (i, atlasCoord φ p₀ i) := ⟨hp₀, rfl⟩
  have hQ0 : AtlasSame O φ q₀ (j, atlasCoord φ q₀ j) := ⟨hq₀, rfl⟩
  exact d78_atlasSame_trans hA hP0 (d78_atlasSame_trans hA hLim (d78_atlasSame_symm hA hQ0))

private lemma d78_bool_pair_subseq (ab : ℕ → Bool × Bool) :
    ∃ (c : Bool × Bool) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ n, ab (σ n) = c := by
  classical
  have hInf : ∃ c : Bool × Bool, Set.Infinite {n : ℕ | ab n = c} := by
    by_contra h
    push Not at h
    have hFin : (Set.univ : Set ℕ).Finite := by
      have hcov : (Set.univ : Set ℕ) = ⋃ c : Bool × Bool, {n : ℕ | ab n = c} := by ext n; simp
      rw [hcov]; exact Set.finite_iUnion fun c => h c
    exact Set.infinite_univ hFin
  obtain ⟨c, hc⟩ := hInf
  have hUnb : ∀ N : ℕ, ∃ m, N ≤ m ∧ ab m = c := by
    intro N
    by_contra h; push Not at h
    exact hc ((Set.finite_lt_nat N).subset fun m hm => lt_of_not_ge fun hge => h m hge hm)
  let σ : ℕ → ℕ := Nat.rec (Classical.choose (hUnb 0))
    (fun _ prev => Classical.choose (hUnb (prev + 1)))
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun n =>
      Nat.lt_of_succ_le (Classical.choose_spec (hUnb (σ n + 1))).1
  have hσ_eq : ∀ n, ab (σ n) = c := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec (hUnb 0)).2
    | succ k => exact (Classical.choose_spec (hUnb (σ k + 1))).2
  exact ⟨c, σ, hσ_mono, hσ_eq⟩

private lemma d78_sky0_hol {Λ : ℂ} {ι : Type} {S : RayTuple ι} (hS : IsRayObjectT Λ S) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      ∀ a b, IsAtlasHolOn O φ Set.univ (fun z : ℂ × ℂ => Q 0 a b z) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  obtain ⟨W, hW, hHol⟩ := hS.1.1.2.2.1
  intro a b z _
  obtain ⟨j, hj_ev, hj_diff⟩ := hHol a b (0, z) ⟨mem_of_mem_nhds hW, Set.mem_univ _⟩
  have hEmb : DifferentiableAt ℂ (fun z' : ℂ × ℂ => ((0 : MPt), z')) z :=
    (hasFDerivAt_prodMk_right (0 : MPt) z).differentiableAt
  exact ⟨j, hEmb.continuousAt.tendsto.eventually hj_ev, hj_diff.comp z hEmb⟩

private lemma d78_rayComparison_surj_centralSky (hOsg : T_holo_osgood)
    {Λ : ℂ} {ι κ : Type} {S₁ : RayTuple ι} {S₂ : RayTuple κ} {h : RayHom ι κ}
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂) (hh : IsRayComparisonT S₁ S₂ h) :
    match S₁, S₂, h with
    | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _), (_, O₂, φ₂, _, _, Q₂, _, _, _, _, _), (_, V, _, f, _, _) =>
      ∀ (a' b' : Bool) (z' : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a b z) (Q₂ 0 a' b' z') := by
  classical
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  have hA₁ := hS₁.1.1.1
  have hA₂ := hS₂.1.1.1
  have hSky₁ := hS₁.1.1.2.2.2.self_of_nhds
  have hSky₂ := hS₂.1.1.2.2.2.self_of_nhds
  have hHol₁ := d78_sky0_hol hS₁
  have hHol₂ := d78_sky0_hol hS₂
  obtain ⟨_, hψ0, _, hVnb, hV'nb, hfmap, hf'map, hmf, _, _, hsky, _, _, _⟩ := hh
  let S_img : Bool → Bool → Set (ℂ × ℂ) :=
    fun a' b' => {z' | ∃ a b z, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a b z) (Q₂ 0 a' b' z')}
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hClosed : ∀ a' b', IsClosed (S_img a' b') := by
    intro a' b'
    refine IsSeqClosed.isClosed fun z'n z'₀ hz'n hz'_lim => ?_
    have hKlift : ∀ n, ∃ (ab : Bool × Bool) (z : ℂ × ℂ),
        z ∈ K ∧ AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 ab.1 ab.2 z) (Q₂ 0 a' b' (z'n n)) := by
      intro n
      obtain ⟨a, b, z, hmap⟩ := hz'n n
      obtain ⟨a₁, w₁, hp1, hw1⟩ := d78_p1_unit_disk a z.1
      obtain ⟨b₁, w₂, hp2, hw2⟩ := d78_p1_unit_disk b z.2
      have hs := hSky₁.1 a b z a₁ b₁ (w₁, w₂) ⟨hp1, hp2⟩
      have hself2 := d78_atlasSame_refl hA₂
        ((hA₂.2.1 _ _).2 (hHol₂ a' b' (z'n n) (Set.mem_univ _)).choose_spec.1.self_of_nhds)
      exact ⟨(a₁, b₁), (w₁, w₂), ⟨hw1, hw2⟩,
        (d78_atlasMapsTo_congr hA₁ hA₂ hs hself2).mp hmap⟩
    choose ab_n z_n hz_K hz_map using hKlift
    obtain ⟨⟨a₀, b₀⟩, σ, hσ_mono, hσ_eq⟩ := d78_bool_pair_subseq ab_n
    obtain ⟨z₀, _, τ, hτ_mono, hz_lim⟩ := hK.tendsto_subseq fun n => hz_K (σ n)
    let idx : ℕ → ℕ := fun n => σ (τ n)
    have hidx_lim : Tendsto idx atTop atTop := (hσ_mono.comp hτ_mono).tendsto_atTop
    have hz'_sub : Tendsto (fun n => z'n (idx n)) atTop (𝓝 z'₀) := hz'_lim.comp hidx_lim
    obtain ⟨p₀, hp₀_same, hp₀_V⟩ := hVnb.2 (Q₁ 0 a₀ b₀ z₀) ⟨a₀, b₀, z₀, rfl⟩
    let i := p₀.1
    have hi₀ : AtlasInChart O₁ (Q₁ 0 a₀ b₀ z₀) i := hp₀_same.1
    have hq₁_at := d78_atlasHolAt_inChart hA₁ (hHol₁ a₀ b₀ z₀ (Set.mem_univ _)) hi₀
    have hy₀_V : atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i ∈ V i := by
      change φ₁ (Q₁ 0 a₀ b₀ z₀).1 i (Q₁ 0 a₀ b₀ z₀).2 ∈ V i
      rw [hp₀_same.2]; exact hp₀_V
    have hq₁_ev : ∀ᶠ n in atTop,
        AtlasInChart O₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i ∧
        atlasCoord φ₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i ∈ V i :=
      (hz_lim.eventually hq₁_at.1).and
        ((hq₁_at.2.continuousAt.tendsto.comp hz_lim).eventually ((hVnb.1 i).1.mem_nhds hy₀_V))
    obtain ⟨k₁, hk₁_ev, hk₁_diff⟩ := hfmap.2 (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i) hy₀_V
    obtain ⟨k₂, hk₂_ev, hk₂_diff⟩ := hHol₂ a' b' z'₀ (Set.mem_univ _)
    have hyn_lim : Tendsto (fun n => atlasCoord φ₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i) atTop
        (𝓝 (atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i)) := hq₁_at.2.continuousAt.tendsto.comp hz_lim
    have hSame_ev : ∀ᶠ n in atTop,
        AtlasSame O₂ φ₂ (f (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i)) (Q₂ 0 a' b' (z'n (idx n))) := by
      filter_upwards [hq₁_ev] with n ⟨hin, hVn⟩
      have hm := hz_map (idx n)
      have hab : ab_n (idx n) = (a₀, b₀) := hσ_eq (τ n)
      rw [hab] at hm
      obtain ⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩ := hm
      have hs_ir : AtlasSame O₁ φ₁ (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i) r₀ :=
        d78_atlasSame_trans hA₁ (d78_atlasSame_symm hA₁ ⟨hin, rfl⟩) hr₀_same
      exact d78_atlasSame_trans hA₂ (hfmap.1 _ _ hVn hr₀_V hs_ir) hr₀_f
    have hLim : AtlasSame O₂ φ₂ (f (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i)) (Q₂ 0 a' b' z'₀) :=
      d78_atlasSame_limit hA₂
        (hyn_lim.eventually hk₁_ev) hk₁_ev.self_of_nhds (hk₁_diff.continuousAt.tendsto.comp hyn_lim)
        (hz'_sub.eventually hk₂_ev) hk₂_ev.self_of_nhds (hk₂_diff.continuousAt.tendsto.comp hz'_sub)
        hSame_ev
    exact ⟨a₀, b₀, z₀, (i, atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i), ⟨hi₀, rfl⟩, hy₀_V, hLim⟩
  have hOpen : ∀ a' b', IsOpen (S_img a' b') := by
    intro a' b'
    rw [isOpen_iff_mem_nhds]
    intro z'₀ hz'₀
    obtain ⟨a₀, b₀, z₀, ⟨i, y₀⟩, hp₀_same, hy₀_V, hf_same⟩ := hz'₀
    obtain ⟨⟨k, w₀⟩, hq₀_same, hw₀_V'⟩ := hV'nb.2 (Q₂ 0 a' b' z'₀) ⟨a', b', z'₀, rfl⟩
    have hi₀ : AtlasInChart O₁ (Q₁ 0 a₀ b₀ z₀) i := hp₀_same.1
    have hy₀_eq : atlasCoord φ₁ (Q₁ 0 a₀ b₀ z₀) i = y₀ := hp₀_same.2
    have hfk_same : AtlasSame O₂ φ₂ (f (i, y₀)) (k, w₀) := d78_atlasSame_trans hA₂ hf_same hq₀_same
    have hfk_in : AtlasInChart O₂ (f (i, y₀)) k := hfk_same.1
    have hfk_eq : atlasCoord φ₂ (f (i, y₀)) k = w₀ := hfk_same.2
    have hk₀_in : AtlasInChart O₂ (Q₂ 0 a' b' z'₀) k := hq₀_same.1
    have hk₀_eq : atlasCoord φ₂ (Q₂ 0 a' b' z'₀) k = w₀ := hq₀_same.2
    let q₁ : ℂ × ℂ → Fin 5 → ℂ := fun z => atlasCoord φ₁ (Q₁ 0 a₀ b₀ z) i
    let F : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord φ₂ (f (i, y)) k
    let g₁ : ℂ × ℂ → Fin 5 → ℂ := fun z => F (q₁ z)
    let g₂ : ℂ × ℂ → Fin 5 → ℂ := fun z' => atlasCoord φ₂ (Q₂ 0 a' b' z') k
    have hq₁_oa := d78_atlasHolOn_inChart_open_analytic hOsg hA₁ isOpen_univ (hHol₁ a₀ b₀) (Set.mem_univ z₀) hi₀
    have hF_oa := d78_atlasHolOn_inChart_open_analytic hOsg hA₂ (F := fun y => f (i, y))
      (hVnb.1 i).1 (fun y hy => hfmap.2 (i, y) hy) hy₀_V hfk_in
    have hg₂_oa := d78_atlasHolOn_inChart_open_analytic hOsg hA₂ isOpen_univ (hHol₂ a' b') (Set.mem_univ z'₀) hk₀_in
    have hg₁_ana : AnalyticAt ℂ g₁ z₀ := hF_oa.2.comp_of_eq hq₁_oa.2 hy₀_eq
    have hinj₂ : Function.Injective (fderiv ℂ g₂ z'₀) := hSky₂.2.1.2 a' b' z'₀ k hk₀_in
    obtain ⟨π_lin, hπ_lin⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ g₂ z'₀).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj₂)
    let π : (Fin 5 → ℂ) →L[ℂ] (ℂ × ℂ) := π_lin.toContinuousLinearMap
    have hπ_comp : ∀ v, π (fderiv ℂ g₂ z'₀ v) = v := fun v => LinearMap.congr_fun hπ_lin v
    let G₂ : ℂ × ℂ → ℂ × ℂ := fun z' => π (g₂ z')
    have hG₂_ana : AnalyticAt ℂ G₂ z'₀ := (π.analyticAt (g₂ z'₀)).comp hg₂_oa.2
    have hG₂_fd : fderiv ℂ G₂ z'₀ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have hfd : fderiv ℂ G₂ z'₀ = π.comp (fderiv ℂ g₂ z'₀) :=
        (π.hasFDerivAt.comp z'₀ hg₂_oa.2.differentiableAt.hasFDerivAt).fderiv
      rw [hfd]; apply ContinuousLinearMap.ext; intro v; exact hπ_comp v
    have hG₂_strict : HasStrictFDerivAt G₂
        (ContinuousLinearEquiv.refl ℂ (ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z'₀ := by
      have h1 := hG₂_ana.hasStrictFDerivAt; rwa [hG₂_fd] at h1
    let e₂ := hG₂_strict.toOpenPartialHomeomorph G₂
    have hz'₀_src : z'₀ ∈ e₂.source := hG₂_strict.mem_toOpenPartialHomeomorph_source
    have hloc₂ : HasStrictFDerivAt e₂.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (G₂ z'₀) :=
      hG₂_strict.to_localInverse
    let η : ℂ × ℂ → ℂ × ℂ := fun z => e₂.symm (π (g₁ z))
    have hg₁_0 : g₁ z₀ = g₂ z'₀ := by dsimp only [g₁, F, q₁, g₂]; rw [hy₀_eq, hfk_eq, hk₀_eq]
    have hη_0 : η z₀ = z'₀ := by
      change e₂.symm (π (g₁ z₀)) = z'₀; rw [hg₁_0]; exact e₂.left_inv hz'₀_src
    have hη_strict : HasStrictFDerivAt η (π.comp (fderiv ℂ g₁ z₀)) z₀ := by
      have h1 : HasStrictFDerivAt e₂.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (π (g₁ z₀)) := by
        rwa [hg₁_0]
      simpa only [ContinuousLinearMap.id_comp] using
        h1.comp z₀ (π.hasStrictFDerivAt.comp z₀ hg₁_ana.hasStrictFDerivAt)
    have hTq₁ : Tendsto q₁ (𝓝 z₀) (𝓝 y₀) := by
      have h1 : Tendsto q₁ (𝓝 z₀) (𝓝 (q₁ z₀)) := hq₁_oa.2.continuousAt.tendsto
      have hq₁_0 : q₁ z₀ = y₀ := hy₀_eq
      rwa [hq₁_0] at h1
    have hη_maps : ∀ᶠ z in 𝓝 z₀,
        AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a₀ b₀ z) (Q₂ 0 a' b' (η z)) ∧ η z ∈ e₂.source := by
      by_contra hnot
      have hEx : ∀ n : ℕ, ∃ z ∈ Metric.ball z₀ (1 / ((n : ℝ) + 1)),
          ¬ (AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a₀ b₀ z) (Q₂ 0 a' b' (η z)) ∧ η z ∈ e₂.source) := by
        intro n
        by_contra hall; push Not at hall
        exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds z₀ (by positivity)) hall)
      choose z_n hz_ball hz_bad using hEx
      have hz_lim : Tendsto z_n atTop (𝓝 z₀) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg)
          (fun n => le_of_lt (Metric.mem_ball.mp (hz_ball n)))
          tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨r₁, r₂, hr⟩ := hsky.self_of_nhds
      rw [hψ0] at hr
      have hWlift : ∀ n, ∃ (ab : Bool × Bool) (w : ℂ × ℂ),
          w ∈ K ∧ AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ 0 a₀ b₀ (z_n n)) (Q₂ 0 ab.1 ab.2 w) := by
        intro n
        let a1 := (r₁ a₀ (z_n n).1).1
        let b1 := (r₂ b₀ (z_n n).2).1
        let u1 := (r₁ a₀ (z_n n).1).2
        let u2 := (r₂ b₀ (z_n n).2).2
        obtain ⟨a2, v1, hp1, hv1⟩ := d78_p1_unit_disk a1 u1
        obtain ⟨b2, v2, hp2, hv2⟩ := d78_p1_unit_disk b1 u2
        have hs := hSky₂.1 a1 b1 (u1, u2) a2 b2 (v1, v2) ⟨hp1, hp2⟩
        have hself := d78_atlasSame_refl hA₁
          ((hA₁.2.1 _ _).2 (hHol₁ a₀ b₀ (z_n n) (Set.mem_univ _)).choose_spec.1.self_of_nhds)
        exact ⟨(a2, b2), (v1, v2), ⟨hv1, hv2⟩,
          (d78_atlasMapsTo_congr hA₁ hA₂ hself hs).mp (hr a₀ b₀ (z_n n))⟩
      choose ab_n w_n hw_K hw_map using hWlift
      obtain ⟨⟨a'₁, b'₁⟩, σ, hσ_mono, hσ_eq⟩ := d78_bool_pair_subseq ab_n
      obtain ⟨w₀', _, τ, hτ_mono, hw_lim⟩ := hK.tendsto_subseq fun n => hw_K (σ n)
      let idx : ℕ → ℕ := fun n => σ (τ n)
      have hz_sub : Tendsto (fun n => z_n (idx n)) atTop (𝓝 z₀) :=
        hz_lim.comp (hσ_mono.comp hτ_mono).tendsto_atTop
      have hq₁_ev : ∀ᶠ n in atTop,
          AtlasInChart O₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i ∧ q₁ (z_n (idx n)) ∈ V i := by
        have h1 := hq₁_oa.1.mem_nhds ⟨Set.mem_univ z₀, hi₀⟩
        have h2 := hTq₁.eventually ((hVnb.1 i).1.mem_nhds hy₀_V)
        exact (hz_sub.eventually (Filter.inter_mem h1 h2)).mono fun n hn => ⟨hn.1.2, hn.2⟩
      have hqn_lim : Tendsto (fun n => q₁ (z_n (idx n))) atTop (𝓝 y₀) := hTq₁.comp hz_sub
      obtain ⟨k₂, hk₂_ev, hk₂_diff⟩ := hHol₂ a'₁ b'₁ w₀' (Set.mem_univ _)
      have hSame_ev : ∀ᶠ n in atTop,
          AtlasSame O₂ φ₂ (f (i, q₁ (z_n (idx n)))) (Q₂ 0 a'₁ b'₁ (w_n (idx n))) := by
        filter_upwards [hq₁_ev] with n ⟨hin, hVn⟩
        have hm := hw_map (idx n)
        have hab : ab_n (idx n) = (a'₁, b'₁) := hσ_eq (τ n)
        rw [hab] at hm
        obtain ⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩ := hm
        have hs_ir : AtlasSame O₁ φ₁ (i, q₁ (z_n (idx n))) r₀ :=
          d78_atlasSame_trans hA₁ (d78_atlasSame_symm hA₁ ⟨hin, rfl⟩) hr₀_same
        exact d78_atlasSame_trans hA₂ (hfmap.1 _ _ hVn hr₀_V hs_ir) hr₀_f
      have hLim : AtlasSame O₂ φ₂ (f (i, y₀)) (Q₂ 0 a'₁ b'₁ w₀') :=
        d78_atlasSame_limit hA₂
          (hqn_lim.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩) |>.mono fun _ h => h.2) hfk_in
          (hF_oa.2.continuousAt.tendsto.comp hqn_lim)
          (hw_lim.eventually hk₂_ev) hk₂_ev.self_of_nhds (hk₂_diff.continuousAt.tendsto.comp hw_lim)
          hSame_ev
      have hp1p1 : P1P1Same a'₁ b'₁ w₀' a' b' z'₀ :=
        hSky₂.2.1.1 a'₁ b'₁ w₀' a' b' z'₀ (d78_atlasSame_trans hA₂ (d78_atlasSame_symm hA₂ hLim) hf_same)
      let M₁ : ℂ → ℂ := fun u => if a'₁ = a' then u else u⁻¹
      let M₂ : ℂ → ℂ := fun v => if b'₁ = b' then v else v⁻¹
      let M : ℂ × ℂ → ℂ × ℂ := fun w => (M₁ w.1, M₂ w.2)
      have hM₁_eq : M₁ w₀'.1 = z'₀.1 := by
        rcases hp1p1.1 with ⟨heq, h1⟩ | ⟨hne, _, h1⟩
        · simp only [M₁, heq, ↓reduceIte, h1]
        · simp only [M₁, hne, ↓reduceIte, h1]
      have hM₂_eq : M₂ w₀'.2 = z'₀.2 := by
        rcases hp1p1.2 with ⟨heq, h1⟩ | ⟨hne, _, h1⟩
        · simp only [M₂, heq, ↓reduceIte, h1]
        · simp only [M₂, hne, ↓reduceIte, h1]
      have hM_cont : ContinuousAt M w₀' := by
        have hc1 : ContinuousAt M₁ w₀'.1 := by
          rcases hp1p1.1 with ⟨heq, _⟩ | ⟨hne, hw0, _⟩
          · simp only [M₁, heq, ↓reduceIte]; exact continuousAt_id
          · simp only [M₁, hne, ↓reduceIte]; exact continuousAt_inv₀ hw0
        have hc2 : ContinuousAt M₂ w₀'.2 := by
          rcases hp1p1.2 with ⟨heq, _⟩ | ⟨hne, hw0, _⟩
          · simp only [M₂, heq, ↓reduceIte]; exact continuousAt_id
          · simp only [M₂, hne, ↓reduceIte]; exact continuousAt_inv₀ hw0
        exact (hc1.comp continuousAt_fst).prodMk (hc2.comp continuousAt_snd)
      have hM_lim : Tendsto (fun n => M (w_n (idx n))) atTop (𝓝 z'₀) := by
        have h0 : M w₀' = z'₀ := Prod.ext hM₁_eq hM₂_eq
        have h1 : Tendsto M (𝓝 w₀') (𝓝 z'₀) := by have h2 := hM_cont.tendsto; rwa [h0] at h2
        exact h1.comp hw_lim
      have hM_p1 : ∀ᶠ n in atTop, P1P1Same a'₁ b'₁ (w_n (idx n)) a' b' (M (w_n (idx n))) := by
        have h1 : ∀ᶠ n in atTop, P1Same a'₁ (w_n (idx n)).1 a' (M₁ (w_n (idx n)).1) := by
          rcases hp1p1.1 with ⟨heq, _⟩ | ⟨hne, hw0, _⟩
          · exact Eventually.of_forall fun n => Or.inl ⟨heq, by simp only [M₁, heq, ↓reduceIte]⟩
          · have hne_ev := (continuousAt_fst.tendsto.comp hw_lim).eventually (isOpen_ne.mem_nhds hw0)
            exact hne_ev.mono fun n hn => Or.inr ⟨hne, hn, by simp only [M₁, hne, ↓reduceIte]⟩
        have h2 : ∀ᶠ n in atTop, P1Same b'₁ (w_n (idx n)).2 b' (M₂ (w_n (idx n)).2) := by
          rcases hp1p1.2 with ⟨heq, _⟩ | ⟨hne, hw0, _⟩
          · exact Eventually.of_forall fun n => Or.inl ⟨heq, by simp only [M₂, heq, ↓reduceIte]⟩
          · have hne_ev := (continuousAt_snd.tendsto.comp hw_lim).eventually (isOpen_ne.mem_nhds hw0)
            exact hne_ev.mono fun n hn => Or.inr ⟨hne, hn, by simp only [M₂, hne, ↓reduceIte]⟩
        exact h1.and h2
      have hBig : ∀ᶠ n in atTop,
          (AtlasInChart O₁ (Q₁ 0 a₀ b₀ (z_n (idx n))) i ∧ q₁ (z_n (idx n)) ∈ V i) ∧
          AtlasInChart O₂ (f (i, q₁ (z_n (idx n)))) k ∧
          M (w_n (idx n)) ∈ e₂.source ∧
          AtlasInChart O₂ (Q₂ 0 a' b' (M (w_n (idx n)))) k ∧
          AtlasSame O₂ φ₂ (f (i, q₁ (z_n (idx n)))) (Q₂ 0 a'₁ b'₁ (w_n (idx n))) ∧
          P1P1Same a'₁ b'₁ (w_n (idx n)) a' b' (M (w_n (idx n))) :=
        hq₁_ev.and
          ((hqn_lim.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩) |>.mono fun _ h => h.2).and
            ((hM_lim.eventually (e₂.open_source.mem_nhds hz'₀_src)).and
              ((hM_lim.eventually (hg₂_oa.1.mem_nhds ⟨Set.mem_univ z'₀, hk₀_in⟩) |>.mono fun _ h => h.2).and
                (hSame_ev.and hM_p1))))
      obtain ⟨N, ⟨hin, hVn⟩, hfkN, hsrcN, hgkN, hsameN, hp1N⟩ := hBig.exists
      have hsame_M : AtlasSame O₂ φ₂ (f (i, q₁ (z_n (idx N)))) (Q₂ 0 a' b' (M (w_n (idx N)))) :=
        d78_atlasSame_trans hA₂ hsameN (hSky₂.1 _ _ _ _ _ _ hp1N)
      have hcoord_eq : g₁ (z_n (idx N)) = g₂ (M (w_n (idx N))) := by
        have h1 : AtlasSame O₂ φ₂ (k, g₁ (z_n (idx N))) (k, g₂ (M (w_n (idx N)))) :=
          d78_atlasSame_trans hA₂ (d78_atlasSame_symm hA₂ ⟨hfkN, rfl⟩)
            (d78_atlasSame_trans hA₂ hsame_M ⟨hgkN, rfl⟩)
        have hu : g₁ (z_n (idx N)) ∈ U₂ k := (hA₂.2.1 k _).2 (hA₂.2.2.2.2.1 _ k hfkN)
        have h2 := h1.2; rwa [(hA₂.2.2.1 k).2 _ hu] at h2
      have hM_eq_η : M (w_n (idx N)) = η (z_n (idx N)) := by
        change M (w_n (idx N)) = e₂.symm (π (g₁ (z_n (idx N))))
        rw [hcoord_eq]; exact (e₂.left_inv hsrcN).symm
      rw [hM_eq_η] at hsame_M hsrcN
      exact hz_bad (idx N) ⟨⟨(i, q₁ (z_n (idx N))), ⟨hin, rfl⟩, hVn, hsame_M⟩, hsrcN⟩
    have hg2η : (fun z => g₂ (η z)) =ᶠ[𝓝 z₀] g₁ := by
      have hTη : Tendsto η (𝓝 z₀) (𝓝 z'₀) := by simpa only [hη_0] using hη_strict.continuousAt.tendsto
      filter_upwards [hη_maps, hq₁_oa.1.mem_nhds ⟨Set.mem_univ z₀, hi₀⟩,
        hTq₁.eventually ((hVnb.1 i).1.mem_nhds hy₀_V),
        hTq₁.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩),
        hTη.eventually (hg₂_oa.1.mem_nhds ⟨Set.mem_univ z'₀, hk₀_in⟩)]
        with z ⟨⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩, _⟩ ⟨_, hin⟩ hVn ⟨_, hfk_z⟩ ⟨_, hgk_z⟩
      have hsame_f : AtlasSame O₂ φ₂ (f (i, q₁ z)) (Q₂ 0 a' b' (η z)) :=
        d78_atlasSame_trans hA₂
          (hfmap.1 _ _ hVn hr₀_V (d78_atlasSame_trans hA₁ (d78_atlasSame_symm hA₁ ⟨hin, rfl⟩) hr₀_same))
          hr₀_f
      have h1 : AtlasSame O₂ φ₂ (k, g₁ z) (k, g₂ (η z)) :=
        d78_atlasSame_trans hA₂ (d78_atlasSame_symm hA₂ ⟨hfk_z, rfl⟩)
          (d78_atlasSame_trans hA₂ hsame_f ⟨hgk_z, rfl⟩)
      have hu : g₁ z ∈ U₂ k := (hA₂.2.1 k _).2 (hA₂.2.2.2.2.1 _ k hfk_z)
      have h2 := h1.2; rw [(hA₂.2.2.1 k).2 _ hu] at h2; exact h2.symm
    have hF_inj : Function.Injective (fderiv ℂ F y₀) := by
      let F' : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun w => atlasCoord φ₁ (f' (k, w)) i
      have hmap_0 : AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' (k, w₀) (i, y₀) :=
        hmf (i, y₀) (k, w₀) ⟨(i, y₀), d78_atlasSame_refl hA₁ ((hVnb.1 i).2 hy₀_V), hy₀_V, hfk_same⟩
      obtain ⟨r₀, hr₀_same, hr₀_V', hr₀_f'⟩ := hmap_0
      have hf'_same : AtlasSame O₁ φ₁ (f' (k, w₀)) (i, y₀) :=
        d78_atlasSame_trans hA₁ (hf'map.1 _ _ hw₀_V' hr₀_V' hr₀_same) hr₀_f'
      have hF'_at := d78_atlasHolAt_inChart hA₁ (hf'map.2 (k, w₀) hw₀_V') hf'_same.1
      have hFF' : (fun y => F' (F y)) =ᶠ[𝓝 y₀] id := by
        filter_upwards [hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩,
          hF_oa.2.continuousAt.tendsto.eventually ((hV'nb.1 k).1.mem_nhds (by rwa [hfk_eq]))]
          with y ⟨hyV, hfk_y⟩ hFyV'
        have hm1 : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (i, y) (k, F y) :=
          ⟨(i, y), d78_atlasSame_refl hA₁ ((hVnb.1 i).2 hyV), hyV, ⟨hfk_y, rfl⟩⟩
        obtain ⟨q₀, hq₀_s, hq₀_V', hq₀_f'⟩ := hmf _ _ hm1
        exact (d78_atlasSame_trans hA₁ (hf'map.1 (k, F y) q₀ hFyV' hq₀_V' hq₀_s) hq₀_f').2
      have hFy₀ : F y₀ = w₀ := hfk_eq
      have hcomp : (fderiv ℂ F' w₀).comp (fderiv ℂ F y₀) = ContinuousLinearMap.id ℂ (Fin 5 → ℂ) := by
        have h1 : DifferentiableAt ℂ F' (F y₀) := by rw [hFy₀]; exact hF'_at.2
        have h2 : fderiv ℂ (fun y => F' (F y)) y₀ = (fderiv ℂ F' (F y₀)).comp (fderiv ℂ F y₀) :=
          (h1.hasFDerivAt.comp y₀ hF_oa.2.differentiableAt.hasFDerivAt).fderiv
        rw [hFy₀] at h2; rw [← h2, Filter.EventuallyEq.fderiv_eq hFF', fderiv_id]
      intro u v huv
      have h1 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L u) hcomp
      have h2 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L v) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, huv]
    have hg₁_inj : Function.Injective (fderiv ℂ g₁ z₀) := by
      have hq₁_0 : q₁ z₀ = y₀ := hy₀_eq
      have h1 : DifferentiableAt ℂ F (q₁ z₀) := by rw [hq₁_0]; exact hF_oa.2.differentiableAt
      have hfd : fderiv ℂ g₁ z₀ = (fderiv ℂ F (q₁ z₀)).comp (fderiv ℂ q₁ z₀) :=
        (h1.hasFDerivAt.comp z₀ hq₁_oa.2.differentiableAt.hasFDerivAt).fderiv
      rw [hq₁_0] at hfd; rw [hfd]
      exact hF_inj.comp (hSky₁.2.1.2 a₀ b₀ z₀ i hi₀)
    have hη_inj : Function.Injective (fderiv ℂ η z₀) := by
      have h1 : DifferentiableAt ℂ g₂ (η z₀) := by rw [hη_0]; exact hg₂_oa.2.differentiableAt
      have hfd : fderiv ℂ (fun z => g₂ (η z)) z₀ = (fderiv ℂ g₂ (η z₀)).comp (fderiv ℂ η z₀) :=
        (h1.hasFDerivAt.comp z₀ hη_strict.hasFDerivAt.differentiableAt.hasFDerivAt).fderiv
      rw [hη_0, Filter.EventuallyEq.fderiv_eq hg2η] at hfd
      intro u v huv; apply hg₁_inj; rw [hfd]; simp only [ContinuousLinearMap.comp_apply, huv]
    have hη_surj : Function.Surjective (fderiv ℂ η z₀) :=
      LinearMap.injective_iff_surjective.mp hη_inj
    let L_η : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ η z₀).toLinearMap ⟨hη_inj, hη_surj⟩).toContinuousLinearEquiv
    have hη_strict' : HasStrictFDerivAt η (L_η : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z₀ := by
      have hcoe : (L_η : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = fderiv ℂ η z₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [hcoe, hη_strict.hasFDerivAt.fderiv]; exact hη_strict
    let e_η := hη_strict'.toOpenPartialHomeomorph η
    have hz₀_src : z₀ ∈ e_η.source := hη_strict'.mem_toOpenPartialHomeomorph_source
    have hz'₀_tgt : z'₀ ∈ e_η.target := by rw [← hη_0]; exact e_η.map_source hz₀_src
    have htend_symm : Tendsto e_η.symm (𝓝 z'₀) (𝓝 z₀) := by
      have hc := (e_η.continuousOn_symm.continuousAt (e_η.open_target.mem_nhds hz'₀_tgt)).tendsto
      have hl : e_η.symm z'₀ = z₀ := by rw [← hη_0]; exact e_η.left_inv hz₀_src
      rwa [hl] at hc
    filter_upwards [e_η.open_target.mem_nhds hz'₀_tgt, htend_symm.eventually hη_maps] with z' hz'_tgt ⟨hmap, _⟩
    have hinv : η (e_η.symm z') = z' := e_η.right_inv hz'_tgt
    rw [hinv] at hmap; exact ⟨a₀, b₀, e_η.symm z', hmap⟩
  obtain ⟨r₁, r₂, hr0⟩ := hsky.self_of_nhds
  rw [hψ0] at hr0
  let a'₀ := (r₁ false 0).1
  let b'₀ := (r₂ false 0).1
  have hU0 : S_img a'₀ b'₀ = Set.univ :=
    (isClopen_iff.mp ⟨hClosed a'₀ b'₀, hOpen a'₀ b'₀⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨((r₁ false 0).2, (r₂ false 0).2), false, false, (0, 0), hr0 false false (0, 0)⟩)
  have h11_0 : ((1 : ℂ), (1 : ℂ)) ∈ S_img a'₀ b'₀ := by rw [hU0]; exact Set.mem_univ _
  intro a' b' z'
  have h11 : ((1 : ℂ), (1 : ℂ)) ∈ S_img a' b' := by
    obtain ⟨a, b, z, hmap⟩ := h11_0
    have hp1 : P1Same a'₀ 1 a' 1 := by
      by_cases he : a'₀ = a'
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr ⟨he, one_ne_zero, inv_one.symm⟩
    have hp2 : P1Same b'₀ 1 b' 1 := by
      by_cases he : b'₀ = b'
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr ⟨he, one_ne_zero, inv_one.symm⟩
    have hself := d78_atlasSame_refl hA₁
      ((hA₁.2.1 _ _).2 (hHol₁ a b z (Set.mem_univ _)).choose_spec.1.self_of_nhds)
    exact ⟨a, b, z, (d78_atlasMapsTo_congr hA₁ hA₂ hself (hSky₂.1 _ _ _ _ _ _ ⟨hp1, hp2⟩)).mp hmap⟩
  have hU : S_img a' b' = Set.univ :=
    (isClopen_iff.mp ⟨hClosed a' b', hOpen a' b'⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨(1, 1), h11⟩)
  have hz' : z' ∈ S_img a' b' := by rw [hU]; exact Set.mem_univ _
  exact hz'

private lemma d78_p1p1_vecSec_eq {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {s : Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) (hC : IsSkyChartCompatible O φ σ)
    (hSec : IsSkyVecSection O φ G σ 0 0 s)
    {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ} {j : ι}
    (hp : P1P1Same a1 b1 z1 a2 b2 z2)
    (h1 : AtlasInChart O (σ a1 b1 z1) j) (h2 : AtlasInChart O (σ a2 b2 z2) j) :
    s a1 b1 z1 j = s a2 b2 z2 j := by
  have hmid : AtlasInChart O (σ a2 b1 (z2.1, z1.2)) j := by
    have hs := hC a1 b1 z1 a2 b1 (z2.1, z1.2) ⟨hp.1, Or.inl ⟨rfl, rfl⟩⟩
    exact (d78_atlasInChart_of_same hA hs h1).1
  have hstep1 : s a1 b1 z1 j = s a2 b1 (z2.1, z1.2) j := by
    rcases hp.1 with ⟨ha, hz⟩ | ⟨hne, hnz, hz⟩
    · subst ha; cases z1; cases z2; simp only at hz; subst hz; rfl
    · cases a1 <;> cases a2
      · exact absurd rfl hne
      · have h := hSec.2.2.1 b1 z1 j hnz h1 (by rw [← hz]; exact hmid)
        simpa [hz] using h
      · have hnz' : z2.1 ≠ 0 := by rw [hz]; exact inv_ne_zero hnz
        have h := hSec.2.2.1 b1 (z2.1, z1.2) j hnz' hmid (by simpa [hz, inv_inv] using h1)
        simpa [hz, inv_inv] using h.symm
      · exact absurd rfl hne
  have hstep2 : s a2 b1 (z2.1, z1.2) j = s a2 b2 z2 j := by
    rcases z2 with ⟨z21, z22⟩
    rcases hp.2 with ⟨hb, hz⟩ | ⟨hne, hnz, hz⟩
    · subst hb; cases z1; simp only at hz; subst hz; rfl
    · cases b1 <;> cases b2
      · exact absurd rfl hne
      · simp only at hz
        have h := hSec.2.2.2 a2 (z21, z1.2) j hnz hmid (by rw [← hz]; exact h2)
        simpa [hz] using h
      · simp only at hz
        have hnz' : z22 ≠ 0 := by rw [hz]; exact inv_ne_zero hnz
        have h := hSec.2.2.2 a2 (z21, z22) j hnz' h2 (by simpa [hz, inv_inv] using hmid)
        simpa [hz, inv_inv] using h.symm
      · exact absurd rfl hne
  exact hstep1.trans hstep2

set_option maxHeartbeats 800000 in
private lemma d78_ray_comparison_to_affine
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hOsg : T_holo_osgood)
    (Λ : ℂ) (ι κ : Type) [Fintype ι] [Fintype κ]
    (S1 : RayTuple ι) (S2 : RayTuple κ)
    (hObj1 : IsRayObjectT Λ S1) (hObj2 : IsRayObjectT Λ S2)
    (V1 : ι → Set (Fin 5 → ℂ)) (Tcal1 : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V2 : κ → Set (Fin 5 → ℂ)) (Tcal2 : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (hCal1 : IsContactDualTranslation S1 V1 Tcal1) (hCal2 : IsContactDualTranslation S2 V2 Tcal2)
    (hObjC1 : IsCalibratedAffineObject Λ C1) (hObjC2 : IsCalibratedAffineObject Λ C2) :
    match S1, S2 with
    | (_, O1, phi1, alpha1, c1, Q1, G1, _, _, Y1, _),
      (_, O2, phi2, alpha2, c2, Q2, G2, _, _, Y2, _) =>
      (∀ i, C1.U i ⊆ V1 i) →
      (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O1 (Q1 0 ab1 ab2 z0) i →
        atlasCoord phi1 (Q1 0 ab1 ab2 z0) i ∈ C1.U i) →
      C1.O = (fun i j => O1 i j ∩ C1.U i ∩ (phi1 i j) ⁻¹' C1.U j) →
      C1.phi = phi1 → C1.alpha = alpha1 → C1.c = c1 →
      (∀ ab1 ab2 z, C1.Q 0 ab1 ab2 z = Q1 0 ab1 ab2 z) →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O1 phi1 (C1.Q x ab1 ab2 z) (Q1 x ab1 ab2 z)) →
      (∀ i j, ∀ y ∈ C1.O i j,
        (G1 i j y).mulVec (Tcal1 i y) = (c1 i j y)⁻¹ • Tcal1 j (phi1 i j y) ∧
        (G1 i j y).mulVec (Y1 i y) = Y1 j (phi1 i j y) + C1.a i j y • Tcal1 j (phi1 i j y)) →
      (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
        (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
        (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
        (∀ᶠ x in 𝓝 (0 : MPt),
          match S1 with
          | (_, O, phi, _, _, Q, G, H, I, Y, T) =>
            IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart C1.O (C1.Q x ab1 ab2 z) i →
          let y := atlasCoord phi1 (C1.Q x ab1 ab2 z) i
          (∑ k, xi x k • E x k ab1 ab2 z i) = Y1 i y + C1.tau x ab1 ab2 z i • Tcal1 i y) →
      (∀ j, C2.U j ⊆ V2 j) →
      (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O2 (Q2 0 ab1 ab2 z0) j →
        atlasCoord phi2 (Q2 0 ab1 ab2 z0) j ∈ C2.U j) →
      C2.O = (fun i j => O2 i j ∩ C2.U i ∩ (phi2 i j) ⁻¹' C2.U j) →
      C2.phi = phi2 → C2.alpha = alpha2 → C2.c = c2 →
      (∀ ab1 ab2 z, C2.Q 0 ab1 ab2 z = Q2 0 ab1 ab2 z) →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O2 phi2 (C2.Q x ab1 ab2 z) (Q2 x ab1 ab2 z)) →
      (∀ i j, ∀ y ∈ C2.O i j,
        (G2 i j y).mulVec (Tcal2 i y) = (c2 i j y)⁻¹ • Tcal2 j (phi2 i j y) ∧
        (G2 i j y).mulVec (Y2 i y) = Y2 j (phi2 i j y) + C2.a i j y • Tcal2 j (phi2 i j y)) →
      (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → κ → (Fin 6 → ℂ))
        (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
        (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
        (∀ᶠ x in 𝓝 (0 : MPt),
          match S2 with
          | (_, O, phi, _, _, Q, G, H, I, Y, T) =>
            IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : κ),
          AtlasInChart C2.O (C2.Q x ab1 ab2 z) j →
          let y := atlasCoord phi2 (C2.Q x ab1 ab2 z) j
          (∑ k, xi x k • E x k ab1 ab2 z j) = Y2 j y + C2.tau x ab1 ab2 z j • Tcal2 j y) →
      ∀ h : RayHom ι κ, IsRayComparisonT S1 S2 h →
        ∃ hAff : CalibratedAffineHom ι κ,
          IsCalibratedAffineComparison C1 C2 hAff ∧
          hAff.base = h.1 ∧
          ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι) (j : κ) (A : P81SourceComparison),
            AtlasInChart C1.O (C1.Q 0 ab1 ab2 z0) i →
            let y0 := atlasCoord phi1 (C1.Q 0 ab1 ab2 z0) i
            y0 ∈ A.ray.source →
            IsProp81ChartComparison S1 S2 V1 Tcal1 V2 Tcal2 h i j A →
            ∃ U0 : Set P81RayChart, IsOpen U0 ∧ y0 ∈ U0 ∧ U0 ⊆ A.ray.source ∧
              ∀ y ∈ U0, y ∈ hAff.Vsrc i ∧ AtlasInChart C2.O (hAff.f (i, y)) j ∧
                A.ray y = atlasCoord phi2 (hAff.f (i, y)) j ∧
                A.unit y = hAff.unit i j y ∧ A.shift y = hAff.shift i j y := by
  classical
  rcases S1 with ⟨U1, O1, phi1, alpha1, c1, Q1, G1, H1, I1, Y1, T1⟩
  rcases S2 with ⟨U2, O2, phi2, alpha2, c2, Q2, G2, H2, I2, Y2, T2⟩
  intro hC1U hC1Sat hC1O hC1phi hC1alpha hC1c hC1Q0 hC1Qsame hC1Over hC1Lift
        hC2U hC2Sat hC2O hC2phi hC2alpha hC2c hC2Q0 hC2Qsame hC2Over hC2Lift
        h hComp
  rcases h with ⟨psi, V, V', f, f', B⟩
  have hAt1 := hObj1.1.1.1
  have hAt2 := hObj2.1.1.1
  have hCon1 := hObj1.1.1.2.1
  have hCon2 := hObj2.1.1.2.1
  have hBun1 := hObj1.1.2.1
  have hBun2 := hObj2.1.2.1
  have hAff1 := hObj1.1.2.2.2.2.1
  have hAff2 := hObj2.1.2.2.2.2.1
  have hAtC1 := hObjC1.1.1
  have hAtC2 := hObjC2.1.1
  have ⟨hV1nb, ⟨r1, hr1D, hr1P⟩, _⟩ := hCal1
  have ⟨hV2nb, ⟨r2, hr2D, hr2P⟩, _⟩ := hCal2
  have hTcal1_ne : ∀ i, ∀ y ∈ V1 i, Tcal1 i y ≠ 0 := fun i y hy => by
    rw [(hr1P i y hy).2]; exact smul_ne_zero (hr1P i y hy).1 (hAff1.2.1 i y ((hV1nb.1 i).2 hy))
  have hTcal2_ne : ∀ j, ∀ y ∈ V2 j, Tcal2 j y ≠ 0 := fun j y hy => by
    rw [(hr2P j y hy).2]; exact smul_ne_zero (hr2P j y hy).1 (hAff2.2.1 j y ((hV2nb.1 j).2 hy))
  have hTcal1_diff : ∀ i, DifferentiableOn ℂ (Tcal1 i) (V1 i) := fun i =>
    ((hr1D i).smul ((hAff1.1 i).2.mono (hV1nb.1 i).2)).congr fun y hy => (hr1P i y hy).2
  have hTcal2_diff : ∀ j, DifferentiableOn ℂ (Tcal2 j) (V2 j) := fun j =>
    ((hr2D j).smul ((hAff2.1 j).2.mono (hV2nb.1 j).2)).congr fun y hy => (hr2P j y hy).2
  -- Get central-sky saturated contact-dual calibrations `(V1s, T1s)` and `(V2s, T2s)` via `hCalCard.2.1`
  obtain ⟨⟨V1s, T1s, hCal1s, hSat1s⟩, hUniq1s⟩ := hCalCard.2.1 Λ ι ‹Fintype ι› (U1, O1, phi1, alpha1, c1, Q1, G1, H1, I1, Y1, T1) hObj1
  obtain ⟨⟨V2s, T2s, hCal2s, hSat2s⟩, hUniq2s⟩ := hCalCard.2.1 Λ κ ‹Fintype κ› (U2, O2, phi2, alpha2, c2, Q2, G2, H2, I2, Y2, T2) hObj2
  -- Extract reconstruction frames `(E1, ...)` and `(E2, ...)`
  obtain ⟨E1, A1, ιI1, ξ1, Hm1, hF1Ev, _⟩ := hObj1.2.1
  obtain ⟨E2, A2, ιI2, ξ2, Hm2, hF2Ev, _⟩ := hObj2.2.1
  have hC1Lift0 := hC1Lift E1 A1 ιI1 ξ1 Hm1 (hF1Ev.mono fun x hx => hx.1)
  have hC2Lift0 := hC2Lift E2 A2 ιI2 ξ2 Hm2 (hF2Ev.mono fun x hx => hx.1)
  -- Unpack `hComp : IsRayComparison`
  have ⟨hPsiAn, hPsi0, hPsiD, hVnb, hV'nb, hfMap, hf'Map, hff', hf'f, hfCon, hSkyMap, hBdiff, hBtrans, hBprop⟩ := hComp
  -- Helper: `C1.U i ⊆ U1 i` and `C2.U j ⊆ U2 j`
  have hC1U_subU1 : ∀ i, C1.U i ⊆ U1 i := fun i => Set.Subset.trans (hC1U i) (hV1nb.1 i).2
  have hC2U_subU2 : ∀ j, C2.U j ⊆ U2 j := fun j => Set.Subset.trans (hC2U j) (hV2nb.1 j).2
  -- For EVERY `(i, y)` with `y ∈ C1.U i` that has a representative `(i₁, y₁)` in `V` with `f (i₁, y₁)`
  -- having a representative `(j₁, y₁')` in `V'` and a representative in `C2.U`, build `M i j y`!
  -- First build an open atlas-invariant subset of `Z₁` near `Q₁ 0` covered by `IsProp81ChartComparison` patches!
  have hPatchAt : ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ),
      ∃ (i1 : ι) (j1 : κ) (A : P81SourceComparison) (Uloc : Set (Fin 5 → ℂ)),
        AtlasInChart O1 (Q1 0 ab1 ab2 z0) i1 ∧
        let y0 := atlasCoord phi1 (Q1 0 ab1 ab2 z0) i1
        y0 ∈ Uloc ∧ IsOpen Uloc ∧ Uloc ⊆ A.ray.source ∧
        IsProp81ChartComparison (U1, O1, phi1, alpha1, c1, Q1, G1, H1, I1, Y1, T1)
          (U2, O2, phi2, alpha2, c2, Q2, G2, H2, I2, Y2, T2) V1s T1s V2s T2s
          (psi, V, V', f, f', B) i1 j1 A ∧
        (∀ y ∈ Uloc, y ∈ V i1 ∧ y ∈ V1s i1 ∧ AtlasInChart O2 (f (i1, y)) j1 ∧
          atlasCoord phi2 (f (i1, y)) j1 ∈ V' j1 ∧ atlasCoord phi2 (f (i1, y)) j1 ∈ V2s j1 ∧
          (∃ (i_c : ι) (s1 : ℂ), AtlasInChart O1 (i1, y) i_c ∧ phi1 i1 i_c y ∈ C1.U i_c ∧
            (G1 i1 i_c y).mulVec (T1s i1 y) = (c1 i1 i_c y)⁻¹ • Tcal1 i_c (phi1 i1 i_c y) ∧
            (G1 i1 i_c y).mulVec (Y1 i1 y) = Y1 i_c (phi1 i1 i_c y) + s1 • Tcal1 i_c (phi1 i1 i_c y)) ∧
          (∃ (j_c : κ) (s2 : ℂ), AtlasInChart O2 (f (i1, y)) j_c ∧ atlasCoord phi2 (f (i1, y)) j_c ∈ C2.U j_c ∧
            let y1' := atlasCoord phi2 (f (i1, y)) j1
            (G2 j1 j_c y1').mulVec (T2s j1 y1') = (c2 j1 j_c y1')⁻¹ • Tcal2 j_c (atlasCoord phi2 (f (i1, y)) j_c) ∧
            (G2 j1 j_c y1').mulVec (Y2 j1 y1') = Y2 j_c (atlasCoord phi2 (f (i1, y)) j_c) + s2 • Tcal2 j_c (atlasCoord phi2 (f (i1, y)) j_c))) := by
    intro ab1 ab2 z0
    obtain ⟨⟨i1, y1⟩, hSame1, hy1V⟩ := hVnb.2 (Q1 0 ab1 ab2 z0) ⟨ab1, ab2, z0, rfl⟩
    have hi1In : AtlasInChart O1 (Q1 0 ab1 ab2 z0) i1 := hSame1.1
    have hy1Eq : atlasCoord phi1 (Q1 0 ab1 ab2 z0) i1 = y1 := hSame1.2
    have hy1V1s : y1 ∈ V1s i1 := by rw [← hy1Eq]; exact hSat1s ab1 ab2 z0 i1 hi1In
    obtain ⟨r1_0, r2_0, hr0⟩ := hSkyMap.self_of_nhds
    have hMaps0 := hr0 ab1 ab2 z0
    rw [hPsi0] at hMaps0
    obtain ⟨p0, hSameP0, hp0V, hfp0⟩ := hMaps0
    have hSameI1P0 : AtlasSame O1 phi1 (i1, y1) p0 := d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 hSame1) hSameP0
    have hfSame : AtlasSame O2 phi2 (f (i1, y1)) (Q2 0 (r1_0 ab1 z0.1).1 (r2_0 ab2 z0.2).1 ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2)) :=
      d78_atlasSame_trans hAt2 (hfMap.1 (i1, y1) p0 hy1V hp0V hSameI1P0) hfp0
    obtain ⟨⟨j1, y1'⟩, hSame2, hy1'V'⟩ := hV'nb.2 _ ⟨(r1_0 ab1 z0.1).1, (r2_0 ab2 z0.2).1, ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2), rfl⟩
    have hSameF2 : AtlasSame O2 phi2 (f (i1, y1)) (j1, y1') := d78_atlasSame_trans hAt2 hfSame hSame2
    have hj1In : AtlasInChart O2 (f (i1, y1)) j1 := hSameF2.1
    have hy1'Eq : atlasCoord phi2 (f (i1, y1)) j1 = y1' := hSameF2.2
    have hy1'V2s : y1' ∈ V2s j1 := by
      have hEq2 : atlasCoord phi2 (Q2 0 (r1_0 ab1 z0.1).1 (r2_0 ab2 z0.2).1 ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2)) j1 = y1' := hSame2.2
      rw [← hEq2]; exact hSat2s _ _ _ j1 hSame2.1
    obtain ⟨A, hy1A, hAprop⟩ := hCalCard.2.2.2 Λ ι κ ‹Fintype ι› ‹Fintype κ›
      (U1, O1, phi1, alpha1, c1, Q1, G1, H1, I1, Y1, T1)
      (U2, O2, phi2, alpha2, c2, Q2, G2, H2, I2, Y2, T2)
      (psi, V, V', f, f', B) hObj1 hObj2 hComp V1s T1s V2s T2s hCal1s hCal2s
      ab1 ab2 z0 i1 j1 hi1In (by rwa [hy1Eq]) (by rwa [hy1Eq])
      (by rwa [hy1Eq]) (by rw [hy1Eq, hy1'Eq]; exact hy1'V') (by rw [hy1Eq, hy1'Eq]; exact hy1'V2s)
    let i_c : ι := (Q1 0 ab1 ab2 z0).1
    have hi_cIn : AtlasInChart C1.O (C1.Q 0 ab1 ab2 z0) i_c := by
      obtain ⟨W_inc1, hW1, hWhol1⟩ := hObjC1.1.2.2.1
      obtain ⟨k, hNearK, _⟩ := hWhol1 ab1 ab2 (0, z0) ⟨mem_of_mem_nhds hW1, Set.mem_univ z0⟩
      have hmemU : (C1.Q 0 ab1 ab2 z0).2 ∈ C1.U (C1.Q 0 ab1 ab2 z0).1 := (hAtC1.2.1 _ _).2 hNearK.self_of_nhds
      have heq1 : (C1.Q 0 ab1 ab2 z0).1 = i_c := by rw [hC1Q0]
      show (C1.Q 0 ab1 ab2 z0).2 ∈ C1.O (C1.Q 0 ab1 ab2 z0).1 i_c
      rw [heq1, (hAtC1.2.2.1 i_c).1]; rwa [← heq1]
    have hInIcO : AtlasInChart O1 (Q1 0 ab1 ab2 z0) i_c := by rw [hC1O, hC1Q0] at hi_cIn; exact hi_cIn.1.1
    have hy_cEq : atlasCoord phi1 (Q1 0 ab1 ab2 z0) i_c ∈ C1.U i_c := by
      have h1 : (Q1 0 ab1 ab2 z0).2 ∈ C1.U i_c := by
        have h2 := (hAtC1.2.1 (C1.Q 0 ab1 ab2 z0).1 i_c).2 hi_cIn; rwa [hC1Q0] at h2
      have h3 : phi1 i_c i_c (Q1 0 ab1 ab2 z0).2 = (Q1 0 ab1 ab2 z0).2 :=
        (hAt1.2.2.1 i_c).2 _ (hC1U_subU1 i_c h1)
      show phi1 i_c i_c (Q1 0 ab1 ab2 z0).2 ∈ C1.U i_c; rwa [h3]
    have hSameIc : AtlasInChart O1 (i1, y1) i_c ∧ phi1 i1 i_c y1 = atlasCoord phi1 (Q1 0 ab1 ab2 z0) i_c := by
      have hov := d78_atlasCoord_overlap hAt1 hi1In hInIcO
      rw [hy1Eq] at hov; exact hov
    obtain ⟨Phi1, hPhi1Src, hPhi1⟩ := hCalCard.2.2.1 Λ ι ‹Fintype ι›
      (U1, O1, phi1, alpha1, c1, Q1, G1, H1, I1, Y1, T1) hObj1 V1s T1s hCal1s ab1 ab2 z0 i1 i_c
      hi1In hInIcO (hSat1s ab1 ab2 z0 i1 hi1In) (hSat1s ab1 ab2 z0 i_c hInIcO)
    have hT1sEqEv : T1s i_c =ᶠ[𝓝 (phi1 i1 i_c y1)] Tcal1 i_c := by
      rw [hSameIc.2]
      exact hUniq1s V1s V1 T1s Tcal1 hCal1s hCal1 ab1 ab2 z0 i_c hInIcO
        (hSat1s ab1 ab2 z0 i_c hInIcO) (hC1U i_c hy_cEq)
    let q2 := Q2 0 (r1_0 ab1 z0.1).1 (r2_0 ab2 z0.2).1 ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2)
    let j_c : κ := q2.1
    have hj_cIn : AtlasInChart C2.O (C2.Q 0 (r1_0 ab1 z0.1).1 (r2_0 ab2 z0.2).1 ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2)) j_c := by
      obtain ⟨W_inc2, hW2, hWhol2⟩ := hObjC2.1.2.2.1
      obtain ⟨k, hNearK, _⟩ := hWhol2 (r1_0 ab1 z0.1).1 (r2_0 ab2 z0.2).1 (0, ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2))
        ⟨mem_of_mem_nhds hW2, Set.mem_univ _⟩
      have hmemU := (hAtC2.2.1 _ _).2 hNearK.self_of_nhds
      have heq2 : (C2.Q 0 (r1_0 ab1 z0.1).1 (r2_0 ab2 z0.2).1 ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2)).1 = j_c := by
        rw [hC2Q0]
      show (C2.Q 0 _ _ _).2 ∈ C2.O _ j_c
      rw [heq2, (hAtC2.2.2.1 j_c).1]; rwa [← heq2]
    have hj_cInO2 : AtlasInChart O2 q2 j_c := by rw [hC2O, hC2Q0] at hj_cIn; exact hj_cIn.1.1
    have hy_c2Mem : atlasCoord phi2 q2 j_c ∈ C2.U j_c := by
      have h1 : q2.2 ∈ C2.U j_c := by
        have h2 := (hAtC2.2.1 _ j_c).2 hj_cIn; rwa [hC2Q0] at h2
      have h3 : phi2 j_c j_c q2.2 = q2.2 := (hAt2.2.2.1 j_c).2 _ (hC2U_subU2 j_c h1)
      show phi2 j_c j_c q2.2 ∈ C2.U j_c; rwa [h3]
    have hj1j_c : y1' ∈ O2 j1 j_c ∧ phi2 j1 j_c y1' = atlasCoord phi2 q2 j_c := by
      have hov := d78_atlasCoord_overlap hAt2 hSame2.1 hj_cInO2
      have hEq2 : atlasCoord phi2 q2 j1 = y1' := hSame2.2
      rw [hEq2] at hov; exact hov
    obtain ⟨Phi2, hPhi2Src, hPhi2⟩ := hCalCard.2.2.1 Λ κ ‹Fintype κ›
      (U2, O2, phi2, alpha2, c2, Q2, G2, H2, I2, Y2, T2) hObj2 V2s T2s hCal2s
      (r1_0 ab1 z0.1).1 (r2_0 ab2 z0.2).1 ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2) j1 j_c
      hSame2.1 hj_cInO2 (hSat2s _ _ _ j1 hSame2.1) (hSat2s _ _ _ j_c hj_cInO2)
    have hT2sEqEv : T2s j_c =ᶠ[𝓝 (phi2 j1 j_c y1')] Tcal2 j_c := by
      rw [hj1j_c.2]
      exact hUniq2s V2s V2 T2s Tcal2 hCal2s hCal2 _ _ _ j_c hj_cInO2
        (hSat2s _ _ _ j_c hj_cInO2) (hC2U j_c hy_c2Mem)
    have hphi1_cont : ContinuousAt (phi1 i1 i_c) y1 :=
      ((hAt1.2.2.2.1 i1 i_c _ hSameIc.1).differentiableAt ((hAt1.2.1 i1 i_c).1.mem_nhds hSameIc.1)).continuousAt
    have hAray_cont : ContinuousAt A.ray y1 := A.ray.continuousAt (by rwa [← hy1Eq])
    have hAray0 : A.ray y1 = y1' := by
      have h1 := (hAprop.2.2.1 y1 (by rwa [← hy1Eq])).2.2.2.1; rw [h1, hy1'Eq]
    have hphi2_cont : ContinuousAt (phi2 j1 j_c ∘ A.ray) y1 := by
      have hc2 : ContinuousAt (phi2 j1 j_c) (A.ray y1) := by
        rw [hAray0]
        exact ((hAt2.2.2.2.1 j1 j_c _ hj1j_c.1).differentiableAt ((hAt2.2.1 j1 j_c).1.mem_nhds hj1j_c.1)).continuousAt
      exact hc2.comp hAray_cont
    have hEvU : ∀ᶠ y in 𝓝 y1, y ∈ A.ray.source ∧ y ∈ Phi1.ray.source ∧ y ∈ O1 i1 i_c ∧ phi1 i1 i_c y ∈ C1.U i_c ∧
        T1s i_c (phi1 i1 i_c y) = Tcal1 i_c (phi1 i1 i_c y) ∧
        A.ray y ∈ Phi2.ray.source ∧ A.ray y ∈ O2 j1 j_c ∧ phi2 j1 j_c (A.ray y) ∈ C2.U j_c ∧
        T2s j_c (phi2 j1 j_c (A.ray y)) = Tcal2 j_c (phi2 j1 j_c (A.ray y)) := by
      have hPhi2Src' : y1' ∈ Phi2.ray.source := by
        have hEq2 : atlasCoord phi2 q2 j1 = y1' := hSame2.2
        rwa [← hEq2]
      filter_upwards [A.ray.open_source.mem_nhds (by rwa [← hy1Eq]),
        Phi1.ray.open_source.mem_nhds (by rwa [← hy1Eq]),
        (hAt1.2.1 i1 i_c).1.mem_nhds hSameIc.1,
        hphi1_cont.preimage_mem_nhds ((hAtC1.1 i_c).mem_nhds (by rw [hSameIc.2]; exact hy_cEq)),
        hphi1_cont.tendsto.eventually hT1sEqEv,
        hAray_cont.preimage_mem_nhds (Phi2.ray.open_source.mem_nhds (by rw [hAray0]; exact hPhi2Src')),
        hAray_cont.preimage_mem_nhds ((hAt2.2.1 j1 j_c).1.mem_nhds (by rw [hAray0]; exact hj1j_c.1)),
        hphi2_cont.preimage_mem_nhds ((hAtC2.1 j_c).mem_nhds (by simp only [Function.comp_apply, hAray0, hj1j_c.2]; exact hy_c2Mem)),
        (by simpa only [Function.comp_apply, hAray0] using hphi2_cont.tendsto : Tendsto (phi2 j1 j_c ∘ A.ray) (𝓝 y1) (𝓝 (phi2 j1 j_c y1'))).eventually hT2sEqEv]
        with y h1 h1p h2 h3 h4 h5p h5 h6 h7
      exact ⟨h1, h1p, h2, h3, h4, h5p, h5, h6, h7⟩
    obtain ⟨Uloc, hUlocSub, hUlocOpen, hy1Uloc⟩ := _root_.mem_nhds_iff.mp hEvU
    refine ⟨i1, j1, A, Uloc, hi1In, by rwa [hy1Eq], hUlocOpen, fun y hy => (hUlocSub hy).1, hAprop, ?_⟩
    intro y hy
    have hU := hUlocSub hy
    have hAp := hAprop.2.2.1 y hU.1
    have hP1 := hPhi1.2.2 y hU.2.1
    have hP2 := hPhi2.2.2 (A.ray y) hU.2.2.2.2.2.1
    have hj_cInY : AtlasInChart O2 (f (i1, y)) j_c ∧ atlasCoord phi2 (f (i1, y)) j_c = phi2 j1 j_c (A.ray y) := by
      have htr := hAt2.2.2.2.2.2.2.1 (f (i1, y)).1 j1 j_c (f (i1, y)).2 hAp.2.2.1
        (by change atlasCoord phi2 (f (i1, y)) j1 ∈ O2 j1 j_c; rw [← hAp.2.2.2.1]; exact hU.2.2.2.2.2.2.1)
      exact ⟨htr.1, by rw [hAp.2.2.2.1]; exact htr.2.symm⟩
    refine ⟨hAp.1, hAp.2.1, hAp.2.2.1, by rw [← hAp.2.2.2.1]; exact hAp.2.2.2.2.1,
      by rw [← hAp.2.2.2.1]; exact hAp.2.2.2.2.2.1,
      ⟨i_c, Phi1.shift y, hU.2.2.1, hU.2.2.2.1, ?_, ?_⟩,
      ⟨j_c, Phi2.shift (A.ray y), hj_cInY.1, by rw [hj_cInY.2]; exact hU.2.2.2.2.2.2.2.1, ?_, ?_⟩⟩
    · have h1 := hP1.2.2.2.2.2.1
      rw [hP1.2.2.2.1, hP1.2.2.2.2.1, hU.2.2.2.2.1] at h1; exact h1
    · have h1 := hP1.2.2.2.2.2.2
      rw [hP1.2.2.2.1, hU.2.2.2.2.1] at h1; exact h1
    · have h1 := hP2.2.2.2.2.2.1
      rw [hP2.2.2.2.1, hP2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2, ← hj_cInY.2, hAp.2.2.2.1] at h1; exact h1
    · have h1 := hP2.2.2.2.2.2.2
      rw [hP2.2.2.2.1, hU.2.2.2.2.2.2.2.2, ← hj_cInY.2] at h1
      simpa only [← hAp.2.2.2.1] using h1
  choose iP jP AP UlocP hiP hyP hUlocOpenP hUlocSubAP hApropP hUlocPropP using hPatchAt
  let InGoodSrc : ι × (Fin 5 → ℂ) → Prop := fun p =>
    ∃ (ab1 ab2 : Bool) (z0 : ℂ × ℂ),
      AtlasInChart O1 p (iP ab1 ab2 z0) ∧ atlasCoord phi1 p (iP ab1 ab2 z0) ∈ UlocP ab1 ab2 z0
  let Vsrc : ι → Set (Fin 5 → ℂ) := fun i => {y ∈ C1.U i | InGoodSrc (i, y)}
  have hVsrc_open : ∀ i, IsOpen (Vsrc i) := by
    intro i
    have hEq : Vsrc i = C1.U i ∩ ⋃ (ab1 : Bool) (ab2 : Bool) (z0 : ℂ × ℂ),
        (O1 i (iP ab1 ab2 z0) ∩ (phi1 i (iP ab1 ab2 z0)) ⁻¹' UlocP ab1 ab2 z0) := by
      ext y; simp only [Vsrc, InGoodSrc, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_preimage, AtlasInChart, atlasCoord]; rfl
    rw [hEq]
    refine (hAtC1.1 i).inter (isOpen_iUnion fun ab1 => isOpen_iUnion fun ab2 => isOpen_iUnion fun z0 => ?_)
    exact (hAt1.2.2.2.1 i (iP ab1 ab2 z0)).continuousOn.isOpen_inter_preimage
      (hAt1.2.1 i (iP ab1 ab2 z0)).1 (hUlocOpenP ab1 ab2 z0)
  have hVsrc_sub : ∀ i, Vsrc i ⊆ C1.U i := fun i y hy => hy.1
  have hVsrc_good : ∀ (i : ι) (y : Fin 5 → ℂ), y ∈ Vsrc i →
      ∃ (i1 : ι) (j1 : κ) (y1 : Fin 5 → ℂ) (A : P81SourceComparison),
        AtlasSame O1 phi1 (i, y) (i1, y1) ∧ y1 ∈ V i1 ∧ y1 ∈ V1s i1 ∧ y1 ∈ A.ray.source ∧
        IsProp81ChartComparison (U1, O1, phi1, alpha1, c1, Q1, G1, H1, I1, Y1, T1)
          (U2, O2, phi2, alpha2, c2, Q2, G2, H2, I2, Y2, T2) V1s T1s V2s T2s
          (psi, V, V', f, f', B) i1 j1 A ∧
        AtlasInChart O2 (f (i1, y1)) j1 ∧
        atlasCoord phi2 (f (i1, y1)) j1 ∈ V' j1 ∧ atlasCoord phi2 (f (i1, y1)) j1 ∈ V2s j1 ∧
        (∃ (i_c : ι) (s1 : ℂ), AtlasInChart O1 (i1, y1) i_c ∧ phi1 i1 i_c y1 ∈ C1.U i_c ∧
          (G1 i1 i_c y1).mulVec (T1s i1 y1) = (c1 i1 i_c y1)⁻¹ • Tcal1 i_c (phi1 i1 i_c y1) ∧
          (G1 i1 i_c y1).mulVec (Y1 i1 y1) = Y1 i_c (phi1 i1 i_c y1) + s1 • Tcal1 i_c (phi1 i1 i_c y1)) ∧
        (∃ (j_c : κ) (s2 : ℂ), AtlasInChart O2 (f (i1, y1)) j_c ∧ atlasCoord phi2 (f (i1, y1)) j_c ∈ C2.U j_c ∧
          let y1' := atlasCoord phi2 (f (i1, y1)) j1
          (G2 j1 j_c y1').mulVec (T2s j1 y1') = (c2 j1 j_c y1')⁻¹ • Tcal2 j_c (atlasCoord phi2 (f (i1, y1)) j_c) ∧
          (G2 j1 j_c y1').mulVec (Y2 j1 y1') = Y2 j_c (atlasCoord phi2 (f (i1, y1)) j_c) + s2 • Tcal2 j_c (atlasCoord phi2 (f (i1, y1)) j_c)) := by
    intro i y ⟨_, ab1, ab2, z0, hIn, hMem⟩
    have hP := hUlocPropP ab1 ab2 z0 _ hMem
    exact ⟨iP ab1 ab2 z0, jP ab1 ab2 z0, atlasCoord phi1 (i, y) (iP ab1 ab2 z0), AP ab1 ab2 z0,
      ⟨hIn, rfl⟩, hP.1, hP.2.1, hUlocSubAP ab1 ab2 z0 hMem, hApropP ab1 ab2 z0,
      hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩
  let fAff : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ) := fun p =>
    if h : p.2 ∈ Vsrc p.1 then
      let hG := hVsrc_good p.1 p.2 h
      let i1 := Classical.choose hG
      let y1 := Classical.choose (Classical.choose_spec (Classical.choose_spec hG))
      let hjc := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hG)))).2.2.2.2.2.2.2.2.2
      (Classical.choose hjc, atlasCoord phi2 (f (i1, y1)) (Classical.choose hjc))
    else f p
  have hfAff_prop : ∀ (i : ι) (y : Fin 5 → ℂ), y ∈ Vsrc i →
      (fAff (i, y)).2 ∈ C2.U (fAff (i, y)).1 ∧
      ∀ (i1 : ι) (y1 : Fin 5 → ℂ), y1 ∈ V i1 → AtlasSame O1 phi1 (i, y) (i1, y1) →
        AtlasSame O2 phi2 (fAff (i, y)) (f (i1, y1)) := by
    intro i y hy
    have hG := hVsrc_good i y hy
    let i1' := Classical.choose hG
    let h1 := Classical.choose_spec hG
    let j1' := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let y1' := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let A' := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let hjc := h4.2.2.2.2.2.2.2.2.2
    have hEq : fAff (i, y) = (Classical.choose hjc, atlasCoord phi2 (f (i1', y1')) (Classical.choose hjc)) := by
      simp only [fAff, dite_eq_left hy]; rfl
    have hsp := Classical.choose_spec (Classical.choose_spec hjc)
    rw [hEq]
    refine ⟨hsp.2.1, fun i1 y1 hy1 hSame1 => ?_⟩
    have hSameF : AtlasSame O2 phi2 (Classical.choose hjc, atlasCoord phi2 (f (i1', y1')) (Classical.choose hjc)) (f (i1', y1')) :=
      ⟨hAt2.2.2.2.2.1 _ _ hsp.1, hAt2.2.2.2.2.2.1 _ _ _ hsp.1⟩
    have hSame1' : AtlasSame O1 phi1 (i1', y1') (i1, y1) :=
      d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 h4.1) hSame1
    exact d78_atlasSame_trans hAt2 hSameF (hfMap.1 (i1', y1') (i1, y1) h4.2.1 hy1 hSame1')
  let Vtgt : κ → Set (Fin 5 → ℂ) := fun j =>
    {y' ∈ C2.U j | ∃ (j1 : κ), AtlasInChart O2 (j, y') j1 ∧ phi2 j j1 y' ∈ V' j1 ∧
      ∃ (i : ι), AtlasInChart O1 (f' (j1, phi2 j j1 y')) i ∧ atlasCoord phi1 (f' (j1, phi2 j j1 y')) i ∈ Vsrc i}
  have hVtgt_open : ∀ j, IsOpen (Vtgt j) := by
    intro j
    rw [isOpen_iff_mem_nhds]
    intro y' ⟨hy'C2, j1, hjj1, hV'j1, i, hiIn, hiVsrc⟩
    have hphi2D : ContinuousAt (phi2 j j1) y' :=
      ((hAt2.2.2.2.1 j j1 _ hjj1).differentiableAt ((hAt2.2.1 j j1).1.mem_nhds hjj1)).continuousAt
    obtain ⟨k, hNearK, hDiffK⟩ := hf'Map.2 (j1, phi2 j j1 y') hV'j1
    have hki : atlasCoord phi1 (f' (j1, phi2 j j1 y')) k ∈ O1 k i :=
      (d78_atlasCoord_overlap hAt1 hNearK.self_of_nhds hiIn).1
    have hDiffI : DifferentiableAt ℂ (fun w => atlasCoord phi1 (f' (j1, w)) i) (phi2 j j1 y') := by
      have hev : (fun w => atlasCoord phi1 (f' (j1, w)) i) =ᶠ[𝓝 (phi2 j j1 y')]
          fun w => phi1 k i (atlasCoord phi1 (f' (j1, w)) k) := by
        filter_upwards [hNearK, hDiffK.continuousAt.preimage_mem_nhds ((hAt1.2.1 k i).1.mem_nhds hki)]
          with w h1 h2
        exact (hAt1.2.2.2.2.2.2.1 (f' (j1, w)).1 k i (f' (j1, w)).2 h1 h2).2.symm
      have hcompI : DifferentiableAt ℂ (fun w => phi1 k i (atlasCoord phi1 (f' (j1, w)) k)) (phi2 j j1 y') :=
        (((hAt1.2.2.2.1 k i) _ hki).differentiableAt ((hAt1.2.1 k i).1.mem_nhds hki)).comp (phi2 j j1 y') hDiffK
      exact hcompI.congr_of_eventuallyEq hev
    filter_upwards [(hAtC2.1 j).mem_nhds hy'C2, (hAt2.2.1 j j1).1.mem_nhds hjj1,
      hphi2D.preimage_mem_nhds ((hV'nb.1 j1).1.mem_nhds hV'j1),
      hphi2D.tendsto.eventually hNearK,
      hphi2D.tendsto.eventually (hDiffK.continuousAt.preimage_mem_nhds ((hAt1.2.1 k i).1.mem_nhds hki)),
      (hDiffI.continuousAt.comp hphi2D).preimage_mem_nhds ((hVsrc_open i).mem_nhds hiVsrc)]
      with w h1 h2 h3 h4 h5 h6
    have hwIn : AtlasInChart O1 (f' (j1, phi2 j j1 w)) i :=
      (hAt1.2.2.2.2.2.2.1 (f' (j1, phi2 j j1 w)).1 k i (f' (j1, phi2 j j1 w)).2 h4 h5).1
    exact ⟨h1, j1, h2, h3, i, hwIn, h6⟩
  let fInvAff : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ) := fun q =>
    if h : q.2 ∈ Vtgt q.1 then
      let j1 := Classical.choose h.2
      let h1 := Classical.choose_spec h.2
      let i := Classical.choose h1.2.2
      (i, atlasCoord phi1 (f' (j1, phi2 q.1 j1 q.2)) i)
    else f' q
  have hfInvAff_prop : ∀ (j : κ) (y' : Fin 5 → ℂ), y' ∈ Vtgt j →
      (fInvAff (j, y')).2 ∈ Vsrc (fInvAff (j, y')).1 ∧
      ∀ (j1 : κ) (y1' : Fin 5 → ℂ), y1' ∈ V' j1 → AtlasSame O2 phi2 (j, y') (j1, y1') →
        AtlasSame O1 phi1 (fInvAff (j, y')) (f' (j1, y1')) := by
    intro j y' hy'
    let j1' := Classical.choose hy'.2
    let h1 := Classical.choose_spec hy'.2
    let i' := Classical.choose h1.2.2
    have hsp := Classical.choose_spec h1.2.2
    have hEq : fInvAff (j, y') = (i', atlasCoord phi1 (f' (j1', phi2 j j1' y')) i') := by
      simp only [fInvAff, dite_eq_left hy']; rfl
    rw [hEq]
    refine ⟨hsp.2, fun j1 y1' hy1' hSame2 => ?_⟩
    have hSameF' : AtlasSame O1 phi1 (i', atlasCoord phi1 (f' (j1', phi2 j j1' y')) i') (f' (j1', phi2 j j1' y')) :=
      ⟨hAt1.2.2.2.2.1 _ _ hsp.1, hAt1.2.2.2.2.2.1 _ _ _ hsp.1⟩
    have hSame2' : AtlasSame O2 phi2 (j1', phi2 j j1' y') (j1, y1') :=
      d78_atlasSame_trans hAt2 (d78_atlasSame_symm hAt2 ⟨h1.1, rfl⟩) hSame2
    exact d78_atlasSame_trans hAt1 hSameF' (hf'Map.1 (j1', phi2 j j1' y') (j1, y1') h1.2.1 hy1' hSame2')
  -- Canonical bundle comparison matrix `M i j y`, contact pullback `uVal`, and affine shift `sVal`!
  have hM_exists : ∀ (i : ι) (j : κ) (y : Fin 5 → ℂ), y ∈ Vsrc i → AtlasInChart C2.O (fAff (i, y)) j →
      let y' := atlasCoord phi2 (fAff (i, y)) j
      ∃ (M : Matrix (Fin 6) (Fin 6) ℂ) (uVal sVal : ℂ),
        uVal ≠ 0 ∧
        (∀ (i1 : ι) (j1 : κ) (y1 : Fin 5 → ℂ), y1 ∈ V i1 → AtlasSame O1 phi1 (i, y) (i1, y1) →
          AtlasInChart O2 (f (i1, y1)) j1 →
          M = G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1) * B i1 j1 y1 * G1 i i1 y) ∧
        M.mulVec (Tcal1 i y) = uVal⁻¹ • Tcal2 j y' ∧
        M.mulVec (Y1 i y) = Y2 j y' + sVal • Tcal2 j y' ∧
        (∀ w : Fin 5 → ℂ, alpha2 j y' (fderiv ℂ (fun z => atlasCoord phi2 (fAff (i, z)) j) y w) = uVal * alpha1 i y w) := by
    intro i j y hy hij y'
    obtain ⟨i1, j1, y1, A, hSame1, hy1V, hy1V1s, hy1A, hAprop, hj1In, hy1'V', hy1'V2s,
      ⟨i_c, s1, hi_cIn, hi_cU, hG1_T1s, hG1_Y1s⟩, ⟨j_c, s2, hj_cIn, hj_cU, hG2_T2s, hG2_Y2s⟩⟩ := hVsrc_good i y hy
    have hfAffSame : AtlasSame O2 phi2 (fAff (i, y)) (f (i1, y1)) := (hfAff_prop i y hy).2 i1 y1 hy1V hSame1
    have hjInO2 : AtlasInChart O2 (f (i1, y1)) j ∧ atlasCoord phi2 (f (i1, y1)) j = y' := by
      have hInC2O : AtlasInChart O2 (fAff (i, y)) j := by rw [hC2O] at hij; exact hij.1.1
      have h1 := d78_atlasInChart_of_same hAt2 hfAffSame hInC2O
      exact ⟨h1.1, h1.2⟩
    have hy'C2U : y' ∈ C2.U j := by rw [hC2O] at hij; exact hij.2
    let y1' : Fin 5 → ℂ := atlasCoord phi2 (f (i1, y1)) j1
    let M : Matrix (Fin 6) (Fin 6) ℂ := G2 j1 j y1' * B i1 j1 y1 * G1 i i1 y
    have hM_indep : ∀ (i2 : ι) (j2 : κ) (y2 : Fin 5 → ℂ), y2 ∈ V i2 → AtlasSame O1 phi1 (i, y) (i2, y2) →
        AtlasInChart O2 (f (i2, y2)) j2 →
        M = G2 j2 j (atlasCoord phi2 (f (i2, y2)) j2) * B i2 j2 y2 * G1 i i2 y := by
      intro i2 j2 y2 hy2V hSame2 hj2In
      have h12 : AtlasSame O1 phi1 (i1, y1) (i2, y2) := d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 hSame1) hSame2
      have hG1coc : G1 i1 i2 y1 * G1 i i1 y = G1 i i2 y := by
        have h1 := hBun1.2.2 i i1 i2 y hSame1.1 (by rw [hSame1.2]; exact h12.1)
        rwa [hSame1.2] at h1
      have hG2coc : G2 j2 j (atlasCoord phi2 (f (i2, y2)) j2) * G2 j1 j2 y1' = G2 j1 j y1' := by
        have hf12 := hfMap.1 (i1, y1) (i2, y2) hy1V hy2V h12
        have h1 := d78_atlasInChart_of_same hAt2 (d78_atlasSame_symm hAt2 hf12) hj2In
        have hov1 := d78_atlasCoord_overlap hAt2 hj1In h1.1
        have hov2 := d78_atlasCoord_overlap hAt2 h1.1 hjInO2.1
        have hcoc := hBun2.2.2 j1 j2 j y1' hov1.1 (by rw [hov1.2]; exact hov2.1)
        rwa [hov1.2, h1.2] at hcoc
      have hBt := hBtrans i1 i2 j1 j2 y1 y2 hy1V hy2V h12 hj1In hj2In
      calc M = G2 j1 j y1' * B i1 j1 y1 * G1 i i1 y := rfl
        _ = (G2 j2 j (atlasCoord phi2 (f (i2, y2)) j2) * G2 j1 j2 y1') * B i1 j1 y1 * G1 i i1 y := by rw [← hG2coc]
        _ = G2 j2 j (atlasCoord phi2 (f (i2, y2)) j2) * (G2 j1 j2 y1' * B i1 j1 y1) * G1 i i1 y := by simp only [Matrix.mul_assoc]
        _ = G2 j2 j (atlasCoord phi2 (f (i2, y2)) j2) * (B i2 j2 y2 * G1 i1 i2 y1) * G1 i i1 y := by rw [← hBt]
        _ = G2 j2 j (atlasCoord phi2 (f (i2, y2)) j2) * B i2 j2 y2 * (G1 i1 i2 y1 * G1 i i1 y) := by simp only [Matrix.mul_assoc]
        _ = G2 j2 j (atlasCoord phi2 (f (i2, y2)) j2) * B i2 j2 y2 * G1 i i2 y := by rw [hG1coc]
    -- Compute `M *ᵥ Tcal1 i y` and `M *ᵥ Y1 i y` through `i → i_c → i1 → j1 → j_c → j`!
    have hA_y1 := hAprop.2.2.1 y1 hy1A
    have hAray_eq : A.ray y1 = y1' := hA_y1.2.2.2.1
    have hAu_ne : A.unit y1 ≠ 0 := hAprop.1.2.2.2.2.1 y1 hy1A
    have hcoc1 := hAt1.2.2.2.2.2.2.1 i i1 i_c y hSame1.1 (by rw [hSame1.2]; exact hi_cIn)
    have hO1_ic : y ∈ C1.O i i_c := by
      rw [hC1O]; exact ⟨⟨hcoc1.1, hy.1⟩, by show phi1 i i_c y ∈ C1.U i_c; rw [← hcoc1.2, hSame1.2]; exact hi_cU⟩
    have hC1_i_ic := hC1Over i i_c y hO1_ic
    have hG1_ic_i1_inv : G1 i_c i1 (phi1 i1 i_c y1) * G1 i1 i_c y1 = 1 := by
      have h1 := hBun1.2.2 i1 i_c i1 y1 hi_cIn (hAt1.2.2.2.2.1 i1 i_c hi_cIn)
      rw [hBun1.2.1 i1 y1 ((hAt1.2.1 i1 i_c).2 hi_cIn)] at h1; exact h1
    have hG1_step : G1 i i1 y = G1 i_c i1 (phi1 i1 i_c y1) * G1 i i_c y := by
      have h1 := hBun1.2.2 i i_c i1 y hcoc1.1 (by rw [← hcoc1.2, hSame1.2]; exact hAt1.2.2.2.2.1 i1 i_c hi_cIn)
      rw [← hcoc1.2, hSame1.2] at h1; exact h1.symm
    have hc1_ne1 : c1 i1 i_c y1 ≠ 0 := d78_atlas_c_ne_zero hAt1 hCon1.1 hi_cIn
    have hc1_ne2 : c1 i i1 y ≠ 0 := d78_atlas_c_ne_zero hAt1 hCon1.1 hSame1.1
    have hc1_coc : c1 i1 i_c y1 * c1 i i1 y = c1 i i_c y := by
      have h1 := hCon1.1.2.2 i i1 i_c y hSame1.1 (by rw [hSame1.2]; exact hi_cIn)
      rwa [hSame1.2] at h1
    have hG1_ic_T : (G1 i_c i1 (phi1 i1 i_c y1)).mulVec (Tcal1 i_c (phi1 i1 i_c y1)) = c1 i1 i_c y1 • T1s i1 y1 := by
      have h1 := congrArg (G1 i_c i1 (phi1 i1 i_c y1)).mulVec hG1_T1s
      rw [Matrix.mulVec_mulVec, hG1_ic_i1_inv, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      have h2 := congrArg (c1 i1 i_c y1 • ·) h1
      rw [smul_smul, mul_inv_cancel₀ hc1_ne1, one_smul] at h2
      exact h2.symm
    have hG1_ic_Y : (G1 i_c i1 (phi1 i1 i_c y1)).mulVec (Y1 i_c (phi1 i1 i_c y1)) =
        Y1 i1 y1 + (-(s1 * c1 i1 i_c y1)) • T1s i1 y1 := by
      have h1 := congrArg (G1 i_c i1 (phi1 i1 i_c y1)).mulVec hG1_Y1s
      rw [Matrix.mulVec_mulVec, hG1_ic_i1_inv, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hG1_ic_T, smul_smul] at h1
      ext k
      have h1k := congrFun h1 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1k ⊢
      linear_combination -h1k
    have hG1_T_final : (G1 i i1 y).mulVec (Tcal1 i y) = (c1 i i1 y)⁻¹ • T1s i1 y1 := by
      rw [hG1_step, ← Matrix.mulVec_mulVec, hC1_i_ic.1, ← hcoc1.2, hSame1.2, Matrix.mulVec_smul, hG1_ic_T, smul_smul]
      congr 1; rw [← hc1_coc]; field_simp [hc1_ne1, hc1_ne2]
    have hG1_Y_final : (G1 i i1 y).mulVec (Y1 i y) =
        Y1 i1 y1 + (-(s1 * c1 i1 i_c y1) + C1.a i i_c y * c1 i1 i_c y1) • T1s i1 y1 := by
      rw [hG1_step, ← Matrix.mulVec_mulVec, hC1_i_ic.2, ← hcoc1.2, hSame1.2, Matrix.mulVec_add, Matrix.mulVec_smul,
        hG1_ic_Y, hG1_ic_T, smul_smul, add_assoc, ← add_smul]
    -- Now map across `B i1 j1 y1` and `G2 j1 j y1'` via `j_c`!
    have hov2_1 := d78_atlasCoord_overlap hAt2 hj1In hj_cIn
    have hov2_2 := d78_atlasCoord_overlap hAt2 hj_cIn hjInO2.1
    have hO2_jc : atlasCoord phi2 (f (i1, y1)) j_c ∈ C2.O j_c j := by
      rw [hC2O]; exact ⟨⟨hov2_2.1, hj_cU⟩, by show phi2 j_c j _ ∈ C2.U j; rw [hov2_2.2, hjInO2.2]; exact hy'C2U⟩
    have hC2_jc_j := hC2Over j_c j _ hO2_jc
    have hG2_step : G2 j1 j y1' = G2 j_c j (atlasCoord phi2 (f (i1, y1)) j_c) * G2 j1 j_c y1' := by
      have h1 := hBun2.2.2 j1 j_c j y1' hov2_1.1 (by rw [hov2_1.2]; exact hov2_2.1)
      rw [hov2_1.2] at h1; exact h1.symm
    have hc2_ne1 : c2 j1 j_c y1' ≠ 0 := d78_atlas_c_ne_zero hAt2 hCon2.1 hov2_1.1
    have hc2_ne2 : c2 j_c j (atlasCoord phi2 (f (i1, y1)) j_c) ≠ 0 := d78_atlas_c_ne_zero hAt2 hCon2.1 hov2_2.1
    have hc2_coc : c2 j_c j (atlasCoord phi2 (f (i1, y1)) j_c) * c2 j1 j_c y1' = c2 j1 j y1' := by
      have h1 := hCon2.1.2.2 j1 j_c j y1' hov2_1.1 (by rw [hov2_1.2]; exact hov2_2.1)
      rwa [hov2_1.2] at h1
    have hc2_ne : c2 j1 j y1' ≠ 0 := by rw [← hc2_coc]; exact mul_ne_zero hc2_ne2 hc2_ne1
    have hG2_T_final : (G2 j1 j y1').mulVec (T2s j1 y1') = (c2 j1 j y1')⁻¹ • Tcal2 j y' := by
      rw [hG2_step, ← Matrix.mulVec_mulVec, hG2_T2s, Matrix.mulVec_smul, hC2_jc_j.1, hov2_2.2, hjInO2.2, smul_smul]
      congr 1; rw [← hc2_coc, mul_inv, mul_comm]
    have hG2_Y_final : (G2 j1 j y1').mulVec (Y2 j1 y1') =
        Y2 j y' + (C2.a j_c j (atlasCoord phi2 (f (i1, y1)) j_c) + s2 * (c2 j_c j (atlasCoord phi2 (f (i1, y1)) j_c))⁻¹) • Tcal2 j y' := by
      rw [hG2_step, ← Matrix.mulVec_mulVec, hG2_Y2s, Matrix.mulVec_add, Matrix.mulVec_smul, hC2_jc_j.2, hC2_jc_j.1,
        hov2_2.2, hjInO2.2, smul_smul, add_assoc, ← add_smul]
    let uVal : ℂ := c2 j1 j y1' * A.unit y1 * c1 i i1 y
    have huVal_ne : uVal ≠ 0 := mul_ne_zero (mul_ne_zero hc2_ne hAu_ne) hc1_ne2
    have hBT1s : (B i1 j1 y1).mulVec (T1s i1 y1) = (A.unit y1)⁻¹ • T2s j1 y1' := by
      have h1 := hA_y1.2.2.2.2.2.2.2.2.1; rwa [hAray_eq] at h1
    have hBY1s : (B i1 j1 y1).mulVec (Y1 i1 y1) = Y2 j1 y1' + A.shift y1 • T2s j1 y1' := by
      have h1 := hA_y1.2.2.2.2.2.2.2.2.2; rwa [hAray_eq] at h1
    have hM_T : M.mulVec (Tcal1 i y) = uVal⁻¹ • Tcal2 j y' := by
      simp only [M]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG1_T_final, Matrix.mulVec_smul, hBT1s,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hG2_T_final, smul_smul, smul_smul]
      congr 1; simp only [uVal]; field_simp [hc1_ne2, hc2_ne, hAu_ne]
    let a1_eff : ℂ := -(s1 * c1 i1 i_c y1) + C1.a i i_c y * c1 i1 i_c y1
    let a2_eff : ℂ := C2.a j_c j (atlasCoord phi2 (f (i1, y1)) j_c) + s2 * (c2 j_c j (atlasCoord phi2 (f (i1, y1)) j_c))⁻¹
    let sVal : ℂ := a2_eff + (A.shift y1 + a1_eff * (A.unit y1)⁻¹) * (c2 j1 j y1')⁻¹
    have hM_Y : M.mulVec (Y1 i y) = Y2 j y' + sVal • Tcal2 j y' := by
      simp only [M]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG1_Y_final, Matrix.mulVec_add, Matrix.mulVec_smul,
        hBY1s, hBT1s, smul_smul, add_assoc, ← add_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hG2_Y_final,
        hG2_T_final, smul_smul, add_assoc, ← add_smul]
    -- Compute the contact pullback `alpha2 j y' (fderiv (atlasCoord phi2 (fAff (i, ·)) j) y w) = uVal * alpha1 i y w`!
    have hConEq : ∀ w : Fin 5 → ℂ,
        alpha2 j y' (fderiv ℂ (fun z => atlasCoord phi2 (fAff (i, z)) j) y w) = uVal * alpha1 i y w := by
      intro w
      have hphi1D : DifferentiableAt ℂ (phi1 i i1) y :=
        ((hAt1.2.2.2.1 i i1 _ hSame1.1).differentiableAt ((hAt1.2.1 i i1).1.mem_nhds hSame1.1))
      have hArayD : DifferentiableAt ℂ A.ray y1 := (hAprop.1.1 y1 hy1A).differentiableAt
      have hphi2D : DifferentiableAt ℂ (phi2 j1 j) y1' :=
        ((hAt2.2.2.2.1 j1 j _ (d78_atlasCoord_overlap hAt2 hj1In hjInO2.1).1).differentiableAt
          ((hAt2.2.1 j1 j).1.mem_nhds (d78_atlasCoord_overlap hAt2 hj1In hjInO2.1).1))
      have hphi1_eq : phi1 i i1 y = y1 := hSame1.2
      have hT1 : Tendsto (phi1 i i1) (𝓝 y) (𝓝 y1) := by rw [← hphi1_eq]; exact hphi1D.continuousAt.tendsto
      have hT2 : Tendsto (fun z => A.ray (phi1 i i1 z)) (𝓝 y) (𝓝 (A.ray y1)) := hArayD.continuousAt.tendsto.comp hT1
      have hCompEv : (fun z => atlasCoord phi2 (fAff (i, z)) j) =ᶠ[𝓝 y] fun z => phi2 j1 j (A.ray (phi1 i i1 z)) := by
        filter_upwards [(hVsrc_open i).mem_nhds hy, (hAt1.2.1 i i1).1.mem_nhds hSame1.1,
          hT1.eventually (A.ray.open_source.mem_nhds hy1A),
          hT2.eventually ((hAt2.2.1 j1 j).1.mem_nhds (by rw [hAray_eq]; exact (d78_atlasCoord_overlap hAt2 hj1In hjInO2.1).1))]
          with z hzV hzO1 hzA hzO2
        have hAz := hAprop.2.2.1 (phi1 i i1 z) hzA
        have hfS := (hfAff_prop i z hzV).2 i1 (phi1 i i1 z) hAz.1 ⟨hzO1, rfl⟩
        have hjInZ := (hAt2.2.2.2.2.2.2.1 (f (i1, phi1 i i1 z)).1 j1 j (f (i1, phi1 i i1 z)).2 hAz.2.2.1
          (by change atlasCoord phi2 (f (i1, phi1 i i1 z)) j1 ∈ O2 j1 j; rw [← hAz.2.2.2.1]; exact hzO2))
        have hback := d78_atlasInChart_of_same hAt2 (d78_atlasSame_symm hAt2 hfS) hjInZ.1
        rw [hback.2]; change atlasCoord phi2 (f (i1, phi1 i i1 z)) j = phi2 j1 j (A.ray (phi1 i i1 z))
        rw [hAz.2.2.2.1]; exact hjInZ.2.symm
      have hfd1 : HasFDerivAt (fun z => phi2 j1 j (A.ray (phi1 i i1 z)))
          ((fderiv ℂ (phi2 j1 j) y1').comp ((fderiv ℂ A.ray y1).comp (fderiv ℂ (phi1 i i1) y))) y := by
        have h1 : HasFDerivAt A.ray (fderiv ℂ A.ray y1) (phi1 i i1 y) := by rw [hphi1_eq]; exact hArayD.hasFDerivAt
        have h2 : HasFDerivAt (phi2 j1 j) (fderiv ℂ (phi2 j1 j) y1') (A.ray (phi1 i i1 y)) := by
          rw [hphi1_eq, hAray_eq]; exact hphi2D.hasFDerivAt
        exact h2.comp y (h1.comp y hphi1D.hasFDerivAt)
      have hfd := (hfd1.congr_of_eventuallyEq hCompEv).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hy'eq : y' = phi2 j1 j y1' := by rw [← hjInO2.2]; exact (d78_atlasCoord_overlap hAt2 hj1In hjInO2.1).2.symm
      rw [hy'eq, hCon2.2.2.2.2 j1 j y1' (d78_atlasCoord_overlap hAt2 hj1In hjInO2.1).1, ← hAray_eq,
        hAprop.1.2.2.2.2.2 y1 hy1A, hAray_eq]
      have hCon1' : alpha1 i1 y1 (fderiv ℂ (phi1 i i1) y w) = c1 i i1 y * alpha1 i y w := by
        rw [← hphi1_eq]; exact hCon1.2.2.2.2 i i1 y hSame1.1 w
      rw [hCon1']; simp only [uVal]; ring
    exact ⟨M, uVal, sVal, huVal_ne, hM_indep, hM_T, hM_Y, hConEq⟩
  -- Define `unitAff`, `shiftAff`, `hAff`
  let unitAff : ι → κ → (Fin 5 → ℂ) → ℂ := fun i j y =>
    if h : y ∈ Vsrc i ∧ AtlasInChart C2.O (fAff (i, y)) j then
      Classical.choose (Classical.choose_spec (hM_exists i j y h.1 h.2))
    else 1
  let shiftAff : ι → κ → (Fin 5 → ℂ) → ℂ := fun i j y =>
    if h : y ∈ Vsrc i ∧ AtlasInChart C2.O (fAff (i, y)) j then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hM_exists i j y h.1 h.2)))
    else 0
  let hAff : CalibratedAffineHom ι κ :=
    { base := psi, Vsrc := Vsrc, Vtgt := Vtgt, f := fAff, fInv := fInvAff, unit := unitAff, shift := shiftAff }
  have hUS_spec : ∀ (i : ι) (j : κ) (y : Fin 5 → ℂ), y ∈ Vsrc i → AtlasInChart C2.O (fAff (i, y)) j →
      let y' := atlasCoord phi2 (fAff (i, y)) j
      ∃ M : Matrix (Fin 6) (Fin 6) ℂ,
        unitAff i j y ≠ 0 ∧
        (∀ (i1 : ι) (j1 : κ) (y1 : Fin 5 → ℂ), y1 ∈ V i1 → AtlasSame O1 phi1 (i, y) (i1, y1) →
          AtlasInChart O2 (f (i1, y1)) j1 →
          M = G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1) * B i1 j1 y1 * G1 i i1 y) ∧
        M.mulVec (Tcal1 i y) = (unitAff i j y)⁻¹ • Tcal2 j y' ∧
        M.mulVec (Y1 i y) = Y2 j y' + shiftAff i j y • Tcal2 j y' ∧
        (∀ w : Fin 5 → ℂ, alpha2 j y' (fderiv ℂ (fun z => atlasCoord phi2 (fAff (i, z)) j) y w) =
          unitAff i j y * alpha1 i y w) := by
    intro i j y hy hij y'
    have hE := hM_exists i j y hy hij
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hE))
    have huEq : unitAff i j y = Classical.choose (Classical.choose_spec hE) := by simp [unitAff, hy, hij]
    have hsEq : shiftAff i j y = Classical.choose (Classical.choose_spec (Classical.choose_spec hE)) := by
      simp [shiftAff, hy, hij]
    rw [huEq, hsEq]
    exact ⟨Classical.choose hE, hsp⟩
  -- Helper: upgrading `AtlasSame O1/O2` to `AtlasSame C1.O/C2.O` when coordinates lie in `C1.U`/`C2.U`
  have hSameC1 : ∀ {p q : ι × (Fin 5 → ℂ)}, p.2 ∈ C1.U p.1 → q.2 ∈ C1.U q.1 →
      AtlasSame O1 phi1 p q → AtlasSame C1.O C1.phi p q := by
    intro p q hp hq hs
    refine ⟨?_, by rw [hC1phi]; exact hs.2⟩
    rw [hC1O]; exact ⟨⟨hs.1, hp⟩, by show phi1 p.1 q.1 p.2 ∈ C1.U q.1; rw [hs.2]; exact hq⟩
  have hSameC2 : ∀ {p q : κ × (Fin 5 → ℂ)}, p.2 ∈ C2.U p.1 → q.2 ∈ C2.U q.1 →
      AtlasSame O2 phi2 p q → AtlasSame C2.O C2.phi p q := by
    intro p q hp hq hs
    refine ⟨?_, by rw [hC2phi]; exact hs.2⟩
    rw [hC2O]; exact ⟨⟨hs.1, hp⟩, by show phi2 p.1 q.1 p.2 ∈ C2.U q.1; rw [hs.2]; exact hq⟩
  have hSameO1 : ∀ {p q : ι × (Fin 5 → ℂ)}, AtlasSame C1.O C1.phi p q → AtlasSame O1 phi1 p q := by
    intro p q hs; exact ⟨by rw [hC1O] at hs; exact hs.1.1.1, by rw [← hC1phi]; exact hs.2⟩
  have hSameO2 : ∀ {p q : κ × (Fin 5 → ℂ)}, AtlasSame C2.O C2.phi p q → AtlasSame O2 phi2 p q := by
    intro p q hs; exact ⟨by rw [hC2O] at hs; exact hs.1.1.1, by rw [← hC2phi]; exact hs.2⟩
  -- 1. `IsAtlasNbhd` for `Vsrc` and `Vtgt`
  have hVsrc_nb : IsAtlasNbhd C1.U C1.O C1.phi Vsrc {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} := by
    refine ⟨fun i => ⟨hVsrc_open i, hVsrc_sub i⟩, ?_⟩
    rintro p ⟨ab1, ab2, z, rfl⟩
    let i := iP ab1 ab2 z
    let y := atlasCoord phi1 (Q1 0 ab1 ab2 z) i
    have hiO1 : AtlasInChart O1 (Q1 0 ab1 ab2 z) i := hiP ab1 ab2 z
    have hyC1 : y ∈ C1.U i := hC1Sat ab1 ab2 z i hiO1
    have h0In : AtlasInChart O1 (Q1 0 ab1 ab2 z) (Q1 0 ab1 ab2 z).1 := by
      have hU := (hAt1.2.1 _ _).2 hiO1
      show (Q1 0 ab1 ab2 z).2 ∈ O1 (Q1 0 ab1 ab2 z).1 (Q1 0 ab1 ab2 z).1
      rw [(hAt1.2.2.1 _).1]; exact hU
    have h0U : (C1.Q 0 ab1 ab2 z).2 ∈ C1.U (C1.Q 0 ab1 ab2 z).1 := by
      rw [hC1Q0]
      have h1 := hC1Sat ab1 ab2 z (Q1 0 ab1 ab2 z).1 h0In
      have hU := (hAt1.2.1 _ _).2 hiO1
      simpa only [atlasCoord, (hAt1.2.2.1 _).2 _ hU] using h1
    have hyVsrc : y ∈ Vsrc i := ⟨hyC1, ab1, ab2, z,
      by show y ∈ O1 i i; rw [(hAt1.2.2.1 i).1]; exact hC1U_subU1 i hyC1,
      by show phi1 i i y ∈ UlocP ab1 ab2 z; rw [(hAt1.2.2.1 i).2 _ (hC1U_subU1 i hyC1)]; exact hyP ab1 ab2 z⟩
    exact ⟨(i, y), hSameC1 h0U hyC1 (by rw [hC1Q0]; exact ⟨hiO1, rfl⟩), hyVsrc⟩
  have hVtgt_nb : IsAtlasNbhd C2.U C2.O C2.phi Vtgt {q | ∃ ab1 ab2 z, q = C2.Q 0 ab1 ab2 z} := by
    refine ⟨fun j => ⟨hVtgt_open j, fun y' hy' => hy'.1⟩, ?_⟩
    rintro q ⟨a', b', z', rfl⟩
    obtain ⟨a, b, z, p0, hp0Same, hp0V, hfp0Same⟩ :=
      d78_rayComparison_surj_centralSky hOsg hObj1 hObj2 hComp a' b' z'
    obtain ⟨⟨j1, y1'⟩, hj1Same, hy1'V'⟩ := hV'nb.2 (Q2 0 a' b' z') ⟨a', b', z', rfl⟩
    have hy1'C2 : y1' ∈ C2.U j1 := by
      have hy1'Eq : atlasCoord phi2 (Q2 0 a' b' z') j1 = y1' := hj1Same.2
      rw [← hy1'Eq]; exact hC2Sat a' b' z' j1 hj1Same.1
    have h0In2 : AtlasInChart O2 (Q2 0 a' b' z') (Q2 0 a' b' z').1 := by
      have hU := (hAt2.2.1 _ _).2 hj1Same.1
      show (Q2 0 a' b' z').2 ∈ O2 (Q2 0 a' b' z').1 (Q2 0 a' b' z').1
      rw [(hAt2.2.2.1 _).1]; exact hU
    have h0U2 : (C2.Q 0 a' b' z').2 ∈ C2.U (C2.Q 0 a' b' z').1 := by
      rw [hC2Q0]
      have h1 := hC2Sat a' b' z' (Q2 0 a' b' z').1 h0In2
      have hU := (hAt2.2.1 _ _).2 hj1Same.1
      simpa only [atlasCoord, (hAt2.2.2.1 _).2 _ hU] using h1
    have hmap1 : AtlasMapsTo O1 phi1 O2 phi2 V f (Q1 0 a b z) (j1, y1') :=
      ⟨p0, hp0Same, hp0V, d78_atlasSame_trans hAt2 hfp0Same hj1Same⟩
    obtain ⟨q0, hq0Same, hq0V', hfq0Same⟩ := hff' _ _ hmap1
    have hf'Same : AtlasSame O1 phi1 (f' (j1, y1')) (Q1 0 a b z) :=
      d78_atlasSame_trans hAt1 (hf'Map.1 _ _ hy1'V' hq0V' hq0Same) hfq0Same
    obtain ⟨⟨i, y⟩, hiSameC1, hyVsrc⟩ := hVsrc_nb.2 (C1.Q 0 a b z) ⟨a, b, z, rfl⟩
    have hiSameO1 : AtlasSame O1 phi1 (Q1 0 a b z) (i, y) := by
      rw [← hC1Q0]; exact hSameO1 hiSameC1
    have hf'I : AtlasSame O1 phi1 (f' (j1, y1')) (i, y) := d78_atlasSame_trans hAt1 hf'Same hiSameO1
    have hy1'U2 : y1' ∈ U2 j1 := (hV'nb.1 j1).2 hy1'V'
    have hy1'Vtgt : y1' ∈ Vtgt j1 := ⟨hy1'C2, j1, by show y1' ∈ O2 j1 j1; rw [(hAt2.2.2.1 j1).1]; exact hy1'U2,
      by rwa [(hAt2.2.2.1 j1).2 _ hy1'U2], i,
      by rw [(hAt2.2.2.1 j1).2 _ hy1'U2]; exact hf'I.1,
      by rw [(hAt2.2.2.1 j1).2 _ hy1'U2]; show atlasCoord phi1 (f' (j1, y1')) i ∈ Vsrc i; have hEq : atlasCoord phi1 (f' (j1, y1')) i = y := hf'I.2; rw [hEq]; exact hyVsrc⟩
    exact ⟨(j1, y1'), hSameC2 h0U2 hy1'C2 (by rw [hC2Q0]; exact hj1Same), hy1'Vtgt⟩
  -- 2. `IsAtlasMapOn` for `fAff` and `fInvAff`, and mutual inverse `AtlasMapsTo`
  have hfAff_map : IsAtlasMapOn C1.O C1.phi C2.O C2.phi Vsrc fAff := by
    refine ⟨?_, ?_⟩
    · intro p q hp hq hpq
      obtain ⟨i1, j1, y1, A, hSame1, hy1V, _, _, _, _, _, _, _, _⟩ := hVsrc_good p.1 p.2 hp
      have hSameQ : AtlasSame O1 phi1 q (i1, y1) :=
        d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 (hSameO1 hpq)) hSame1
      have h1 := (hfAff_prop p.1 p.2 hp).2 i1 y1 hy1V hSame1
      have h2 := (hfAff_prop q.1 q.2 hq).2 i1 y1 hy1V hSameQ
      exact hSameC2 (hfAff_prop p.1 p.2 hp).1 (hfAff_prop q.1 q.2 hq).1
        (d78_atlasSame_trans hAt2 h1 (d78_atlasSame_symm hAt2 h2))
    · intro ⟨i, y⟩ hy
      let j := (fAff (i, y)).1
      have hjC2 : (fAff (i, y)).2 ∈ C2.U j := (hfAff_prop i y hy).1
      obtain ⟨i1, j1, y1, A, hSame1, hy1V, _, hy1A, hAprop, hj1In, _, _, _, _⟩ := hVsrc_good i y hy
      have hfS0 := (hfAff_prop i y hy).2 i1 y1 hy1V hSame1
      have hjIn0 : AtlasInChart O2 (f (i1, y1)) j ∧ atlasCoord phi2 (f (i1, y1)) j = (fAff (i, y)).2 := by
        have hself : AtlasInChart O2 (fAff (i, y)) j := by
          show (fAff (i, y)).2 ∈ O2 j j; rw [(hAt2.2.2.1 j).1]; exact hC2U_subU2 j hjC2
        have h1 := d78_atlasInChart_of_same hAt2 hfS0 hself
        exact ⟨h1.1, by rw [h1.2]; exact (hAt2.2.2.1 j).2 _ (hC2U_subU2 j hjC2)⟩
      have hov := d78_atlasCoord_overlap hAt2 hj1In hjIn0.1
      have hAray0 : A.ray y1 = atlasCoord phi2 (f (i1, y1)) j1 := (hAprop.2.2.1 y1 hy1A).2.2.2.1
      have hphi1D : DifferentiableAt ℂ (phi1 i i1) y :=
        ((hAt1.2.2.2.1 i i1 _ hSame1.1).differentiableAt ((hAt1.2.1 i i1).1.mem_nhds hSame1.1))
      have hArayD : DifferentiableAt ℂ A.ray y1 := (hAprop.1.1 y1 hy1A).differentiableAt
      have hphi2D : DifferentiableAt ℂ (phi2 j1 j) (A.ray y1) := by
        rw [hAray0]; exact ((hAt2.2.2.2.1 j1 j _ hov.1).differentiableAt ((hAt2.2.1 j1 j).1.mem_nhds hov.1))
      have hphi1_eq : phi1 i i1 y = y1 := hSame1.2
      have hT1 : Tendsto (phi1 i i1) (𝓝 y) (𝓝 y1) := by rw [← hphi1_eq]; exact hphi1D.continuousAt.tendsto
      have hT2 : Tendsto (fun z => A.ray (phi1 i i1 z)) (𝓝 y) (𝓝 (A.ray y1)) := hArayD.continuousAt.tendsto.comp hT1
      have hT3 : Tendsto (fun z => phi2 j1 j (A.ray (phi1 i i1 z))) (𝓝 y) (𝓝 (fAff (i, y)).2) := by
        have h0 : phi2 j1 j (A.ray y1) = (fAff (i, y)).2 := by rw [hAray0, hov.2, hjIn0.2]
        rw [← h0]; exact hphi2D.continuousAt.tendsto.comp hT2
      have hEv : ∀ᶠ z in 𝓝 y, z ∈ Vsrc i ∧ z ∈ O1 i i1 ∧ phi1 i i1 z ∈ A.ray.source ∧
          A.ray (phi1 i i1 z) ∈ O2 j1 j ∧ phi2 j1 j (A.ray (phi1 i i1 z)) ∈ C2.U j := by
        filter_upwards [(hVsrc_open i).mem_nhds hy, (hAt1.2.1 i i1).1.mem_nhds hSame1.1,
          hT1.eventually (A.ray.open_source.mem_nhds hy1A),
          hT2.eventually ((hAt2.2.1 j1 j).1.mem_nhds (by rw [hAray0]; exact hov.1)),
          hT3.eventually ((hAtC2.1 j).mem_nhds hjC2)] with z h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      refine ⟨j, ?_, ?_⟩
      · filter_upwards [hEv] with z ⟨hzV, hzO1, hzA, hzO2, hzC2⟩
        have hAz := hAprop.2.2.1 (phi1 i i1 z) hzA
        have hfSz := (hfAff_prop i z hzV).2 i1 (phi1 i i1 z) hAz.1 ⟨hzO1, rfl⟩
        have hjInZ := hAt2.2.2.2.2.2.2.1 (f (i1, phi1 i i1 z)).1 j1 j (f (i1, phi1 i i1 z)).2 hAz.2.2.1
          (by change atlasCoord phi2 (f (i1, phi1 i i1 z)) j1 ∈ O2 j1 j; rw [← hAz.2.2.2.1]; exact hzO2)
        have hback := d78_atlasInChart_of_same hAt2 (d78_atlasSame_symm hAt2 hfSz) hjInZ.1
        rw [hC2O]
        refine ⟨⟨hback.1, (hfAff_prop i z hzV).1⟩, ?_⟩
        show atlasCoord phi2 (fAff (i, z)) j ∈ C2.U j
        rw [hback.2]; change phi2 (f (i1, phi1 i i1 z)).1 j (f (i1, phi1 i i1 z)).2 ∈ C2.U j
        rw [← hjInZ.2]; change phi2 j1 j (atlasCoord phi2 (f (i1, phi1 i i1 z)) j1) ∈ C2.U j
        rw [← hAz.2.2.2.1]; exact hzC2
      · have hEqEv : (fun z => atlasCoord C2.phi (fAff (i, z)) j) =ᶠ[𝓝 y] fun z => phi2 j1 j (A.ray (phi1 i i1 z)) := by
          filter_upwards [hEv] with z ⟨hzV, hzO1, hzA, hzO2, _⟩
          have hAz := hAprop.2.2.1 (phi1 i i1 z) hzA
          have hfSz := (hfAff_prop i z hzV).2 i1 (phi1 i i1 z) hAz.1 ⟨hzO1, rfl⟩
          have hjInZ := hAt2.2.2.2.2.2.2.1 (f (i1, phi1 i i1 z)).1 j1 j (f (i1, phi1 i i1 z)).2 hAz.2.2.1
            (by change atlasCoord phi2 (f (i1, phi1 i i1 z)) j1 ∈ O2 j1 j; rw [← hAz.2.2.2.1]; exact hzO2)
          have hback := d78_atlasInChart_of_same hAt2 (d78_atlasSame_symm hAt2 hfSz) hjInZ.1
          rw [hC2phi, hback.2]; change atlasCoord phi2 (f (i1, phi1 i i1 z)) j = phi2 j1 j (A.ray (phi1 i i1 z))
          rw [hAz.2.2.2.1]; exact hjInZ.2.symm
        have hCompD : DifferentiableAt ℂ (fun z => phi2 j1 j (A.ray (phi1 i i1 z))) y := by
          have h1 : DifferentiableAt ℂ (fun w => phi2 j1 j (A.ray w)) (phi1 i i1 y) := by
            rw [hphi1_eq]
            simpa only [Function.comp_def] using hphi2D.comp y1 hArayD
          simpa only [Function.comp_def] using h1.comp y hphi1D
        exact hCompD.congr_of_eventuallyEq hEqEv
  have hfInvAff_map : IsAtlasMapOn C2.O C2.phi C1.O C1.phi Vtgt fInvAff := by
    refine ⟨?_, ?_⟩
    · intro p q hp hq hpq
      obtain ⟨j1, hjj1, hV'j1, _, _, _⟩ := hp.2
      have hSameQ : AtlasSame O2 phi2 q (j1, phi2 p.1 j1 p.2) :=
        d78_atlasSame_trans hAt2 (d78_atlasSame_symm hAt2 (hSameO2 hpq)) ⟨hjj1, rfl⟩
      have h1 := (hfInvAff_prop p.1 p.2 hp).2 j1 (phi2 p.1 j1 p.2) hV'j1 ⟨hjj1, rfl⟩
      have h2 := (hfInvAff_prop q.1 q.2 hq).2 j1 (phi2 p.1 j1 p.2) hV'j1 hSameQ
      exact hSameC1 (hVsrc_sub _ (hfInvAff_prop p.1 p.2 hp).1) (hVsrc_sub _ (hfInvAff_prop q.1 q.2 hq).1)
        (d78_atlasSame_trans hAt1 h1 (d78_atlasSame_symm hAt1 h2))
    · intro ⟨j, y'⟩ hy'
      let i := (fInvAff (j, y')).1
      have hiC1 : (fInvAff (j, y')).2 ∈ C1.U i := hVsrc_sub _ (hfInvAff_prop j y' hy').1
      obtain ⟨j1, hjj1, hV'j1, _, _, _⟩ := hy'.2
      have hf'S0 := (hfInvAff_prop j y' hy').2 j1 (phi2 j j1 y') hV'j1 ⟨hjj1, rfl⟩
      have hiIn0 : AtlasInChart O1 (f' (j1, phi2 j j1 y')) i ∧ atlasCoord phi1 (f' (j1, phi2 j j1 y')) i = (fInvAff (j, y')).2 := by
        have hself : AtlasInChart O1 (fInvAff (j, y')) i := by
          show (fInvAff (j, y')).2 ∈ O1 i i; rw [(hAt1.2.2.1 i).1]; exact hC1U_subU1 i hiC1
        have h1 := d78_atlasInChart_of_same hAt1 hf'S0 hself
        exact ⟨h1.1, by rw [h1.2]; exact (hAt1.2.2.1 i).2 _ (hC1U_subU1 i hiC1)⟩
      have hAtI := d78_atlasHolAt_inChart hAt1 (hf'Map.2 (j1, phi2 j j1 y') hV'j1) hiIn0.1
      have hphi2D : DifferentiableAt ℂ (phi2 j j1) y' :=
        ((hAt2.2.2.2.1 j j1 _ hjj1).differentiableAt ((hAt2.2.1 j j1).1.mem_nhds hjj1))
      have hCompD : DifferentiableAt ℂ (fun w => atlasCoord phi1 (f' (j1, phi2 j j1 w)) i) y' := by
        simpa only [Function.comp_def] using hAtI.2.comp y' hphi2D
      have hEv : ∀ᶠ w in 𝓝 y', w ∈ Vtgt j ∧ w ∈ O2 j j1 ∧ phi2 j j1 w ∈ V' j1 ∧
          AtlasInChart O1 (f' (j1, phi2 j j1 w)) i ∧ atlasCoord phi1 (f' (j1, phi2 j j1 w)) i ∈ C1.U i := by
        filter_upwards [(hVtgt_open j).mem_nhds hy', (hAt2.2.1 j j1).1.mem_nhds hjj1,
          hphi2D.continuousAt.tendsto.eventually ((hV'nb.1 j1).1.mem_nhds hV'j1),
          hphi2D.continuousAt.tendsto.eventually hAtI.1,
          hCompD.continuousAt.tendsto.eventually ((hAtC1.1 i).mem_nhds (by rw [hiIn0.2]; exact hiC1))] with w h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      refine ⟨i, ?_, ?_⟩
      · filter_upwards [hEv] with w ⟨hwV, hwO2, hwV', hwI, hwC1⟩
        have hf'Sw := (hfInvAff_prop j w hwV).2 j1 (phi2 j j1 w) hwV' ⟨hwO2, rfl⟩
        have hback := d78_atlasInChart_of_same hAt1 (d78_atlasSame_symm hAt1 hf'Sw) hwI
        rw [hC1O]
        exact ⟨⟨hback.1, hVsrc_sub _ (hfInvAff_prop j w hwV).1⟩, by show atlasCoord phi1 (fInvAff (j, w)) i ∈ C1.U i; rw [hback.2]; exact hwC1⟩
      · have hEqEv : (fun w => atlasCoord C1.phi (fInvAff (j, w)) i) =ᶠ[𝓝 y'] fun w => atlasCoord phi1 (f' (j1, phi2 j j1 w)) i := by
          filter_upwards [hEv] with w ⟨hwV, hwO2, hwV', hwI, _⟩
          have hf'Sw := (hfInvAff_prop j w hwV).2 j1 (phi2 j j1 w) hwV' ⟨hwO2, rfl⟩
          have hback := d78_atlasInChart_of_same hAt1 (d78_atlasSame_symm hAt1 hf'Sw) hwI
          rw [hC1phi, hback.2]
        exact hCompD.congr_of_eventuallyEq hEqEv
  have hff'_aff : ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi Vsrc fAff p q →
      AtlasMapsTo C2.O C2.phi C1.O C1.phi Vtgt fInvAff q p := by
    rintro p q ⟨⟨i, y⟩, hpSame, hyVsrc, hfqSame⟩
    obtain ⟨i1, j1, y1, A, hSame1, hy1V, _, _, _, hj1In, hy1'V', _, _, _⟩ := hVsrc_good i y hyVsrc
    let q0 := fAff (i, y)
    have hq0C2 : q0.2 ∈ C2.U q0.1 := (hfAff_prop i y hyVsrc).1
    have hq0SameF : AtlasSame O2 phi2 q0 (f (i1, y1)) := (hfAff_prop i y hyVsrc).2 i1 y1 hy1V hSame1
    have hq0j1 := d78_atlasInChart_of_same hAt2 (d78_atlasSame_symm hAt2 hq0SameF) hj1In
    have hmapF : AtlasMapsTo O1 phi1 O2 phi2 V f (i, y) (j1, atlasCoord phi2 (f (i1, y1)) j1) :=
      ⟨(i1, y1), hSame1, hy1V, ⟨hj1In, rfl⟩⟩
    obtain ⟨r0, hr0Same, hr0V', hfr0Same⟩ := hff' _ _ hmapF
    have hf'SameI : AtlasSame O1 phi1 (f' (j1, phi2 q0.1 j1 q0.2)) (i, y) := by
      have hEq : phi2 q0.1 j1 q0.2 = atlasCoord phi2 (f (i1, y1)) j1 := hq0j1.2
      rw [hEq]
      exact d78_atlasSame_trans hAt1 (hf'Map.1 _ _ hy1'V' hr0V' hr0Same) hfr0Same
    have hq0Vtgt : q0.2 ∈ Vtgt q0.1 := ⟨hq0C2, j1, hq0j1.1, by change atlasCoord phi2 q0 j1 ∈ V' j1; rw [hq0j1.2]; exact hy1'V',
      i, hf'SameI.1, by show atlasCoord phi1 (f' (j1, phi2 q0.1 j1 q0.2)) i ∈ Vsrc i; have hEq : atlasCoord phi1 (f' (j1, phi2 q0.1 j1 q0.2)) i = y := hf'SameI.2; rw [hEq]; exact hyVsrc⟩
    have hfInvSame : AtlasSame O1 phi1 (fInvAff q0) (i, y) :=
      d78_atlasSame_trans hAt1 ((hfInvAff_prop q0.1 q0.2 hq0Vtgt).2 j1 (phi2 q0.1 j1 q0.2)
        (by change atlasCoord phi2 q0 j1 ∈ V' j1; rw [hq0j1.2]; exact hy1'V') ⟨hq0j1.1, rfl⟩) hf'SameI
    have hpC1 : p.2 ∈ C1.U p.1 := (hAtC1.2.1 p.1 i).2 hpSame.1
    refine ⟨q0, d78_atlasSame_symm hAtC2 hfqSame, hq0Vtgt,
      d78_atlasSame_trans hAtC1 (hSameC1 (hVsrc_sub _ (hfInvAff_prop q0.1 q0.2 hq0Vtgt).1) (hVsrc_sub i hyVsrc) hfInvSame)
        (d78_atlasSame_symm hAtC1 hpSame)⟩
  have hf'f_aff : ∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi Vtgt fInvAff q p →
      AtlasMapsTo C1.O C1.phi C2.O C2.phi Vsrc fAff p q := by
    rintro p q ⟨⟨j, y'⟩, hqSame, hy'Vtgt, hfpSame⟩
    obtain ⟨j1, hjj1, hV'j1, i, hiIn, hiVsrc⟩ := hy'Vtgt.2
    let p0 := fInvAff (j, y')
    have hp0Vsrc : p0.2 ∈ Vsrc p0.1 := (hfInvAff_prop j y' hy'Vtgt).1
    have hp0SameF' : AtlasSame O1 phi1 p0 (f' (j1, phi2 j j1 y')) :=
      (hfInvAff_prop j y' hy'Vtgt).2 j1 (phi2 j j1 y') hV'j1 ⟨hjj1, rfl⟩
    have hmapF' : AtlasMapsTo O2 phi2 O1 phi1 V' f' (j, y') p0 :=
      ⟨(j1, phi2 j j1 y'), ⟨hjj1, rfl⟩, hV'j1, d78_atlasSame_symm hAt1 hp0SameF'⟩
    obtain ⟨r0, hr0Same, hr0V, hfr0Same⟩ := hf'f _ _ hmapF'
    have hfAffSame : AtlasSame O2 phi2 (fAff p0) (j, y') :=
      d78_atlasSame_trans hAt2 ((hfAff_prop p0.1 p0.2 hp0Vsrc).2 r0.1 r0.2 hr0V hr0Same) hfr0Same
    exact ⟨p0, d78_atlasSame_symm hAtC1 hfpSame, hp0Vsrc,
      d78_atlasSame_trans hAtC2 (hSameC2 (hfAff_prop p0.1 p0.2 hp0Vsrc).1 hy'Vtgt.1 hfAffSame)
        (d78_atlasSame_symm hAtC2 hqSame)⟩
  -- 3. Differentiability of `unitAff i j` and `shiftAff i j`
  have hDiff_US : ∀ (i : ι) (j : κ),
      DifferentiableOn ℂ (unitAff i j) {y | y ∈ Vsrc i ∧ AtlasInChart C2.O (fAff (i, y)) j} ∧
      DifferentiableOn ℂ (shiftAff i j) {y | y ∈ Vsrc i ∧ AtlasInChart C2.O (fAff (i, y)) j} := by
    intro i j
    let Dom : Set (Fin 5 → ℂ) := {y | y ∈ Vsrc i ∧ AtlasInChart C2.O (fAff (i, y)) j}
    have hDomOpen : IsOpen Dom := by
      rw [isOpen_iff_mem_nhds]
      intro y0 ⟨hy0V, hy0J⟩
      have hAtJ := d78_atlasHolAt_inChart hAtC2 (hfAff_map.2 (i, y0) hy0V) hy0J
      filter_upwards [(hVsrc_open i).mem_nhds hy0V, hAtJ.1] with z hzV hzJ
      exact ⟨hzV, hzJ⟩
    have hAtPt : ∀ y0 ∈ Dom, DifferentiableAt ℂ (unitAff i j) y0 ∧ DifferentiableAt ℂ (shiftAff i j) y0 := by
      intro y0 ⟨hy0V, hy0J⟩
      obtain ⟨i1, j1, y1, A, hSame1, hy1V, _, hy1A, hAprop, hj1In, _, _, _, _⟩ := hVsrc_good i y0 hy0V
      have hfS0 := (hfAff_prop i y0 hy0V).2 i1 y1 hy1V hSame1
      have hjIn0 : AtlasInChart O2 (f (i1, y1)) j :=
        (d78_atlasInChart_of_same hAt2 hfS0 (by rw [hC2O] at hy0J; exact hy0J.1.1)).1
      have hov := d78_atlasCoord_overlap hAt2 hj1In hjIn0
      have hAray0 : A.ray y1 = atlasCoord phi2 (f (i1, y1)) j1 := (hAprop.2.2.1 y1 hy1A).2.2.2.1
      have hphi1D : DifferentiableAt ℂ (phi1 i i1) y0 :=
        ((hAt1.2.2.2.1 i i1 _ hSame1.1).differentiableAt ((hAt1.2.1 i i1).1.mem_nhds hSame1.1))
      have hArayD : DifferentiableAt ℂ A.ray y1 := (hAprop.1.1 y1 hy1A).differentiableAt
      have hphi2D : DifferentiableAt ℂ (phi2 j1 j) (A.ray y1) := by
        rw [hAray0]; exact ((hAt2.2.2.2.1 j1 j _ hov.1).differentiableAt ((hAt2.2.1 j1 j).1.mem_nhds hov.1))
      have hphi1_eq : phi1 i i1 y0 = y1 := hSame1.2
      have hT1 : Tendsto (phi1 i i1) (𝓝 y0) (𝓝 y1) := by rw [← hphi1_eq]; exact hphi1D.continuousAt.tendsto
      have hT2 : Tendsto (fun z => A.ray (phi1 i i1 z)) (𝓝 y0) (𝓝 (A.ray y1)) := hArayD.continuousAt.tendsto.comp hT1
      have hBopen : IsOpen {w | w ∈ V i1 ∧ AtlasInChart O2 (f (i1, w)) j1} := by
        rw [isOpen_iff_mem_nhds]
        intro w ⟨hwV, hwJ1⟩
        have hAt := d78_atlasHolAt_inChart hAt2 (hfMap.2 (i1, w) hwV) hwJ1
        filter_upwards [(hVnb.1 i1).1.mem_nhds hwV, hAt.1] with u hu1 hu2
        exact ⟨hu1, hu2⟩
      have hN_mem : {z | z ∈ Dom ∧ z ∈ O1 i i1 ∧ phi1 i i1 z ∈ A.ray.source ∧ A.ray (phi1 i i1 z) ∈ O2 j1 j} ∈ 𝓝 y0 := by
        filter_upwards [hDomOpen.mem_nhds ⟨hy0V, hy0J⟩, (hAt1.2.1 i i1).1.mem_nhds hSame1.1,
          hT1.eventually (A.ray.open_source.mem_nhds hy1A),
          hT2.eventually ((hAt2.2.1 j1 j).1.mem_nhds (by rw [hAray0]; exact hov.1))] with z h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨N, hNsub, hNopen, hy0N⟩ := _root_.mem_nhds_iff.mp hN_mem
      let g1 : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun z => phi1 i i1 z
      let g2 : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun z => A.ray (g1 z)
      let g3 : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun z => phi2 j1 j (g2 z)
      let Mloc : (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ := fun z => G2 j1 j (g2 z) * B i1 j1 (g1 z) * G1 i i1 z
      have hg1D : DifferentiableOn ℂ g1 N := fun z hz =>
        (hAt1.2.2.2.1 i i1 _ (hNsub hz).2.1).mono fun u hu => (hNsub hu).2.1
      have hg2D : DifferentiableOn ℂ g2 N := fun z hz =>
        DifferentiableAt.comp_differentiableWithinAt z
          (hAprop.1.1 (g1 z) (hNsub hz).2.2.1).differentiableAt (hg1D z hz)
      have hg3D : DifferentiableOn ℂ g3 N := fun z hz =>
        DifferentiableAt.comp_differentiableWithinAt z
          ((hAt2.2.2.2.1 j1 j _ (hNsub hz).2.2.2).differentiableAt ((hAt2.2.1 j1 j).1.mem_nhds (hNsub hz).2.2.2))
          (hg2D z hz)
      have hMlocD : ∀ a b : Fin 6, DifferentiableOn ℂ (fun z => Mloc z a b) N := by
        intro a b
        have hG1D : ∀ p q, DifferentiableOn ℂ (fun z => G1 i i1 z p q) N := fun p q =>
          (hBun1.1 i i1 p q).mono fun z hz => (hNsub hz).2.1
        have hBD : ∀ p q, DifferentiableOn ℂ (fun z => B i1 j1 (g1 z) p q) N := fun p q z hz => by
          have hAz := hAprop.2.2.1 (g1 z) (hNsub hz).2.2.1
          have hBAt : DifferentiableAt ℂ (fun w => B i1 j1 w p q) (g1 z) :=
            (hBdiff i1 j1 p q _ ⟨hAz.1, hAz.2.2.1⟩).differentiableAt (hBopen.mem_nhds ⟨hAz.1, hAz.2.2.1⟩)
          exact hBAt.comp_differentiableWithinAt z (hg1D z hz)
        have hG2D : ∀ p q, DifferentiableOn ℂ (fun z => G2 j1 j (g2 z) p q) N := fun p q z hz => by
          have hG2At : DifferentiableAt ℂ (fun w => G2 j1 j w p q) (g2 z) :=
            (hBun2.1 j1 j p q _ (hNsub hz).2.2.2).differentiableAt ((hAt2.2.1 j1 j).1.mem_nhds (hNsub hz).2.2.2)
          exact hG2At.comp_differentiableWithinAt z (hg2D z hz)
        have hEq : (fun z => Mloc z a b) = fun z => ∑ r : Fin 6, (∑ q : Fin 6, G2 j1 j (g2 z) a q * B i1 j1 (g1 z) q r) * G1 i i1 z r b := by
          funext z; simp [Mloc, Matrix.mul_apply]
        rw [hEq]
        exact DifferentiableOn.fun_sum fun r _ =>
          (DifferentiableOn.fun_sum fun q _ => (hG2D a q).mul (hBD q r)).mul (hG1D r b)
      have hMulVecD : ∀ (v : (Fin 5 → ℂ) → (Fin 6 → ℂ)), DifferentiableOn ℂ v N →
          DifferentiableOn ℂ (fun z => (Mloc z).mulVec (v z)) N := by
        intro v hv
        rw [differentiableOn_pi]
        intro a
        have hEq : (fun z => (Mloc z).mulVec (v z) a) = fun z => ∑ b : Fin 6, Mloc z a b * v z b := by
          funext z; simp [Matrix.mulVec, dotProduct]
        rw [hEq]
        exact DifferentiableOn.fun_sum fun b _ => (hMlocD a b).mul ((differentiableOn_pi.mp hv) b)
      have hg3Eq : ∀ z ∈ N, g3 z = atlasCoord phi2 (fAff (i, z)) j ∧ g3 z ∈ V2 j := by
        intro z hz
        have hAz := hAprop.2.2.1 (g1 z) (hNsub hz).2.2.1
        have hfSz := (hfAff_prop i z (hNsub hz).1.1).2 i1 (g1 z) hAz.1 ⟨(hNsub hz).2.1, rfl⟩
        have hjInZ := hAt2.2.2.2.2.2.2.1 (f (i1, g1 z)).1 j1 j (f (i1, g1 z)).2 hAz.2.2.1
          (by change atlasCoord phi2 (f (i1, g1 z)) j1 ∈ O2 j1 j; rw [← hAz.2.2.2.1]; exact (hNsub hz).2.2.2)
        have hback := d78_atlasInChart_of_same hAt2 (d78_atlasSame_symm hAt2 hfSz) hjInZ.1
        have hEq : g3 z = atlasCoord phi2 (fAff (i, z)) j := by
          rw [hback.2]; change phi2 j1 j (A.ray (g1 z)) = atlasCoord phi2 (f (i1, g1 z)) j
          rw [hAz.2.2.2.1]; exact hjInZ.2
        have hC2m : atlasCoord phi2 (fAff (i, z)) j ∈ C2.U j := by
          have hJ := (hNsub hz).1.2; rw [hC2O] at hJ; exact hJ.2
        exact ⟨hEq, hC2U j (by rwa [hEq])⟩
      have hTcal2D : DifferentiableOn ℂ (fun z => Tcal2 j (g3 z)) N := fun z hz => by
        have hAt : DifferentiableAt ℂ (Tcal2 j) (g3 z) :=
          (hTcal2_diff j _ (hg3Eq z hz).2).differentiableAt ((hV2nb.1 j).1.mem_nhds (hg3Eq z hz).2)
        exact hAt.comp_differentiableWithinAt z (hg3D z hz)
      have hY2D : DifferentiableOn ℂ (fun z => Y2 j (g3 z)) N := fun z hz => by
        have hAt : DifferentiableAt ℂ (Y2 j) (g3 z) :=
          ((hAff2.1 j).1 _ ((hV2nb.1 j).2 (hg3Eq z hz).2)).differentiableAt ((hAt2.1 j).mem_nhds ((hV2nb.1 j).2 (hg3Eq z hz).2))
        exact hAt.comp_differentiableWithinAt z (hg3D z hz)
      have hTcal1D : DifferentiableOn ℂ (Tcal1 i) N :=
        (hTcal1_diff i).mono fun z hz => hC1U i (hVsrc_sub i (hNsub hz).1.1)
      have hY1D : DifferentiableOn ℂ (Y1 i) N :=
        (hAff1.1 i).1.mono fun z hz => hC1U_subU1 i (hVsrc_sub i (hNsub hz).1.1)
      have hTcal2Nz : ∀ z ∈ N, Tcal2 j (g3 z) ≠ 0 := fun z hz => hTcal2_ne j _ (hg3Eq z hz).2
      have hEqU : ∀ z ∈ N, (Mloc z).mulVec (Tcal1 i z) = (unitAff i j z)⁻¹ • Tcal2 j (g3 z) := by
        intro z hz
        obtain ⟨M, _, hMind, hMT, _, _⟩ := hUS_spec i j z (hNsub hz).1.1 (hNsub hz).1.2
        have hAz := hAprop.2.2.1 (g1 z) (hNsub hz).2.2.1
        have hMeq : M = Mloc z := by
          have h1 := hMind i1 j1 (g1 z) hAz.1 ⟨(hNsub hz).2.1, rfl⟩ hAz.2.2.1
          rwa [← hAz.2.2.2.1] at h1
        rw [← hMeq, (hg3Eq z hz).1]; exact hMT
      have hEqS : ∀ z ∈ N, (Mloc z).mulVec (Y1 i z) - Y2 j (g3 z) = shiftAff i j z • Tcal2 j (g3 z) := by
        intro z hz
        obtain ⟨M, _, hMind, _, hMY, _⟩ := hUS_spec i j z (hNsub hz).1.1 (hNsub hz).1.2
        have hAz := hAprop.2.2.1 (g1 z) (hNsub hz).2.2.1
        have hMeq : M = Mloc z := by
          have h1 := hMind i1 j1 (g1 z) hAz.1 ⟨(hNsub hz).2.1, rfl⟩ hAz.2.2.1
          rwa [← hAz.2.2.2.1] at h1
        rw [← hMeq, (hg3Eq z hz).1, hMY]; abel
      have huInvD : DifferentiableAt ℂ (fun z => (unitAff i j z)⁻¹) y0 :=
        (d78_vec_ratio_diff hNopen (hMulVecD _ hTcal1D) hTcal2D hTcal2Nz hEqU y0 hy0N).differentiableAt (hNopen.mem_nhds hy0N)
      have huNz0 : unitAff i j y0 ≠ 0 := (hUS_spec i j y0 hy0V hy0J).choose_spec.1
      have huD : DifferentiableAt ℂ (unitAff i j) y0 := by
        have heq : (fun z => ((unitAff i j z)⁻¹)⁻¹) = unitAff i j := funext fun z => inv_inv _
        rw [← heq]; exact huInvD.fun_inv (inv_ne_zero huNz0)
      have hsD : DifferentiableAt ℂ (shiftAff i j) y0 :=
        (d78_vec_ratio_diff hNopen ((hMulVecD _ hY1D).sub hY2D) hTcal2D hTcal2Nz hEqS y0 hy0N).differentiableAt (hNopen.mem_nhds hy0N)
      exact ⟨huD, hsD⟩
    exact ⟨fun y0 hy0 => (hAtPt y0 hy0).1.differentiableWithinAt, fun y0 hy0 => (hAtPt y0 hy0).2.differentiableWithinAt⟩
  -- 4. Cocycle laws for `unitAff` and `shiftAff`
  have hCoc_US : ∀ (i i2 : ι) (j j2 : κ) (y y2 : Fin 5 → ℂ),
      y ∈ Vsrc i → y2 ∈ Vsrc i2 →
      AtlasSame C1.O C1.phi (i, y) (i2, y2) →
      AtlasInChart C2.O (fAff (i, y)) j → AtlasInChart C2.O (fAff (i2, y2)) j2 →
      let y' := atlasCoord C2.phi (fAff (i, y)) j
      unitAff i2 j2 y2 * C1.c i i2 y = C2.c j j2 y' * unitAff i j y ∧
      (unitAff i2 j2 y2)⁻¹ * C1.a i i2 y + shiftAff i2 j2 y2 =
        (C2.c j j2 y')⁻¹ * shiftAff i j y + C2.a j j2 y' := by
    intro i i2 j j2 y y2 hy hy2 hSameC12 hj1 hj2 y'
    obtain ⟨M1, hu1Nz, hM1ind, hM1T, hM1Y, _⟩ := hUS_spec i j y hy hj1
    obtain ⟨M2, hu2Nz, hM2ind, hM2T, hM2Y, _⟩ := hUS_spec i2 j2 y2 hy2 hj2
    obtain ⟨i1, j1, y1, _, hSame1, hy1V, _, _, _, hj1In, _, _, _, _⟩ := hVsrc_good i y hy
    have hSame12O := hSameO1 hSameC12
    have hSame2 : AtlasSame O1 phi1 (i2, y2) (i1, y1) :=
      d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 hSame12O) hSame1
    have hM1_eq : M1 = G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1) * B i1 j1 y1 * G1 i i1 y :=
      hM1ind i1 j1 y1 hy1V hSame1 hj1In
    have hM2_eq : M2 = G2 j1 j2 (atlasCoord phi2 (f (i1, y1)) j1) * B i1 j1 y1 * G1 i2 i1 y2 :=
      hM2ind i1 j1 y1 hy1V hSame2 hj1In
    have hO1_ii2 : y ∈ C1.O i i2 := hSameC12.1
    have hy2_eq : y2 = phi1 i i2 y := hSame12O.2.symm
    have hG1coc : G1 i2 i1 y2 * G1 i i2 y = G1 i i1 y := by
      have h1 := hBun1.2.2 i i2 i1 y hSame12O.1 (by rw [← hy2_eq]; exact hSame2.1)
      rwa [← hy2_eq] at h1
    have hfSame := hfAff_map.1 (i, y) (i2, y2) hy hy2 hSameC12
    have hO2_jj2 : y' ∈ C2.O j j2 ∧ phi2 j j2 y' = atlasCoord phi2 (fAff (i2, y2)) j2 := by
      have hj2' := d78_atlasInChart_of_same hAtC2 (d78_atlasSame_symm hAtC2 hfSame) hj2
      have hov := d78_atlasCoord_overlap hAtC2 hj1 hj2'.1
      exact ⟨hov.1, by rw [← hC2phi]; exact hov.2.trans hj2'.2⟩
    have hy'_eq : atlasCoord phi2 (fAff (i, y)) j = y' := by simp only [y', hC2phi]
    have hG2coc : G2 j j2 y' * G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1) = G2 j1 j2 (atlasCoord phi2 (f (i1, y1)) j1) := by
      have hfS := (hfAff_prop i y hy).2 i1 y1 hy1V hSame1
      have hjInF := d78_atlasInChart_of_same hAt2 hfS (by rw [hC2O] at hj1; exact hj1.1.1)
      have hov1 := d78_atlasCoord_overlap hAt2 hj1In hjInF.1
      have h1 := hBun2.2.2 j1 j j2 (atlasCoord phi2 (f (i1, y1)) j1) hov1.1
        (by rw [hov1.2, hjInF.2, hy'_eq]; rw [hC2O] at hO2_jj2; exact hO2_jj2.1.1.1)
      rwa [hov1.2, hjInF.2, hy'_eq] at h1
    have hMcomm : M2 * G1 i i2 y = G2 j j2 y' * M1 := by
      rw [hM1_eq, hM2_eq]
      calc (G2 j1 j2 (atlasCoord phi2 (f (i1, y1)) j1) * B i1 j1 y1 * G1 i2 i1 y2) * G1 i i2 y
          = G2 j1 j2 (atlasCoord phi2 (f (i1, y1)) j1) * B i1 j1 y1 * (G1 i2 i1 y2 * G1 i i2 y) := by simp only [Matrix.mul_assoc]
        _ = (G2 j j2 y' * G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1)) * B i1 j1 y1 * G1 i i1 y := by rw [hG1coc, ← hG2coc]
        _ = G2 j j2 y' * (G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1) * B i1 j1 y1 * G1 i i1 y) := by simp only [Matrix.mul_assoc]
    have hOv1 := hC1Over i i2 y hO1_ii2
    have hOv2 := hC2Over j j2 y' hO2_jj2.1
    rw [← hy2_eq] at hOv1
    rw [hO2_jj2.2] at hOv2
    have hT2nz : Tcal2 j2 (atlasCoord phi2 (fAff (i2, y2)) j2) ≠ 0 :=
      hTcal2_ne j2 _ (hC2U j2 (by rw [hC2O] at hj2; exact hj2.2))
    have hc1nz : c1 i i2 y ≠ 0 := d78_atlas_c_ne_zero hAt1 hCon1.1 hSame12O.1
    have hc2nz : c2 j j2 y' ≠ 0 := d78_atlas_c_ne_zero hAt2 hCon2.1 (by rw [hC2O] at hO2_jj2; exact hO2_jj2.1.1.1)
    have hScalEq : ∀ a b : ℂ, a • Tcal2 j2 (atlasCoord phi2 (fAff (i2, y2)) j2) =
        b • Tcal2 j2 (atlasCoord phi2 (fAff (i2, y2)) j2) → a = b := by
      intro a b hab
      have h0 : (a - b) • Tcal2 j2 (atlasCoord phi2 (fAff (i2, y2)) j2) = 0 := by rw [sub_smul, hab, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hT2nz)
    refine ⟨?_, ?_⟩
    · have hT := congrArg (fun X => X.mulVec (Tcal1 i y)) hMcomm
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hOv1.1, Matrix.mulVec_smul, hM2T, smul_smul,
        hM1T, hy'_eq, Matrix.mulVec_smul, hOv2.1, smul_smul] at hT
      have hEq := hScalEq _ _ hT
      rw [hC1c, hC2c]
      have h1 : (unitAff i2 j2 y2 * c1 i i2 y)⁻¹ = (c2 j j2 y' * unitAff i j y)⁻¹ := by
        rw [mul_inv, mul_inv]; linear_combination hEq
      exact inv_injective h1
    · have hY := congrArg (fun X => X.mulVec (Y1 i y)) hMcomm
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hOv1.2, Matrix.mulVec_add, Matrix.mulVec_smul,
        hM2Y, hM2T, smul_smul, add_assoc, ← add_smul, hM1Y, hy'_eq, Matrix.mulVec_add, Matrix.mulVec_smul,
        hOv2.2, hOv2.1, smul_smul, add_assoc, ← add_smul] at hY
      have hY' := add_left_cancel hY
      have hEq := hScalEq _ _ hY'
      rw [hC2c]; linear_combination hEq
  -- 5. Sky & `tau` preservation via `d78_sky_covered_by_open` + `hPull.2` + `d78_p1p1_vecSec_eq`
  have hSkyTau_aff : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      let a' := (r1 ab1 z.1).1
      let b' := (r2 ab2 z.2).1
      let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
      AtlasMapsTo C1.O C1.phi C2.O C2.phi Vsrc fAff (C1.Q x ab1 ab2 z) (C2.Q (psi x) a' b' z') ∧
      ∀ (i : ι) (j : κ), AtlasInChart C1.O (C1.Q x ab1 ab2 z) i →
        let y := atlasCoord C1.phi (C1.Q x ab1 ab2 z) i
        y ∈ Vsrc i → AtlasInChart C2.O (fAff (i, y)) j →
        AtlasInChart C2.O (C2.Q (psi x) a' b' z') j →
        C2.tau (psi x) a' b' z' j = (unitAff i j y)⁻¹ * C1.tau x ab1 ab2 z i + shiftAff i j y := by
    obtain ⟨Wcov, hWcov, hCovProp⟩ := d78_sky_covered_by_open hObjC1.1 Vsrc hVsrc_open
      (fun ab1 ab2 z0 i hiC1 => by
        have hiO1 : AtlasInChart O1 (Q1 0 ab1 ab2 z0) i := by rw [hC1O, hC1Q0] at hiC1; exact hiC1.1.1
        have hyC1 : atlasCoord C1.phi (C1.Q 0 ab1 ab2 z0) i ∈ C1.U i := by rw [hC1O] at hiC1; rw [hC1phi]; exact hiC1.2
        have hy_eq : atlasCoord C1.phi (C1.Q 0 ab1 ab2 z0) i = atlasCoord phi1 (Q1 0 ab1 ab2 z0) i := by
          rw [hC1phi, hC1Q0]
        have hS : AtlasSame O1 phi1 (i, atlasCoord C1.phi (C1.Q 0 ab1 ab2 z0) i)
            (iP ab1 ab2 z0, atlasCoord phi1 (Q1 0 ab1 ab2 z0) (iP ab1 ab2 z0)) :=
          d78_atlasSame_trans hAt1
            (d78_atlasSame_symm hAt1 (⟨hiO1, hy_eq.symm⟩ : AtlasSame O1 phi1 (Q1 0 ab1 ab2 z0) (i, atlasCoord C1.phi (C1.Q 0 ab1 ab2 z0) i)))
            ⟨hiP ab1 ab2 z0, rfl⟩
        exact ⟨hyC1, ab1, ab2, z0, hS.1, by
          have hEq : atlasCoord phi1 (i, atlasCoord C1.phi (C1.Q 0 ab1 ab2 z0) i) (iP ab1 ab2 z0) =
              atlasCoord phi1 (Q1 0 ab1 ab2 z0) (iP ab1 ab2 z0) := hS.2
          change atlasCoord phi1 (i, atlasCoord C1.phi (C1.Q 0 ab1 ab2 z0) i) (iP ab1 ab2 z0) ∈ UlocP ab1 ab2 z0
          rw [hEq]; exact hyP ab1 ab2 z0⟩)
    let d_ij : ι → κ → (Fin 5 → ℂ) → ℂ := fun i j y =>
      if h : y ∈ V i ∧ AtlasInChart O2 (f (i, y)) j then Classical.choose (hfCon i y j h.1 h.2) else 1
    have hd_ij : ∀ (i : ι) (j : κ) (y : Fin 5 → ℂ), y ∈ V i → AtlasInChart O2 (f (i, y)) j →
        d_ij i j y ≠ 0 ∧ ∀ w, alpha2 j (atlasCoord phi2 (f (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord phi2 (f (i, u)) j) y w) = d_ij i j y * alpha1 i y w := by
      intro i j y hyV hjIn
      have hsp := Classical.choose_spec (hfCon i y j hyV hjIn)
      simpa [d_ij, hyV, hjIn] using hsp
    have hPullAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (i1 : ι) (j1 : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart O1 (Q1 x ab1 ab2 z) i1 →
        let y1 := atlasCoord phi1 (Q1 x ab1 ab2 z) i1
        y1 ∈ V i1 → AtlasInChart O2 (f (i1, y1)) j1 →
        ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
          AtlasSame O2 phi2 (f (i1, y1)) (Q2 (psi x) a'' b'' z'') ∧
          AtlasInChart O2 (Q2 (psi x) a'' b'' z'') j1 ∧
          (B i1 j1 y1).mulVec (∑ k, ξ1 x k • E1 x k ab1 ab2 z i1) =
            ∑ k, ξ2 (psi x) k • E2 (psi x) k a'' b'' z'' j1 := by
      rw [Filter.eventually_all]
      intro i1
      rw [Filter.eventually_all]
      intro j1
      have hP := hPull.2 Λ ι κ (U1, O1, phi1, alpha1, c1, Q1, G1, H1, I1, Y1, T1)
        (U2, O2, phi2, alpha2, c2, Q2, G2, H2, I2, Y2, T2) (psi, V, V', f, f', B)
        hObj1 hObj2 hComp E1 A1 ιI1 ξ1 Hm1 E2 A2 ιI2 ξ2 Hm2
        (hF1Ev.mono fun x hx => hx.1) (hF2Ev.mono fun x hx => hx.1) i1 j1 (d_ij i1 j1) (hd_ij i1 j1)
      filter_upwards [hP] with x hx ab1 ab2 z hi1 y1 hy1V hj1In
      obtain ⟨a'', b'', z'', hS, hJ, hEq, _⟩ := hx ab1 ab2 z hi1 hy1V hj1In
      exact ⟨a'', b'', z'', hS, hJ, hEq⟩
    have hPsiT : Tendsto psi (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      have h1 := hPsiAn.continuousAt.tendsto
      rwa [hPsi0] at h1
    filter_upwards [hWcov, hSkyMap, hC1Qsame, hPsiT.eventually hC2Qsame,
      hC1Lift0, hPsiT.eventually hC2Lift0, hF1Ev, hPsiT.eventually hF2Ev,
      hPsiT.eventually hObj2.1.1.2.2.2, hPsiT.eventually hObjC2.1.2.2.2, hPullAll] with
      x hxCov ⟨r1, r2, hr⟩ hQ1S hQ2S hL1 hL2 hF1x hF2x hSky2x hSkyC2x hPullx
    refine ⟨r1, r2, fun ab1 ab2 z => ?_⟩
    let a' := (r1 ab1 z.1).1
    let b' := (r2 ab2 z.2).1
    let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    have hMap12 : AtlasMapsTo O1 phi1 O2 phi2 V f (Q1 x ab1 ab2 z) (Q2 (psi x) a' b' z') := hr ab1 ab2 z
    refine ⟨?_, ?_⟩
    · obtain ⟨i0, hi0C1, hy0Vsrc⟩ := hCovProp x hxCov ab1 ab2 z
      let y0 := atlasCoord C1.phi (C1.Q x ab1 ab2 z) i0
      obtain ⟨p0, hp0Same, hp0V, hfp0Same⟩ := hMap12
      have hSameI0P0 : AtlasSame O1 phi1 (i0, y0) p0 :=
        d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 (hSameO1 ⟨hi0C1, rfl⟩))
          (d78_atlasSame_trans hAt1 (hQ1S ab1 ab2 z) hp0Same)
      have hfAffSameQ2 : AtlasSame O2 phi2 (fAff (i0, y0)) (C2.Q (psi x) a' b' z') :=
        d78_atlasSame_trans hAt2 ((hfAff_prop i0 y0 hy0Vsrc).2 p0.1 p0.2 hp0V hSameI0P0)
          (d78_atlasSame_trans hAt2 hfp0Same (d78_atlasSame_symm hAt2 (hQ2S a' b' z')))
      have hQ2U : (C2.Q (psi x) a' b' z').2 ∈ C2.U (C2.Q (psi x) a' b' z').1 :=
        (hAtC2.2.1 _ _).2 (hSkyC2x.1 a' b' z' a' b' z' ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
      exact ⟨(i0, y0), ⟨hi0C1, rfl⟩, hy0Vsrc, hSameC2 (hfAff_prop i0 y0 hy0Vsrc).1 hQ2U hfAffSameQ2⟩
    · intro i j hiC1 y hyVsrc hijC2 hjQ2C2
      have hy_eq : y = atlasCoord phi1 (C1.Q x ab1 ab2 z) i := by rw [← hC1phi]
      obtain ⟨M, _, hMind, hMT, hMY, _⟩ := hUS_spec i j y hyVsrc hijC2
      obtain ⟨i1, j1, y1, _, hSame1, hy1V, _, _, _, hj1In, _, _, _, _⟩ := hVsrc_good i y hyVsrc
      have hQ1I1 : AtlasInChart O1 (Q1 x ab1 ab2 z) i1 ∧ atlasCoord phi1 (Q1 x ab1 ab2 z) i1 = y1 := by
        have hS := d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 (hQ1S ab1 ab2 z))
          (d78_atlasSame_trans hAt1 (hSameO1 (⟨hiC1, rfl⟩ : AtlasSame C1.O C1.phi (C1.Q x ab1 ab2 z) (i, y))) hSame1)
        exact ⟨hS.1, hS.2⟩
      obtain ⟨a'', b'', z'', hS2'', hJ2'', hBEq⟩ :=
        hPullx i1 j1 ab1 ab2 z hQ1I1.1 (by rwa [hQ1I1.2]) (by rwa [hQ1I1.2])
      rw [hQ1I1.2] at hS2'' hBEq
      -- Show `Q2 (psi x) a'' b'' z''` and `Q2 (psi x) a' b' z'` are `P1P1Same`!
      obtain ⟨p0, hp0Same, hp0V, hfp0Same⟩ := hMap12
      have hSameI1P0 : AtlasSame O1 phi1 (i1, y1) p0 :=
        d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 ⟨hQ1I1.1, hQ1I1.2⟩) hp0Same
      have hS2' : AtlasSame O2 phi2 (f (i1, y1)) (Q2 (psi x) a' b' z') :=
        d78_atlasSame_trans hAt2 (hfMap.1 (i1, y1) p0 hy1V hp0V hSameI1P0) hfp0Same
      have hP1P1 : P1P1Same a'' b'' z'' a' b' z' :=
        hSky2x.2.1.1 a'' b'' z'' a' b' z' (d78_atlasSame_trans hAt2 (d78_atlasSame_symm hAt2 hS2'') hS2')
      have hJ2' : AtlasInChart O2 (Q2 (psi x) a' b' z') j1 ∧
          atlasCoord phi2 (Q2 (psi x) a' b' z') j1 = atlasCoord phi2 (f (i1, y1)) j1 := by
        have h1 := d78_atlasInChart_of_same hAt2 hS2' hj1In
        exact ⟨h1.1, h1.2⟩
      have hE2Eq : ∀ k : Fin 6, E2 (psi x) k a'' b'' z'' j1 = E2 (psi x) k a' b' z' j1 := fun k =>
        d78_p1p1_vecSec_eq hAt2 hSky2x.1 (hF2x.1.1 k) hP1P1 hJ2'' hJ2'.1
      simp_rw [hE2Eq] at hBEq
      -- Multiply `hBEq` on the left by `G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1)`!
      have hiO1 : AtlasInChart O1 (Q1 x ab1 ab2 z) i ∧ atlasCoord phi1 (Q1 x ab1 ab2 z) i = y := by
        have hS := d78_atlasSame_trans hAt1 (d78_atlasSame_symm hAt1 (hQ1S ab1 ab2 z))
          (hSameO1 (⟨hiC1, rfl⟩ : AtlasSame C1.O C1.phi (C1.Q x ab1 ab2 z) (i, y)))
        exact ⟨hS.1, hS.2⟩
      have hjO2 : AtlasInChart O2 (Q2 (psi x) a' b' z') j ∧
          atlasCoord phi2 (Q2 (psi x) a' b' z') j = atlasCoord phi2 (fAff (i, y)) j := by
        have hfS := (hfAff_prop i y hyVsrc).2 i1 y1 hy1V hSame1
        have hS := d78_atlasSame_trans hAt2 hfS hS2'
        have h1 := d78_atlasInChart_of_same hAt2 hS (by rw [hC2O] at hijC2; exact hijC2.1.1)
        exact ⟨h1.1, h1.2⟩
      have hE1tr : ∀ k : Fin 6, E1 x k ab1 ab2 z i1 = (G1 i i1 y).mulVec (E1 x k ab1 ab2 z i) := fun k => by
        have h1 := (hF1x.1.1 k).2.1 ab1 ab2 z i i1 hiO1.1 hQ1I1.1
        rwa [hiO1.2] at h1
      have hE2tr : ∀ k : Fin 6, (G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1)).mulVec (E2 (psi x) k a' b' z' j1) =
          E2 (psi x) k a' b' z' j := fun k => by
        have h1 := (hF2x.1.1 k).2.1 a' b' z' j1 j hJ2'.1 hjO2.1
        rw [hJ2'.2] at h1; exact h1.symm
      have hMeq : M = G2 j1 j (atlasCoord phi2 (f (i1, y1)) j1) * B i1 j1 y1 * G1 i i1 y :=
        hMind i1 j1 y1 hy1V hSame1 hj1In
      have hMSum : M.mulVec (∑ k, ξ1 x k • E1 x k ab1 ab2 z i) = ∑ k, ξ2 (psi x) k • E2 (psi x) k a' b' z' j := by
        rw [hMeq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hL : (G1 i i1 y).mulVec (∑ k, ξ1 x k • E1 x k ab1 ab2 z i) = ∑ k, ξ1 x k • E1 x k ab1 ab2 z i1 := by
          rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, ← hE1tr k]
        rw [hL, hBEq, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, hE2tr k]
      have hL1x := hL1 ab1 ab2 z i hiC1
      have hL2x := hL2 a' b' z' j hjQ2C2
      have hy'Eq : atlasCoord phi2 (C2.Q (psi x) a' b' z') j = atlasCoord phi2 (fAff (i, y)) j := by
        have h1 := d78_atlasInChart_of_same hAt2 (d78_atlasSame_symm hAt2 (hQ2S a' b' z')) hjO2.1
        rw [h1.2, hjO2.2]
      rw [← hy_eq] at hL1x
      rw [hy'Eq] at hL2x
      rw [hL1x, hL2x, Matrix.mulVec_add, Matrix.mulVec_smul, hMY, hMT, smul_smul, add_assoc, ← add_smul] at hMSum
      have hT2nz : Tcal2 j (atlasCoord phi2 (fAff (i, y)) j) ≠ 0 :=
        hTcal2_ne j _ (hC2U j (by rw [hC2O] at hijC2; exact hijC2.2))
      have hSmEq := add_left_cancel hMSum
      have h0 : (shiftAff i j y + C1.tau x ab1 ab2 z i * (unitAff i j y)⁻¹ - C2.tau (psi x) a' b' z' j) •
          Tcal2 j (atlasCoord phi2 (fAff (i, y)) j) = 0 := by rw [sub_smul, hSmEq, sub_self]
      have hEq := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hT2nz)
      linear_combination -hEq
  -- 6. Assemble `IsCalibratedAffineComparison C1 C2 hAff` and prove the Prop 8.1 chart comparison match!
  refine ⟨hAff, ⟨hPsiAn, hPsi0, hPsiD, hVsrc_nb, hVtgt_nb, hfAff_map, hfInvAff_map, hff'_aff, hf'f_aff,
    hDiff_US, ?_, hCoc_US, hSkyTau_aff⟩, rfl, ?_⟩
  · intro i y j hy hij
    obtain ⟨_, huNz, _, _, _, hCon⟩ := hUS_spec i j y hy hij
    exact ⟨huNz, fun w => by rw [hC2alpha, hC1alpha, hC2phi]; exact hCon w⟩
  · intro ab1 ab2 z0 i j A hiC1 y0 hy0A hA
    have hiO1 : AtlasInChart O1 (Q1 0 ab1 ab2 z0) i := by rw [hC1O, hC1Q0] at hiC1; exact hiC1.1.1
    have hy0C1 : y0 ∈ C1.U i := by rw [hC1O] at hiC1; exact hiC1.2
    have hy0_eq : y0 = atlasCoord phi1 (Q1 0 ab1 ab2 z0) i := by rw [← hC1Q0]
    have hy0Vsrc : y0 ∈ Vsrc i := by
      have hS : AtlasSame O1 phi1 (i, y0) (iP ab1 ab2 z0, atlasCoord phi1 (Q1 0 ab1 ab2 z0) (iP ab1 ab2 z0)) :=
        d78_atlasSame_trans hAt1
          (d78_atlasSame_symm hAt1 (⟨hiO1, hy0_eq.symm⟩ : AtlasSame O1 phi1 (Q1 0 ab1 ab2 z0) (i, y0)))
          ⟨hiP ab1 ab2 z0, rfl⟩
      refine ⟨hy0C1, ab1, ab2, z0, hS.1, ?_⟩
      have hEq : atlasCoord phi1 (i, y0) (iP ab1 ab2 z0) = atlasCoord phi1 (Q1 0 ab1 ab2 z0) (iP ab1 ab2 z0) := hS.2
      change atlasCoord phi1 (i, y0) (iP ab1 ab2 z0) ∈ UlocP ab1 ab2 z0
      rw [hEq]; exact hyP ab1 ab2 z0
    have hA0 := hA.2.2.1 y0 hy0A
    obtain ⟨r1_0, r2_0, hr0⟩ := hSkyMap.self_of_nhds
    rw [hPsi0] at hr0
    obtain ⟨p0, hp0Same, hp0V, hfp0Same⟩ := hr0 ab1 ab2 z0
    have hSameIY0P0 : AtlasSame O1 phi1 (i, y0) p0 :=
      d78_atlasSame_trans hAt1
        (d78_atlasSame_symm hAt1 (⟨hiO1, hy0_eq.symm⟩ : AtlasSame O1 phi1 (Q1 0 ab1 ab2 z0) (i, y0))) hp0Same
    have hfSameQ2 : AtlasSame O2 phi2 (f (i, y0))
        (Q2 0 (r1_0 ab1 z0.1).1 (r2_0 ab2 z0.2).1 ((r1_0 ab1 z0.1).2, (r2_0 ab2 z0.2).2)) :=
      d78_atlasSame_trans hAt2 (hfMap.1 (i, y0) p0 hA0.1 hp0V hSameIY0P0) hfp0Same
    have hQ2J := d78_atlasInChart_of_same hAt2 hfSameQ2 hA0.2.2.1
    have hAray0C2 : A.ray y0 ∈ C2.U j := by
      rw [hA0.2.2.2.1, ← hQ2J.2]; exact hC2Sat _ _ _ j hQ2J.1
    have hArayCont : ContinuousAt A.ray y0 := A.ray.continuousAt hy0A
    have hU0_mem : A.ray.source ∩ Vsrc i ∩ A.ray ⁻¹' C2.U j ∈ 𝓝 y0 :=
      Filter.inter_mem (Filter.inter_mem (A.ray.open_source.mem_nhds hy0A) ((hVsrc_open i).mem_nhds hy0Vsrc))
        (hArayCont.preimage_mem_nhds ((hAtC2.1 j).mem_nhds hAray0C2))
    obtain ⟨U0, hU0Sub, hU0Open, hy0U0⟩ := _root_.mem_nhds_iff.mp hU0_mem
    refine ⟨U0, hU0Open, hy0U0, fun y hy => (hU0Sub hy).1.1, fun y hy => ?_⟩
    have hyA : y ∈ A.ray.source := (hU0Sub hy).1.1
    have hyVsrc : y ∈ Vsrc i := (hU0Sub hy).1.2
    have hyArayC2 : A.ray y ∈ C2.U j := (hU0Sub hy).2
    have hAy := hA.2.2.1 y hyA
    have hfS := (hfAff_prop i y hyVsrc).2 i y hAy.1 (d78_atlasSame_refl hAt1 (hC1U_subU1 i (hVsrc_sub i hyVsrc)))
    have hjO2 := d78_atlasInChart_of_same hAt2 (d78_atlasSame_symm hAt2 hfS) hAy.2.2.1
    have hArayEq : A.ray y = atlasCoord phi2 (fAff (i, y)) j := hAy.2.2.2.1.trans hjO2.2.symm
    have hijC2 : AtlasInChart C2.O (fAff (i, y)) j := by
      rw [hC2O]; exact ⟨⟨hjO2.1, (hfAff_prop i y hyVsrc).1⟩, by show atlasCoord phi2 (fAff (i, y)) j ∈ C2.U j; rwa [← hArayEq]⟩
    obtain ⟨M, huNz, hMind, hMT, hMY, _⟩ := hUS_spec i j y hyVsrc hijC2
    have hMeq : M = B i j y := by
      have h1 := hMind i j y hAy.1 (d78_atlasSame_refl hAt1 (hC1U_subU1 i (hVsrc_sub i hyVsrc))) hAy.2.2.1
      rw [hBun1.2.1 i y (hC1U_subU1 i (hVsrc_sub i hyVsrc)),
        hBun2.2.1 j _ (hC2U_subU2 j (by rwa [← hAy.2.2.2.1])), Matrix.one_mul, Matrix.mul_one] at h1
      exact h1
    rw [hMeq, ← hArayEq] at hMT hMY
    have hT2nz : Tcal2 j (A.ray y) ≠ 0 := hTcal2_ne j _ (hC2U j hyArayC2)
    have hUnitEq : A.unit y = unitAff i j y := by
      have h1 : (A.unit y)⁻¹ • Tcal2 j (A.ray y) = (unitAff i j y)⁻¹ • Tcal2 j (A.ray y) :=
        hAy.2.2.2.2.2.2.2.2.1.symm.trans hMT
      have h0 : ((A.unit y)⁻¹ - (unitAff i j y)⁻¹) • Tcal2 j (A.ray y) = 0 := by rw [sub_smul, h1, sub_self]
      exact inv_injective (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hT2nz))
    have hShiftEq : A.shift y = shiftAff i j y := by
      have h1 : A.shift y • Tcal2 j (A.ray y) = shiftAff i j y • Tcal2 j (A.ray y) :=
        add_left_cancel (hAy.2.2.2.2.2.2.2.2.2.symm.trans hMY)
      have h0 : (A.shift y - shiftAff i j y) • Tcal2 j (A.ray y) = 0 := by rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hT2nz)
    exact ⟨hyVsrc, hijC2, hArayEq, hUnitEq, hShiftEq⟩

theorem S_5_7_d78_ray_to_affine_v1_v1
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hSchwRic : T_5_7_d78_schwarzian_ricci_einstein_v1)
    (hClock : T_5_3_density_clock_schwarzian)
    (hRayRec : T_4_3_ray_recognition)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hOsg : T_holo_osgood) :
    T_5_7_d78_ray_to_affine_v1 :=
  ⟨fun Λ ι _ S hS g hg V Tcal hCal => d78_ray_to_calibrated_affine hOsg hClock hRayRec hCalCard hBridge hSchwRic Λ ι S hS g hg V Tcal hCal,
   fun Λ ι κ _ _ S1 S2 hS1 hS2 V1 Tcal1 V2 Tcal2 C1 C2 hCal1 hCal2 hC1 hC2 =>
     d78_ray_comparison_to_affine hCalCard hPull hOsg Λ ι κ S1 S2 hS1 hS2 V1 Tcal1 V2 Tcal2 C1 C2 hCal1 hCal2 hC1 hC2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
