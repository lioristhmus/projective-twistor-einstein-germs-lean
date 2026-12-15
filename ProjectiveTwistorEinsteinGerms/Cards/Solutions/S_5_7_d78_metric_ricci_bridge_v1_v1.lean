module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_affine_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_7_d78_metric_ricci_bridge_v1`

Proves the independent Appendix D.7–D.8 metric and geodesic bridge on `CalibratedAffineTuple ι`:
1. Unique lifted compact skies and trivial-torsor non-admission;
2. Local biholomorphic inverse `j_A⁻¹`;
3. Existence and germ uniqueness of the derived analytic metric `g`;
4. Geodesic ODE and nullity for every `τ`-linear `q`-fiber.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualCoordinateCalculus AnalyticMatrixInverse
open scoped Topology BigOperators Matrix

private lemma d78_clm_fst_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : E × F) :
    ContinuousLinearMap.fst ℂ E F p = p.1 := rfl

private lemma d78_clm_snd_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (p : E × F) :
    ContinuousLinearMap.snd ℂ E F p = p.2 := rfl

private lemma d78_pi_sum_single {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℂ) :
    v = ∑ k : α, v k • Pi.single k (1 : ℂ) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma d78_analyticAt_pi {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype α] [DecidableEq α] {f : E → (α → ℂ)} {x : E}
    (hf : ∀ k : α, AnalyticAt ℂ (fun y => f y k) x) :
    AnalyticAt ℂ f x := by
  have hdec : f = fun y => ∑ k : α, f y k • Pi.single k (1 : ℂ) := by
    funext y j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdec]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (hf k).smul analyticAt_const

private lemma d78_analyticAt_proj {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype α] {f : E → (α → ℂ)} {x : E}
    (hf : AnalyticAt ℂ f x) (k : α) :
    AnalyticAt ℂ (fun y => f y k) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α => ℂ) k).analyticAt (f x)).comp hf

private lemma d78_nhds_of_mem {E : Type*} [TopologicalSpace E] {W : Set E} {a : E} (hW : W ∈ 𝓝 a) :
    ∀ᶠ x in 𝓝 a, W ∈ 𝓝 x := by
  obtain ⟨U, hUW, hUo, hUa⟩ := mem_nhds_iff.mp hW
  exact Filter.Eventually.mono (hUo.mem_nhds hUa) fun x hx => Filter.mem_of_superset (hUo.mem_nhds hx) hUW

private lemma d78_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.prodMk hg using 1
  ext <;> simp

private lemma d78_atlasCoord_mem_U {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {i : ι} (hi : AtlasInChart O p i) :
    atlasCoord phi p i ∈ U i :=
  (hAt.2.1 i p.1).2 (hAt.2.2.2.2.1 p.1 i hi)

private lemma d78_atlasCoord_overlap {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma d78_atlasInChart_of_trans {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {j i : ι} (hj : AtlasInChart O p j) (hji : atlasCoord phi p j ∈ O j i) :
    AtlasInChart O p i ∧ phi j i (atlasCoord phi p j) = atlasCoord phi p i :=
  hAt.2.2.2.2.2.2.1 p.1 j i p.2 hj hji

private lemma d78_atlasInChart_of_same {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × (Fin 5 → ℂ)} {i : ι} (hs : AtlasSame O phi p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord phi q i = atlasCoord phi p i := by
  have hback : q.2 ∈ O q.1 p.1 := by rw [← hs.2]; exact hAt.2.2.2.2.1 p.1 q.1 hs.1
  have hinv : phi q.1 p.1 q.2 = p.2 := by rw [← hs.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 hs.1
  have htr := hAt.2.2.2.2.2.2.1 q.1 p.1 i q.2 hback (by rw [hinv]; exact hi)
  exact ⟨htr.1, by unfold atlasCoord; rw [← htr.2, hinv]⟩

/-! ### Part 3a: Unique Lifted Skies & Trivial-Torsor Non-Admission -/

private lemma d78_atlas_c_ne_zero {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {alpha : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hCon : IsHoloContact U O phi alpha c)
    {i j : ι} {z : Fin 5 → ℂ} (hz : z ∈ O i j) : c i j z ≠ 0 := by
  have hBase : z ∈ U i := (hAt.2.1 i j).2 hz
  have hBack : phi i j z ∈ O j i := hAt.2.2.2.2.1 i j hz
  have hMul : c j i (phi i j z) * c i j z = c i i z := hCon.1.2.2 i j i z hz hBack
  rw [hCon.1.2.1 i z hBase] at hMul
  intro hZero
  rw [hZero, mul_zero] at hMul
  exact zero_ne_one hMul

private def d78_seed_at {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (x : MPt) (hxW : ∀ ab1 ab2, IsAtlasHolOn C.O C.phi Set.univ (C.Q x ab1 ab2))
    (hxSky : IsSkyAt C.O C.phi C.alpha C.c C.Q x) :
    RawCentralContactSeed ι where
  U := C.U
  O := C.O
  phi := C.phi
  alpha := C.alpha
  c := C.c
  sky := C.Q x
  atlas := hInc.1
  contact := hInc.2.1
  holomorphic := hxW
  compatible := hxSky.1
  embedded := hxSky.2.1
  legendrian := hxSky.2.2.1
  polarized := hxSky.2.2.2.1

private def d78_rawCocycle_at {ι : Type} (C : CalibratedAffineTuple ι)
    (seed : RawCentralContactSeed ι)
    (hU : seed.U = C.U) (hO : seed.O = C.O) (hphi : seed.phi = C.phi) (hc : seed.c = C.c)
    (hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a) :
    RawAffineCocycle seed where
  shift := C.a
  holomorphic := by rw [hO]; exact hTor.1
  diagonal := by rw [hU]; exact hTor.2.1
  cocycle := by
    intro i j k z hij hjk
    rw [hO] at hij hjk
    rw [hphi] at hjk ⊢
    rw [hc]
    have h := hTor.2.2 i j k z hij hjk
    linear_combination h

private lemma d78_sky_lift_unique (hLift : T_d_7_raw_central_affine_lift)
    {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a)
    (tau1 tau2 : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ)
    (hL1 : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau1)
    (hL2 : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau2) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart C.O (C.Q x ab1 ab2 z) i → tau1 x ab1 ab2 z i = tau2 x ab1 ab2 z i := by
  obtain ⟨W, hWnhds, hWhol⟩ := hInc.2.2.1
  filter_upwards [hWnhds, hInc.2.2.2, hL1, hL2] with x hxW hxSky hxL1 hxL2
  have hQhol : ∀ ab1 ab2, IsAtlasHolOn C.O C.phi Set.univ (C.Q x ab1 ab2) := by
    intro ab1 ab2 z _
    obtain ⟨j, hNear, hDiff⟩ := hWhol ab1 ab2 (x, z) ⟨hxW, Set.mem_univ z⟩
    have hIncl : DifferentiableAt ℂ (fun v : ℂ × ℂ => (x, v)) z :=
      (differentiableAt_const x).prodMk differentiableAt_id
    exact ⟨j, hIncl.continuousAt.tendsto.eventually hNear, hDiff.comp z hIncl⟩
  let seed : RawCentralContactSeed ι := d78_seed_at C hInc x hQhol hxSky
  let Acoc : RawAffineCocycle seed := d78_rawCocycle_at C seed rfl rfl rfl rfl hTor
  let mkMask : (MPt → Bool → Bool → ℂ × ℂ → ι → ℂ) → Bool → Bool → (ℂ × ℂ) → ι → ℂ :=
    fun t ab1 ab2 z i => by
      classical
      exact if AtlasInChart C.O (C.Q x ab1 ab2 z) i then t x ab1 ab2 z i else 0
  have mkIsLift : ∀ (t : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
        DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => t y.1 ab1 ab2 y.2 i) (x, z)) →
      (∀ (b : Bool) (z : ℂ × ℂ) (i : ι), z.1 ≠ 0 →
        AtlasInChart C.O (C.Q x false b z) i → AtlasInChart C.O (C.Q x true b (z.1⁻¹, z.2)) i →
        t x false b z i = t x true b (z.1⁻¹, z.2) i) →
      (∀ (ab1 : Bool) (z : ℂ × ℂ) (i : ι), z.2 ≠ 0 →
        AtlasInChart C.O (C.Q x ab1 false z) i → AtlasInChart C.O (C.Q x ab1 true (z.1, z.2⁻¹)) i →
        t x ab1 false z i = t x ab1 true (z.1, z.2⁻¹) i) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
        AtlasInChart C.O (C.Q x ab1 ab2 z) i → AtlasInChart C.O (C.Q x ab1 ab2 z) j →
        t x ab1 ab2 z j = (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i))⁻¹ * t x ab1 ab2 z i +
          C.a i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i)) →
      Acoc.IsCentralLift (mkMask t) := by
    intro t hd hf1 hf2 hov
    classical
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ab1 ab2 z i hni
      exact ite_eq_right hni
    · intro ab1 ab2 i z hz
      have hIncl : DifferentiableAt ℂ (fun v : ℂ × ℂ => (x, v)) z :=
        (differentiableAt_const x).prodMk differentiableAt_id
      have hopen : IsOpen {z' : ℂ × ℂ | AtlasInChart C.O (C.Q x ab1 ab2 z') i} := by
        rw [isOpen_iff_mem_nhds]
        intro z' hz'
        obtain ⟨j, hNear, hDiff⟩ := hQhol ab1 ab2 z' (Set.mem_univ z')
        have hmem : atlasCoord C.phi (C.Q x ab1 ab2 z') j ∈ C.O j i :=
          (d78_atlasCoord_overlap hInc.1 hNear.self_of_nhds hz').1
        have hOopen : IsOpen (C.O j i) := (hInc.1.2.1 j i).1
        filter_upwards [hNear, hDiff.continuousAt.preimage_mem_nhds (hOopen.mem_nhds hmem)]
          with w hw1 hw2
        exact (d78_atlasInChart_of_trans hInc.1 hw1 hw2).1
      have hdt : DifferentiableAt ℂ (fun z' => t x ab1 ab2 z' i) z := (hd ab1 ab2 z i hz).comp z hIncl
      have hev : (fun z' => mkMask t ab1 ab2 z' i) =ᶠ[𝓝 z] fun z' => t x ab1 ab2 z' i :=
        Filter.Eventually.mono (hopen.mem_nhds hz) fun z' hz' => ite_eq_left hz'
      exact (hdt.congr_of_eventuallyEq hev).differentiableWithinAt
    · intro b z i hz1 hi
      have hsame : AtlasSame C.O C.phi (C.Q x false b z) (C.Q x true b (z.1⁻¹, z.2)) :=
        hxSky.1 false b z true b (z.1⁻¹, z.2)
          ⟨Or.inr ⟨Bool.false_ne_true, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      have hi2 : AtlasInChart C.O (C.Q x true b (z.1⁻¹, z.2)) i :=
        (d78_atlasInChart_of_same hInc.1 hsame hi).1
      rw [show mkMask t false b z i = t x false b z i from ite_eq_left hi,
        show mkMask t true b (z.1⁻¹, z.2) i = t x true b (z.1⁻¹, z.2) i from ite_eq_left hi2]
      exact hf1 b z i hz1 hi hi2
    · intro ab1 z i hz2 hi
      have hsame : AtlasSame C.O C.phi (C.Q x ab1 false z) (C.Q x ab1 true (z.1, z.2⁻¹)) :=
        hxSky.1 ab1 false z ab1 true (z.1, z.2⁻¹)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz2, rfl⟩⟩
      have hi2 : AtlasInChart C.O (C.Q x ab1 true (z.1, z.2⁻¹)) i :=
        (d78_atlasInChart_of_same hInc.1 hsame hi).1
      rw [show mkMask t ab1 false z i = t x ab1 false z i from ite_eq_left hi,
        show mkMask t ab1 true (z.1, z.2⁻¹) i = t x ab1 true (z.1, z.2⁻¹) i from ite_eq_left hi2]
      exact hf2 ab1 z i hz2 hi hi2
    · intro ab1 ab2 z i j hi hj
      have hovIJ := d78_atlasCoord_overlap hInc.1 hi hj
      dsimp only [seed, d78_seed_at] at hovIJ
      refine ⟨hovIJ.1, ?_⟩
      show (C.phi i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i),
          (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i))⁻¹ * mkMask t ab1 ab2 z i +
            C.a i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i)) =
        (atlasCoord C.phi (C.Q x ab1 ab2 z) j, mkMask t ab1 ab2 z j)
      rw [hovIJ.2, show mkMask t ab1 ab2 z i = t x ab1 ab2 z i from ite_eq_left hi,
        show mkMask t ab1 ab2 z j = t x ab1 ab2 z j from ite_eq_left hj, hov ab1 ab2 z i j hi hj]
  have hL1' := mkIsLift tau1 hxL1.1 hxL1.2.1 hxL1.2.2.1 hxL1.2.2.2.1
  have hL2' := mkIsLift tau2 hxL2.1 hxL2.2.1 hxL2.2.2.1 hxL2.2.2.2.1
  obtain ⟨τ0, _, hUniq⟩ := hLift ι seed Acoc
  have heq : mkMask tau1 = mkMask tau2 := (hUniq _ hL1').trans (hUniq _ hL2').symm
  intro ab1 ab2 z i hi
  have hval := congrFun (congrFun (congrFun (congrFun heq ab1) ab2) z) i
  have h1 : mkMask tau1 ab1 ab2 z i = tau1 x ab1 ab2 z i := ite_eq_left hi
  have h2 : mkMask tau2 ab1 ab2 z i = tau2 x ab1 ab2 z i := ite_eq_left hi
  rw [h1, h2] at hval
  exact hval

private lemma d78_trivial_torsor_rejected (hLift : T_d_7_raw_central_affine_lift)
    {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (ha0 : C.a = fun _ _ _ => 0) (Λ : ℂ) :
    ¬ IsCalibratedAffineObject Λ C := by
  intro hObj
  have hLiftC : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau := hObj.2.2.2.2.1
  have hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a := hObj.2.2.2.1
  obtain ⟨W, hWnhds, hWhol⟩ := hInc.2.2.1
  have hZeroAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart C.O (C.Q x ab1 ab2 z) i → C.tau x ab1 ab2 z i = 0 := by
    filter_upwards [hWnhds, hInc.2.2.2, hLiftC] with x hxW hxSky hxL
    have hQhol : ∀ ab1 ab2, IsAtlasHolOn C.O C.phi Set.univ (C.Q x ab1 ab2) := by
      intro ab1 ab2 z _
      obtain ⟨j, hNear, hDiff⟩ := hWhol ab1 ab2 (x, z) ⟨hxW, Set.mem_univ z⟩
      have hIncl : DifferentiableAt ℂ (fun v : ℂ × ℂ => (x, v)) z :=
        (differentiableAt_const x).prodMk differentiableAt_id
      exact ⟨j, hIncl.continuousAt.tendsto.eventually hNear, hDiff.comp z hIncl⟩
    let seed : RawCentralContactSeed ι := d78_seed_at C hInc x hQhol hxSky
    let Acoc : RawAffineCocycle seed := d78_rawCocycle_at C seed rfl rfl rfl rfl hTor
    have h0Lift : Acoc.IsCentralLift (fun _ _ _ _ => (0 : ℂ)) := by
      refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => differentiableOn_const 0,
        fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun ab1 ab2 z i j hi hj => ?_⟩
      have hovIJ := d78_atlasCoord_overlap hInc.1 hi hj
      dsimp only [seed, d78_seed_at] at hovIJ
      refine ⟨hovIJ.1, ?_⟩
      show (C.phi i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i),
          (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i))⁻¹ * 0 +
            C.a i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i)) =
        (atlasCoord C.phi (C.Q x ab1 ab2 z) j, 0)
      rw [hovIJ.2, ha0, mul_zero, add_zero]
    let mkMask : Bool → Bool → (ℂ × ℂ) → ι → ℂ := fun ab1 ab2 z i => by
      classical
      exact if AtlasInChart C.O (C.Q x ab1 ab2 z) i then C.tau x ab1 ab2 z i else 0
    have hMaskLift : Acoc.IsCentralLift mkMask := by
      classical
      refine ⟨fun _ _ _ _ hni => ite_eq_right hni, ?_, ?_, ?_, ?_⟩
      · intro ab1 ab2 i z hz
        have hIncl : DifferentiableAt ℂ (fun v : ℂ × ℂ => (x, v)) z :=
          (differentiableAt_const x).prodMk differentiableAt_id
        have hopen : IsOpen {z' : ℂ × ℂ | AtlasInChart C.O (C.Q x ab1 ab2 z') i} := by
          rw [isOpen_iff_mem_nhds]
          intro z' hz'
          obtain ⟨j, hNear, hDiff⟩ := hQhol ab1 ab2 z' (Set.mem_univ z')
          have hmem := (d78_atlasCoord_overlap hInc.1 hNear.self_of_nhds hz').1
          filter_upwards [hNear, hDiff.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j i).1.mem_nhds hmem)]
            with w hw1 hw2
          exact (d78_atlasInChart_of_trans hInc.1 hw1 hw2).1
        have hdt : DifferentiableAt ℂ (fun z' => C.tau x ab1 ab2 z' i) z := (hxL.1 ab1 ab2 z i hz).comp z hIncl
        exact (hdt.congr_of_eventuallyEq (Filter.Eventually.mono (hopen.mem_nhds hz) fun z' hz' => ite_eq_left hz')).differentiableWithinAt
      · intro b z i hz1 hi
        have hsame := hxSky.1 false b z true b (z.1⁻¹, z.2)
          ⟨Or.inr ⟨Bool.false_ne_true, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        have hi2 : AtlasInChart C.O (C.Q x true b (z.1⁻¹, z.2)) i :=
          (d78_atlasInChart_of_same hInc.1 hsame hi).1
        rw [show mkMask false b z i = C.tau x false b z i from ite_eq_left hi,
          show mkMask true b (z.1⁻¹, z.2) i = C.tau x true b (z.1⁻¹, z.2) i from ite_eq_left hi2]
        exact hxL.2.1 b z i hz1 hi hi2
      · intro ab1 z i hz2 hi
        have hsame := hxSky.1 ab1 false z ab1 true (z.1, z.2⁻¹)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz2, rfl⟩⟩
        have hi2 : AtlasInChart C.O (C.Q x ab1 true (z.1, z.2⁻¹)) i :=
          (d78_atlasInChart_of_same hInc.1 hsame hi).1
        rw [show mkMask ab1 false z i = C.tau x ab1 false z i from ite_eq_left hi,
          show mkMask ab1 true (z.1, z.2⁻¹) i = C.tau x ab1 true (z.1, z.2⁻¹) i from ite_eq_left hi2]
        exact hxL.2.2.1 ab1 z i hz2 hi hi2
      · intro ab1 ab2 z i j hi hj
        have hovIJ := d78_atlasCoord_overlap hInc.1 hi hj
        dsimp only [seed, d78_seed_at] at hovIJ
        refine ⟨hovIJ.1, ?_⟩
        show (C.phi i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i),
            (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i))⁻¹ * mkMask ab1 ab2 z i +
              C.a i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i)) =
          (atlasCoord C.phi (C.Q x ab1 ab2 z) j, mkMask ab1 ab2 z j)
        rw [hovIJ.2, show mkMask ab1 ab2 z i = C.tau x ab1 ab2 z i from ite_eq_left hi,
          show mkMask ab1 ab2 z j = C.tau x ab1 ab2 z j from ite_eq_left hj,
          hxL.2.2.2.1 ab1 ab2 z i j hi hj]
    obtain ⟨τ0, _, hUniq⟩ := hLift ι seed Acoc
    have heq : mkMask = fun _ _ _ _ => (0 : ℂ) := (hUniq _ hMaskLift).trans (hUniq _ h0Lift).symm
    intro ab1 ab2 z i hi
    have hval := congrFun (congrFun (congrFun (congrFun heq ab1) ab2) z) i
    rw [show mkMask ab1 ab2 z i = C.tau x ab1 ab2 z i from ite_eq_left hi] at hval
    exact hval
  obtain ⟨i, hNear, _⟩ := hWhol false false ((0 : MPt), (0, 0)) ⟨mem_of_mem_nhds hWnhds, Set.mem_univ _⟩
  have htau0 : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 false false y.2 i) =ᶠ[𝓝 ((0 : MPt), (0, 0))]
      fun _ => (0 : ℂ) := by
    have hfst : Tendsto Prod.fst (𝓝 ((0 : MPt), ((0 : ℂ), (0 : ℂ)))) (𝓝 (0 : MPt)) := continuous_fst.continuousAt.tendsto
    filter_upwards [hNear, hfst.eventually hZeroAll] with y hy1 hy2
    exact hy2 false false y.2 i hy1
  have hker_ne : ∃ vw : MPt × (ℂ × ℂ), vw ≠ 0 ∧
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 false false y.2) i)
        ((0 : MPt), (0, 0)) vw = 0 := by
    let L := (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 false false y.2) i)
      ((0 : MPt), (0, 0))).toLinearMap
    have hdim1 : Module.finrank ℂ (MPt × (ℂ × ℂ)) = 6 := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
        Fintype.card_prod, Fintype.card_fin]
    have hdim2 : Module.finrank ℂ (Fin 5 → ℂ) = 5 := by
      rw [Module.finrank_fin_fun]
    have hni : ¬ Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [← LinearMap.ker_eq_bot] at hni
    obtain ⟨vw, hvw_ker, hvw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hni
    exact ⟨vw, hvw_ne, hvw_ker⟩
  rcases hker_ne with ⟨⟨v, w⟩, hvw_ne, hvw_ker⟩
  have hTheta := hLiftC.self_of_nhds.2.2.2.2 false false (0, 0) i hNear.self_of_nhds v w hvw_ker hvw_ne
  rw [htau0.fderiv_eq] at hTheta
  exact hTheta (by simp)

/-! ### Part 3b: Local Inverse `j_A⁻¹` and Derived Analytic Metric `g` -/

private lemma d78_finrank_eq_six :
    Module.finrank ℂ (MPt × (ℂ × ℂ)) = Module.finrank ℂ ((Fin 5 → ℂ) × ℂ) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_fin_fun, Module.finrank_self, Fintype.card_prod, Fintype.card_fin]

private lemma d78_local_jA_inv (hOsg : T_holo_osgood) {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
      let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
      let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
      (∀ k : Fin 5, AnalyticAt ℂ (fun y => q y k) (x, z)) ∧
      AnalyticAt ℂ tauF (x, z) ∧
      ∃ e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ),
        (x, z) ∈ e.source ∧ (∀ y, e y = jA y) ∧
        ContDiffAt ℂ 2 e (x, z) ∧ ContDiffAt ℂ 2 e.symm (jA (x, z)) ∧
        (∀ p : Index, AnalyticAt ℂ (fun u => (e.symm u).1 p) (jA (x, z))) ∧
        AnalyticAt ℂ (fun u => (e.symm u).2.1) (jA (x, z)) ∧
        AnalyticAt ℂ (fun u => (e.symm u).2.2) (jA (x, z)) := by
  obtain ⟨W, hWnhds, hWhol⟩ := hInc.2.2.1
  filter_upwards [d78_nhds_of_mem hWnhds, hLift.eventually_nhds] with x hxW hxLift
  intro ab1 ab2 z i hi
  let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
  let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
  let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
  have hNearI : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z),
      AtlasInChart C.O (C.Q y.1 ab1 ab2 y.2) i ∧ DifferentiableAt ℂ q y ∧ DifferentiableAt ℂ tauF y := by
    obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol ab1 ab2 (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
    have hmem : atlasCoord C.phi (C.Q x ab1 ab2 z) j ∈ C.O j i :=
      (d78_atlasCoord_overlap hInc.1 hNearJ.self_of_nhds hi).1
    have hOopen : IsOpen (C.O j i) := (hInc.1.2.1 j i).1
    have hfst : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuous_fst.continuousAt.tendsto
    have hNearDiffJ : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z),
        DifferentiableAt ℂ (fun y' : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y'.1 ab1 ab2 y'.2) j) y := by
      filter_upwards [hfst.eventually hxW, hNearJ.eventually_nhds] with y hyW hyJ
      obtain ⟨j', hNearJ', hDiffJ'⟩ := hWhol ab1 ab2 y ⟨hyW, Set.mem_univ y.2⟩
      have hmem' : atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j' ∈ C.O j' j :=
        (d78_atlasCoord_overlap hInc.1 hNearJ'.self_of_nhds hyJ.self_of_nhds).1
      have hphiD : DifferentiableAt ℂ (C.phi j' j) (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j') :=
        (hInc.1.2.2.2.1 j' j).differentiableAt ((hInc.1.2.1 j' j).1.mem_nhds hmem')
      have hevEq : (fun y' : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y'.1 ab1 ab2 y'.2) j) =ᶠ[𝓝 y]
          fun y' => C.phi j' j (atlasCoord C.phi (C.Q y'.1 ab1 ab2 y'.2) j') := by
        filter_upwards [hNearJ', hyJ,
          hDiffJ'.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j' j).1.mem_nhds hmem')]
          with w hw1 _ hw3
        exact (d78_atlasInChart_of_trans hInc.1 hw1 hw3).2.symm
      exact (hphiD.comp y hDiffJ').congr_of_eventuallyEq hevEq
    filter_upwards [hNearJ.eventually_nhds, hNearDiffJ, hfst.eventually hxLift,
      d78_nhds_of_mem (hDiffJ.continuousAt.preimage_mem_nhds (hOopen.mem_nhds hmem))]
      with y hyJ hyDJ hyL hyO
    have hyO0 : y ∈ (fun y' : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y'.1 ab1 ab2 y'.2) j) ⁻¹' C.O j i := mem_of_mem_nhds hyO
    have hyI : AtlasInChart C.O (C.Q y.1 ab1 ab2 y.2) i :=
      (d78_atlasInChart_of_trans hInc.1 hyJ.self_of_nhds hyO0).1
    have hphiD : DifferentiableAt ℂ (C.phi j i) (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) :=
      (hInc.1.2.2.2.1 j i).differentiableAt (hOopen.mem_nhds hyO0)
    have hqEq : q =ᶠ[𝓝 y] fun y' => C.phi j i (atlasCoord C.phi (C.Q y'.1 ab1 ab2 y'.2) j) := by
      filter_upwards [hyJ, hyO] with w hw1 hw2
      exact (d78_atlasInChart_of_trans hInc.1 hw1 hw2).2.symm
    exact ⟨hyI, (hphiD.comp y hyDJ).congr_of_eventuallyEq hqEq, hyL.1 ab1 ab2 y.2 i hyI⟩
  obtain ⟨U, hUsub, hUopen, hUmem⟩ := mem_nhds_iff.mp hNearI
  have hqAn : ∀ k : Fin 5, AnalyticAt ℂ (fun y => q y k) (x, z) := fun k =>
    hOsg (MPt × (ℂ × ℂ)) U (fun y => q y k) hUopen
      (fun y hy => (differentiableAt_pi.mp (hUsub hy).2.1 k).differentiableWithinAt) (x, z) hUmem
  have htauAn : AnalyticAt ℂ tauF (x, z) :=
    hOsg (MPt × (ℂ × ℂ)) U tauF hUopen
      (fun y hy => (hUsub hy).2.2.differentiableWithinAt) (x, z) hUmem
  have hqAnVec : AnalyticAt ℂ q (x, z) := d78_analyticAt_pi hqAn
  have hjAAn : AnalyticAt ℂ jA (x, z) := hqAnVec.prod htauAn
  have hjAcd : ContDiffAt ℂ 2 jA (x, z) := hjAAn.contDiffAt
  have hL : HasFDerivAt jA ((fderiv ℂ q (x, z)).prod (fderiv ℂ tauF (x, z))) (x, z) :=
    (hUsub hUmem).2.1.hasFDerivAt.prodMk (hUsub hUmem).2.2.hasFDerivAt
  let M : (MPt × (ℂ × ℂ)) →L[ℂ] ((Fin 5 → ℂ) × ℂ) := (fderiv ℂ q (x, z)).prod (fderiv ℂ tauF (x, z))
  have hinj : Function.Injective M := by
    intro u v huv
    have hz : M (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hq0 : fderiv ℂ q (x, z) (u - v) = 0 := congrArg Prod.fst hz
    have ht0 : fderiv ℂ tauF (x, z) (u - v) = 0 := congrArg Prod.snd hz
    by_contra hne
    have hsubne : u - v ≠ 0 := sub_ne_zero.mpr hne
    exact hxLift.self_of_nhds.2.2.2.2 ab1 ab2 z i hi (u - v).1 (u - v).2 hq0 hsubne ht0
  have hsur : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := M.toLinearMap) d78_finrank_eq_six).mp hinj
  let el : (MPt × (ℂ × ℂ)) ≃L[ℂ] ((Fin 5 → ℂ) × ℂ) :=
    ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsur)
  have hdf : HasFDerivAt jA (el : _ →L[ℂ] _) (x, z) := by
    rw [show (el : _ →L[ℂ] _) = M from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hL
  have ht := hjAcd.hasStrictFDerivAt' hdf (by decide)
  let e := ht.toOpenPartialHomeomorph jA
  have hsrc : (x, z) ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  have htgt : jA (x, z) ∈ e.target := e.map_source hsrc
  have hsymm_cd : ContDiffAt ℂ 2 e.symm (jA (x, z)) := by
    apply e.contDiffAt_symm (f₀' := el) htgt
    · rw [show jA (x, z) = e (x, z) from rfl, e.left_inv hsrc]; exact hdf
    · rw [show jA (x, z) = e (x, z) from rfl, e.left_inv hsrc]; exact hjAcd
  have hsymm_ev : ∀ᶠ u in 𝓝 (jA (x, z)), DifferentiableAt ℂ e.symm u :=
    (hsymm_cd.eventually (by simp)).mono fun u hu => hu.differentiableAt (by simp)
  obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp hsymm_ev
  refine ⟨hqAn, htauAn, e, hsrc, fun _ => rfl, hjAcd, hsymm_cd, ?_, ?_, ?_⟩
  · intro p
    exact hOsg ((Fin 5 → ℂ) × ℂ) V (fun u => (e.symm u).1 p) hVopen
      (fun u hu => (differentiableAt_pi.mp (differentiableAt_fst.comp u (hVsub hu)) p).differentiableWithinAt)
      (jA (x, z)) hVmem
  · exact hOsg ((Fin 5 → ℂ) × ℂ) V (fun u => (e.symm u).2.1) hVopen
      (fun u hu => (differentiableAt_fst.comp u (differentiableAt_snd.comp u (hVsub hu))).differentiableWithinAt)
      (jA (x, z)) hVmem
  · exact hOsg ((Fin 5 → ℂ) × ℂ) V (fun u => (e.symm u).2.2) hVopen
      (fun u hu => (differentiableAt_snd.comp u (differentiableAt_snd.comp u (hVsub hu))).differentiableWithinAt)
      (jA (x, z)) hVmem

/-- Null vector dual to `nullDir (ab1, ab2) z` under `FixedTangent.metric`. -/
private def d78_nullDual (ab1 ab2 : Bool) (z : ℂ × ℂ) : MPt :=
  FixedTangent.metric.mulVec (nullDir (ab1, ab2) z)

private lemma d78_metricPair_nullDual (ab1 ab2 : Bool) (z : ℂ × ℂ) (u : MPt) :
    metricPair FixedTangent.metric (d78_nullDual ab1 ab2 z) u =
      ∑ p : Index, nullDir (ab1, ab2) z p * u p := by
  unfold metricPair d78_nullDual
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ p : Index, (∑ q : Index, FixedTangent.metric p q * nullDir (ab1, ab2) z q) *
        (∑ r : Index, FixedTangent.metric p r * u r)
      = ∑ q : Index, ∑ r : Index,
          (∑ p : Index, FixedTangent.metric q p * FixedTangent.metric p r) *
            nullDir (ab1, ab2) z q * u r := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [FixedTangent.metric_symmetric p q]; ring
    _ = ∑ q : Index, ∑ r : Index, (if q = r then (1 : ℂ) else 0) *
          nullDir (ab1, ab2) z q * u r := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
        have hmul : (∑ p : Index, FixedTangent.metric q p * FixedTangent.metric p r) =
            (1 : Matrix Index Index ℂ) q r := by
          change (FixedTangent.metric * FixedTangent.metric) q r = _
          rw [FixedTangent.metric_mul_self]
        rw [hmul, Matrix.one_apply]
    _ = ∑ p : Index, nullDir (ab1, ab2) z p * u p := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma d78_nullDual_scale1 (b : Bool) (z : ℂ × ℂ) (hz1 : z.1 ≠ 0) :
    d78_nullDual false b z = z.1 • d78_nullDual true b (z.1⁻¹, z.2) := by
  have hdir : nullDir (false, b) z = z.1 • nullDir (true, b) (z.1⁻¹, z.2) := by
    funext ⟨a, c⟩
    fin_cases a <;>
      simp only [nullDir, p1Spinor, p1Hat, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ite_true, ite_false, Bool.false_eq_true]
    · field_simp [hz1]
    · ring
  unfold d78_nullDual
  rw [hdir, Matrix.mulVec_smul]

private lemma d78_nullDual_scale2 (a : Bool) (z : ℂ × ℂ) (hz2 : z.2 ≠ 0) :
    d78_nullDual a false z = z.2 • d78_nullDual a true (z.1, z.2⁻¹) := by
  have hdir : nullDir (a, false) z = z.2 • nullDir (a, true) (z.1, z.2⁻¹) := by
    funext ⟨c, b⟩
    fin_cases b <;>
      simp only [nullDir, p1Spinor, p1Hat, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ite_true, ite_false, Bool.false_eq_true]
    · field_simp [hz2]
    · ring
  unfold d78_nullDual
  rw [hdir, Matrix.mulVec_smul]

private lemma d78_nullDual_jet_ker (ab1 ab2 : Bool) (z : ℂ × ℂ) (u : MPt)
    (h0 : ∑ p : Index, nullDir (ab1, ab2) z p * u p = 0)
    (h1 : ∀ t : ℂ × ℂ, fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z t = 0) :
    ∃ c0 : ℂ, u = c0 • d78_nullDual ab1 ab2 z := by
  have hfd1 : ∀ z' : ℂ × ℂ,
      (∑ p : Index, nullDir (ab1, ab2) z' p * u p) =
        u (p1Hat ab1, p1Hat ab2) +
        z'.2 * u (p1Hat ab1, p1Other ab2) +
        z'.1 * u (p1Other ab1, p1Hat ab2) +
        z'.1 * z'.2 * u (p1Other ab1, p1Other ab2) := by
    intro z'
    cases ab1 <;> cases ab2 <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, nullDir, p1Spinor, p1Hat, p1Other] <;> ring
  have hDeriv1 : u (p1Other ab1, p1Hat ab2) + z.2 * u (p1Other ab1, p1Other ab2) = 0 := by
    have heq : (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) =
        fun z' => u (p1Hat ab1, p1Hat ab2) + z'.2 * u (p1Hat ab1, p1Other ab2) +
          z'.1 * u (p1Other ab1, p1Hat ab2) + z'.1 * z'.2 * u (p1Other ab1, p1Other ab2) :=
      funext hfd1
    have hd : HasDerivAt (fun s : ℂ => ∑ p : Index, nullDir (ab1, ab2) (z.1 + s, z.2) p * u p)
        (u (p1Other ab1, p1Hat ab2) + z.2 * u (p1Other ab1, p1Other ab2)) 0 := by
      simp_rw [hfd1]
      have hlin : (fun s : ℂ => u (p1Hat ab1, p1Hat ab2) + z.2 * u (p1Hat ab1, p1Other ab2) +
            (z.1 + s) * u (p1Other ab1, p1Hat ab2) + (z.1 + s) * z.2 * u (p1Other ab1, p1Other ab2)) =
          fun s => (u (p1Hat ab1, p1Hat ab2) + z.2 * u (p1Hat ab1, p1Other ab2) +
            z.1 * u (p1Other ab1, p1Hat ab2) + z.1 * z.2 * u (p1Other ab1, p1Other ab2)) +
            (u (p1Other ab1, p1Hat ab2) + z.2 * u (p1Other ab1, p1Other ab2)) * s := by
        funext s; ring
      rw [hlin]
      exact (((hasDerivAt_id (0 : ℂ)).const_mul _).const_add _).congr_deriv (mul_one _)
    have hcomp : HasDerivAt (fun s : ℂ => ∑ p : Index, nullDir (ab1, ab2) (z.1 + s, z.2) p * u p)
        (fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z (1, 0)) 0 := by
      have hdiff : DifferentiableAt ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z := by
        rw [heq]
        exact (((differentiableAt_const _).add (differentiableAt_snd.mul (differentiableAt_const _))).add
          (differentiableAt_fst.mul (differentiableAt_const _))).add
          ((differentiableAt_fst.mul differentiableAt_snd).mul (differentiableAt_const _))
      have hpath : HasDerivAt (fun s : ℂ => (z.1 + s, z.2)) ((1 : ℂ), (0 : ℂ)) 0 :=
        d78_hasDerivAt_prodMk ((hasDerivAt_id (0 : ℂ)).const_add z.1) (hasDerivAt_const 0 z.2)
      have h0eq : (z.1 + (0 : ℂ), z.2) = z := by ext <;> simp
      have hdiff0 : HasFDerivAt (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p)
          (fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z) (z.1 + 0, z.2) := by
        rw [h0eq]; exact hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt (0 : ℂ) hpath
    have heq0 := hd.unique hcomp
    rw [h1 (1, 0)] at heq0
    exact heq0
  have hDeriv2 : u (p1Hat ab1, p1Other ab2) + z.1 * u (p1Other ab1, p1Other ab2) = 0 := by
    have heq : (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) =
        fun z' => u (p1Hat ab1, p1Hat ab2) + z'.2 * u (p1Hat ab1, p1Other ab2) +
          z'.1 * u (p1Other ab1, p1Hat ab2) + z'.1 * z'.2 * u (p1Other ab1, p1Other ab2) :=
      funext hfd1
    have hd : HasDerivAt (fun s : ℂ => ∑ p : Index, nullDir (ab1, ab2) (z.1, z.2 + s) p * u p)
        (u (p1Hat ab1, p1Other ab2) + z.1 * u (p1Other ab1, p1Other ab2)) 0 := by
      simp_rw [hfd1]
      have hlin : (fun s : ℂ => u (p1Hat ab1, p1Hat ab2) + (z.2 + s) * u (p1Hat ab1, p1Other ab2) +
            z.1 * u (p1Other ab1, p1Hat ab2) + z.1 * (z.2 + s) * u (p1Other ab1, p1Other ab2)) =
          fun s => (u (p1Hat ab1, p1Hat ab2) + z.2 * u (p1Hat ab1, p1Other ab2) +
            z.1 * u (p1Other ab1, p1Hat ab2) + z.1 * z.2 * u (p1Other ab1, p1Other ab2)) +
            (u (p1Hat ab1, p1Other ab2) + z.1 * u (p1Other ab1, p1Other ab2)) * s := by
        funext s; ring
      rw [hlin]
      exact (((hasDerivAt_id (0 : ℂ)).const_mul _).const_add _).congr_deriv (mul_one _)
    have hcomp : HasDerivAt (fun s : ℂ => ∑ p : Index, nullDir (ab1, ab2) (z.1, z.2 + s) p * u p)
        (fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z (0, 1)) 0 := by
      have hdiff : DifferentiableAt ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z := by
        rw [heq]
        exact (((differentiableAt_const _).add (differentiableAt_snd.mul (differentiableAt_const _))).add
          (differentiableAt_fst.mul (differentiableAt_const _))).add
          ((differentiableAt_fst.mul differentiableAt_snd).mul (differentiableAt_const _))
      have hpath : HasDerivAt (fun s : ℂ => (z.1, z.2 + s)) ((0 : ℂ), (1 : ℂ)) 0 :=
        d78_hasDerivAt_prodMk (hasDerivAt_const 0 z.1) ((hasDerivAt_id (0 : ℂ)).const_add z.2)
      have h0eq : (z.1, z.2 + (0 : ℂ)) = z := by ext <;> simp
      have hdiff0 : HasFDerivAt (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p)
          (fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z) (z.1, z.2 + 0) := by
        rw [h0eq]; exact hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt (0 : ℂ) hpath
    have heq0 := hd.unique hcomp
    rw [h1 (0, 1)] at heq0
    exact heq0
  rw [hfd1 z] at h0
  have hu10 : u (p1Other ab1, p1Hat ab2) = -z.2 * u (p1Other ab1, p1Other ab2) := by
    linear_combination hDeriv1
  have hu01 : u (p1Hat ab1, p1Other ab2) = -z.1 * u (p1Other ab1, p1Other ab2) := by
    linear_combination hDeriv2
  have hu00 : u (p1Hat ab1, p1Hat ab2) = z.1 * z.2 * u (p1Other ab1, p1Other ab2) := by
    linear_combination h0 - z.2 * hDeriv2 - z.1 * hDeriv1
  let sgn : ℂ := (if ab1 then -1 else 1) * (if ab2 then -1 else 1)
  refine ⟨sgn * u (p1Other ab1, p1Other ab2), ?_⟩
  funext ⟨p1, p2⟩
  cases ab1 <;> cases ab2 <;>
    simp only [p1Hat, p1Other, ite_true, ite_false, Bool.false_eq_true] at hu10 hu01 hu00 <;>
    fin_cases p1 <;> fin_cases p2 <;>
    simp only [d78_nullDual, sgn, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower,
      nullDir, p1Spinor, p1Hat, p1Other, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      ite_true, ite_false, Bool.false_eq_true] <;>
    first
    | (rw [hu00]; ring)
    | (rw [hu01]; ring)
    | (rw [hu10]; ring)
    | ring


private lemma d78_analyticAt_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (v : E) :
    AnalyticAt ℂ (fun y => fderiv ℂ f y v) x := by
  have h1 : AnalyticAt ℂ (fderiv ℂ f) x := hf.fderiv
  have h2 : AnalyticAt ℂ (ContinuousLinearMap.apply ℂ F v) (fderiv ℂ f x) :=
    (ContinuousLinearMap.apply ℂ F v).analyticAt _
  exact h2.comp h1

private lemma d78_derived_metric_exists_and_unique
    (hOsg : T_holo_osgood) (hSegre : T_4_3_sky_segre_frame) (hKodJet : T_4_3_kodaira_jet)
    (hGlue : T_4_3_sky_glue) (hO00 : T_p1p1_section_O00_vec)
    {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a)
    (hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau)
    (hMark0 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
        ∀ u : MPt, affineVerticalPairing C 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u) :
    (∃ g : MetricField, CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric) ∧
    (∀ g1 g2 : MetricField, CalibratedAffineRecovers C g1 → CalibratedAffineRecovers C g2 →
      g1 =ᶠ[𝓝 (0 : MPt)] g2) := by
  have hLocAll := d78_local_jA_inv hOsg C hInc hLift
  obtain ⟨W_inc, hW_inc, hWhol⟩ := hInc.2.2.1
  -- Step 1: At every `x` near `0`, produce a symmetric nondegenerate matrix `gx` realizing `affineVerticalPairing`
  have hPointwise : ∀ᶠ x in 𝓝 (0 : MPt),
      ∃ gx : Matrix Index Index ℂ,
        (∀ p q : Index, gx p q = gx q p) ∧ gx.det ≠ 0 ∧
        ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
          ∀ (v : MPt) (w : ℂ × ℂ),
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
            ∀ u : MPt, metricPair gx v u = affineVerticalPairing C x ab1 ab2 z i v w u := by
    filter_upwards [hInc.2.2.2.eventually_nhds, hLift.eventually_nhds, hLocAll, d78_nhds_of_mem hW_inc]
      with x hxSkyEv hxLiftEv hxLoc hxW
    have hxSky : IsSkyAt C.O C.phi C.alpha C.c C.Q x := hxSkyEv.self_of_nhds
    have hxLift := hxLiftEv.self_of_nhds
    obtain ⟨L, s, hsSec, hsNz, hsKod⟩ := hSegre ι C.O C.phi C.alpha C.c C.Q x hxSky
    -- Helper: at any `(ab1, ab2, z, i)` in chart, extract the unique unit-τ kernel vector `(v, w)` and its `d78_nullDual` scalar
    have hUnitKer : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
        ∃ (v : MPt) (w : ℂ × ℂ) (c0 : ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 ∧
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) = 1 ∧
          c0 ≠ 0 ∧ L.symm v = c0 • d78_nullDual ab1 ab2 z ∧
          ∀ (v' : MPt) (w' : ℂ × ℂ),
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v', w') = 0 →
            (v', w') = (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v', w')) • (v, w) := by
      intro ab1 ab2 z i hi
      obtain ⟨hqAn, htauAn, e, hsrc, heq, hcd, hsymm_cd, _, _, _⟩ := hxLoc ab1 ab2 z i hi
      let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
      let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
      let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
      have heq' : ∀ y, e y = jA y := heq
      let vw : MPt × (ℂ × ℂ) := fderiv ℂ e.symm (jA (x, z)) (0, 1)
      have hcomp_id : (jA ∘ e.symm) =ᶠ[𝓝 (jA (x, z))] id := by
        have htgt : jA (x, z) ∈ e.target := by rw [← heq' (x, z)]; exact e.map_source hsrc
        filter_upwards [e.open_target.mem_nhds htgt] with u hu
        show jA (e.symm u) = u
        rw [← heq' (e.symm u)]
        exact e.right_inv hu
      have hdiff_jA : DifferentiableAt ℂ jA (x, z) := by
        have heq_f : jA = fun y => e y := funext fun y => (heq' y).symm
        rw [heq_f]; exact hcd.differentiableAt (by simp)
      have hdiff_symm : DifferentiableAt ℂ e.symm (jA (x, z)) := hsymm_cd.differentiableAt (by simp)
      have hfd_comp : fderiv ℂ jA (x, z) vw = (0, 1) := by
        have h1 : fderiv ℂ (jA ∘ e.symm) (jA (x, z)) (0, 1) = (0, 1) := by
          rw [hcomp_id.fderiv_eq, fderiv_id]; rfl
        have hleft : e.symm (jA (x, z)) = (x, z) := by rw [← heq' (x, z)]; exact e.left_inv hsrc
        have h2 : fderiv ℂ (jA ∘ e.symm) (jA (x, z)) =
            (fderiv ℂ jA (e.symm (jA (x, z)))).comp (fderiv ℂ e.symm (jA (x, z))) :=
          fderiv_comp (jA (x, z)) (by rwa [hleft]) hdiff_symm
        rw [hleft] at h2
        rw [h2] at h1
        exact h1
      have hqDiff : DifferentiableAt ℂ q (x, z) := (d78_analyticAt_pi hqAn).differentiableAt
      have htauDiff : DifferentiableAt ℂ tauF (x, z) := htauAn.differentiableAt
      have hjA_fd : fderiv ℂ jA (x, z) = (fderiv ℂ q (x, z)).prod (fderiv ℂ tauF (x, z)) :=
        (hqDiff.hasFDerivAt.prodMk htauDiff.hasFDerivAt).fderiv
      rw [hjA_fd] at hfd_comp
      have hq0 : fderiv ℂ q (x, z) vw = 0 := congrArg Prod.fst hfd_comp
      have htau1 : fderiv ℂ tauF (x, z) vw = 1 := congrArg Prod.snd hfd_comp
      -- Apply T_4_3_kodaira_jet to `(vw.1, vw.2)`
      have hqcd : ContDiffAt ℂ 2 q (x, z) := (d78_analyticAt_pi hqAn).contDiffAt
      have hmemU : q (x, z) ∈ C.U i := d78_atlasCoord_mem_U hInc.1 hi
      have halphaD : DifferentiableAt ℂ (C.alpha i) (q (x, z)) :=
        (hInc.2.1.2.1 i).differentiableAt ((hInc.1.1 i).mem_nhds hmemU)
      have hLegEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), ∀ w' : ℂ × ℂ,
          C.alpha i (q p) (fderiv ℂ q p (0, w')) = 0 := by
        have hfst : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuous_fst.continuousAt.tendsto
        have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), AtlasInChart C.O (C.Q p.1 ab1 ab2 p.2) i := by
          obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol ab1 ab2 (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
          have hmemJI : atlasCoord C.phi (C.Q x ab1 ab2 z) j ∈ C.O j i :=
            (d78_atlasCoord_overlap hInc.1 hNearJ.self_of_nhds hi).1
          filter_upwards [hNearJ, hDiffJ.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j i).1.mem_nhds hmemJI)]
            with p hp1 hp2
          exact (d78_atlasInChart_of_trans hInc.1 hp1 hp2).1
        filter_upwards [hfst.eventually hxSkyEv, hInEv, (hqcd.eventually (by simp))] with p hpSky hpIn hpCd
        intro w'
        have hcomp : fderiv ℂ (fun z' => q (p.1, z')) p.2 w' = fderiv ℂ q p (0, w') := by
          have h1 : HasFDerivAt (fun z' : ℂ × ℂ => (p.1, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) p.2 :=
            (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
          have h2 := (hpCd.differentiableAt (by simp)).hasFDerivAt.comp p.2 h1
          exact congrArg (fun f => f w') h2.fderiv
        rw [← hcomp]
        exact hpSky.2.2.1 ab1 ab2 p.2 i hpIn w'
      have hKJ := hKodJet q (C.alpha i) x z vw.1 vw.2 hqcd halphaD hLegEv hq0
      have hInZ : ∀ᶠ z' : ℂ × ℂ in 𝓝 z, AtlasInChart C.O (C.Q x ab1 ab2 z') i := by
        obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol ab1 ab2 (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
        have hmemJI : atlasCoord C.phi (C.Q x ab1 ab2 z) j ∈ C.O j i :=
          (d78_atlasCoord_overlap hInc.1 hNearJ.self_of_nhds hi).1
        have hIncl : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hIncl.tendsto.eventually hNearJ,
          hIncl.tendsto.eventually (hDiffJ.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j i).1.mem_nhds hmemJI))]
          with z' hz1 hz2
        exact (d78_atlasInChart_of_trans hInc.1 hz1 hz2).1
      have hEqKod : (fun z' => C.alpha i (q (x, z')) (fderiv ℂ (fun x' => q (x', z')) x vw.1)) =ᶠ[𝓝 z]
          fun z' => s ab1 ab2 z' i * ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p := by
        filter_upwards [hInZ] with z' hz'
        have hsk := hsKod (L.symm vw.1) ab1 ab2 z' i hz'
        rw [LinearEquiv.apply_symm_apply] at hsk
        exact hsk
      have hs0 : s ab1 ab2 z i ≠ 0 := hsNz ab1 ab2 z i hi
      have hval0 : ∑ p : Index, nullDir (ab1, ab2) z p * L.symm vw.1 p = 0 := by
        have h0' := hKJ.1
        have h0eq : C.alpha i (q (x, z)) (fderiv ℂ (fun x' => q (x', z)) x vw.1) =
            s ab1 ab2 z i * ∑ p : Index, nullDir (ab1, ab2) z p * L.symm vw.1 p := hEqKod.self_of_nhds
        rw [h0eq] at h0'
        exact (mul_eq_zero.mp h0').resolve_left hs0
      have hderiv0 : ∀ t : ℂ × ℂ,
          fderiv ℂ (fun z' => ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z t = 0 := by
        intro t
        have hdt := hKJ.2 t
        rw [hEqKod.fderiv_eq] at hdt
        have hsDiff : DifferentiableAt ℂ (fun z' => s ab1 ab2 z' i) z :=
          (hsSec.1 ab1 ab2 i).differentiableAt (by
            obtain ⟨U', hU's, hU'o, hU'm⟩ := mem_nhds_iff.mp hInZ
            exact Filter.mem_of_superset (hU'o.mem_nhds hU'm) hU's)
        have hlinDiff : DifferentiableAt ℂ (fun z' => ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z := by
          refine DifferentiableAt.fun_sum fun p _ => DifferentiableAt.mul ?_ (differentiableAt_const _)
          unfold nullDir p1Spinor
          refine DifferentiableAt.mul ?_ ?_
          · by_cases h1 : p.1 = p1Hat ab1
            · simp only [h1, ite_true]; exact differentiableAt_const _
            · simp only [h1, ite_false]; exact differentiableAt_fst
          · by_cases h2 : p.2 = p1Hat ab2
            · simp only [h2, ite_true]; exact differentiableAt_const _
            · simp only [h2, ite_false]; exact differentiableAt_snd
        have hmul : fderiv ℂ (fun z' => s ab1 ab2 z' i * ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z =
            s ab1 ab2 z i • fderiv ℂ (fun z' => ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z +
            (∑ p : Index, nullDir (ab1, ab2) z p * L.symm vw.1 p) • fderiv ℂ (fun z' => s ab1 ab2 z' i) z :=
          (hsDiff.hasFDerivAt.mul hlinDiff.hasFDerivAt).fderiv
        rw [hmul] at hdt
        change s ab1 ab2 z i * fderiv ℂ (fun z' => ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z t +
            (∑ p : Index, nullDir (ab1, ab2) z p * L.symm vw.1 p) * fderiv ℂ (fun z' => s ab1 ab2 z' i) z t = 0 at hdt
        rw [hval0, zero_mul, add_zero] at hdt
        exact (mul_eq_zero.mp hdt).resolve_left hs0
      obtain ⟨c0, hc0eq⟩ := d78_nullDual_jet_ker ab1 ab2 z (L.symm vw.1) hval0 hderiv0
      have hc0ne : c0 ≠ 0 := by
        intro hc0z
        rw [hc0z, zero_smul] at hc0eq
        have hv0 : vw.1 = 0 := by
          have := congrArg L hc0eq
          simpa using this
        have hw0 : vw.2 = 0 := by
          have hq0' : fderiv ℂ (fun z' => q (x, z')) z vw.2 = 0 := by
            have h1 : HasFDerivAt (fun z' : ℂ × ℂ => (x, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) z :=
              (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
            have h2 := hqDiff.hasFDerivAt.comp z h1
            have h3 : fderiv ℂ (fun z' => q (x, z')) z vw.2 = fderiv ℂ q (x, z) (0, vw.2) :=
              congrArg (fun f => f vw.2) h2.fderiv
            have hvw_eq : ((0 : MPt), vw.2) = vw := Prod.ext hv0.symm rfl
            rw [h3, hvw_eq]
            exact hq0
          have hinj := hxSky.2.1.2 ab1 ab2 z i hi
          have h00 : fderiv ℂ (fun z' => q (x, z')) z 0 = 0 := map_zero _
          exact hinj (hq0'.trans h00.symm)
        have hvw0 : vw = 0 := Prod.ext hv0 hw0
        rw [hvw0, map_zero] at htau1
        exact zero_ne_one htau1
      refine ⟨vw.1, vw.2, c0, hq0, htau1, hc0ne, hc0eq, ?_⟩
      intro v' w' hq'
      let tval := fderiv ℂ tauF (x, z) (v', w')
      let diff : MPt × (ℂ × ℂ) := (v', w') - tval • vw
      have hq'' : fderiv ℂ q (x, z) (v', w') = 0 := hq'
      have hqDiff0 : fderiv ℂ q (x, z) diff = 0 := by
        simp only [diff, map_sub, map_smul, hq'', hq0, smul_zero, sub_zero]
      have htauDiff0 : fderiv ℂ tauF (x, z) diff = 0 := by
        simp only [diff, tval, map_sub, map_smul, htau1, smul_eq_mul, mul_one, sub_self]
      have hdiff0 : diff = 0 := by
        by_contra hne
        exact hxLift.2.2.2.2 ab1 ab2 z i hi diff.1 diff.2 hqDiff0 hne htauDiff0
      exact sub_eq_zero.mp hdiff0
    -- Define the chart-local ratio `μ(ab1, ab2, z, i) := s / c0`
    let ratio : Bool → Bool → (ℂ × ℂ) → ι → (Fin 1 → ℂ) := fun ab1 ab2 z i _ => by
      classical
      exact if h : AtlasInChart C.O (C.Q x ab1 ab2 z) i then
        s ab1 ab2 z i / (hUnitKer ab1 ab2 z i h).choose_spec.choose_spec.choose
      else 0
    have hRatioEq : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι) (hi : AtlasInChart C.O (C.Q x ab1 ab2 z) i)
        (v : MPt) (w : ℂ × ℂ) (c0 : ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) = 1 →
        L.symm v = c0 • d78_nullDual ab1 ab2 z →
        ratio ab1 ab2 z i 0 = s ab1 ab2 z i / c0 := by
      intro ab1 ab2 z i hi v w c0 hq0 htau1 hLvw
      classical
      simp only [ratio, hi, ↓reduceDIte]
      have hch := (hUnitKer ab1 ab2 z i hi).choose_spec.choose_spec.choose_spec
      have heq_vw := hch.2.2.2.2 v w hq0
      rw [htau1, one_smul] at heq_vw
      have hv_eq : v = (hUnitKer ab1 ab2 z i hi).choose := congrArg Prod.fst heq_vw
      have hnd_ne : d78_nullDual ab1 ab2 z ≠ 0 := by
        intro h0
        let eHat : MPt := Pi.single (p1Hat ab1, p1Hat ab2) 1
        have hmp := d78_metricPair_nullDual ab1 ab2 z eHat
        rw [h0] at hmp
        have h0' : (0 : ℂ) = ∑ p : Index, nullDir (ab1, ab2) z p * eHat p := by
          simpa [metricPair] using hmp
        have h1' : (∑ p : Index, nullDir (ab1, ab2) z p * eHat p) = 1 := by
          rw [Finset.sum_eq_single (p1Hat ab1, p1Hat ab2)]
          · simp [eHat, nullDir, p1Spinor]
          · intro b _ hb; simp [eHat, Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1'] at h0'
        exact zero_ne_one h0'
      have hc_eq : c0 = (hUnitKer ab1 ab2 z i hi).choose_spec.choose_spec.choose := by
        rw [hv_eq, hch.2.2.2.1] at hLvw
        exact (smul_left_injective ℂ hnd_ne) hLvw.symm
      rw [hc_eq]
    -- Show `ratio` is chart-independent
    have hRatioChart : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
        AtlasInChart C.O (C.Q x ab1 ab2 z) i → AtlasInChart C.O (C.Q x ab1 ab2 z) j →
        ratio ab1 ab2 z i = ratio ab1 ab2 z j := by
      intro ab1 ab2 z i j hi hj
      funext idx; fin_cases idx
      obtain ⟨v, w, c0, hq0, htau1, _, hLv, _⟩ := hUnitKer ab1 ab2 z i hi
      have hmemO : atlasCoord C.phi (C.Q x ab1 ab2 z) i ∈ C.O i j :=
        (d78_atlasCoord_overlap hInc.1 hi hj).1
      have hcij_ne : C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i) ≠ 0 :=
        d78_atlas_c_ne_zero hInc.1 hInc.2.1 hmemO
      have hInIJ : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z),
          AtlasInChart C.O (C.Q y.1 ab1 ab2 y.2) i ∧ AtlasInChart C.O (C.Q y.1 ab1 ab2 y.2) j := by
        obtain ⟨k, hNearK, hDiffK⟩ := hWhol ab1 ab2 (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
        have hmemKI : atlasCoord C.phi (C.Q x ab1 ab2 z) k ∈ C.O k i :=
          (d78_atlasCoord_overlap hInc.1 hNearK.self_of_nhds hi).1
        have hmemKJ : atlasCoord C.phi (C.Q x ab1 ab2 z) k ∈ C.O k j :=
          (d78_atlasCoord_overlap hInc.1 hNearK.self_of_nhds hj).1
        filter_upwards [hNearK,
          hDiffK.continuousAt.preimage_mem_nhds ((hInc.1.2.1 k i).1.mem_nhds hmemKI),
          hDiffK.continuousAt.preimage_mem_nhds ((hInc.1.2.1 k j).1.mem_nhds hmemKJ)] with y hy1 hy2 hy3
        exact ⟨(d78_atlasInChart_of_trans hInc.1 hy1 hy2).1, (d78_atlasInChart_of_trans hInc.1 hy1 hy3).1⟩
      have hqJ_eq : (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) =ᶠ[𝓝 (x, z)]
          fun y => C.phi i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) := by
        filter_upwards [hInIJ] with y ⟨hyi, hyj⟩
        exact (d78_atlasCoord_overlap hInc.1 hyi hyj).2.symm
      have htauJ_eq : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 j) =ᶠ[𝓝 (x, z)]
          fun y => (C.c i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i))⁻¹ * C.tau y.1 ab1 ab2 y.2 i +
            C.a i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) := by
        have hfst : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuous_fst.continuousAt.tendsto
        filter_upwards [hInIJ, hfst.eventually hxLiftEv] with y ⟨hyi, hyj⟩ hyL
        exact hyL.2.2.2.1 ab1 ab2 y.2 i j hyi hyj
      obtain ⟨hqIAn, htauIAn, _, _, _, _, _, _, _, _⟩ := hxLoc ab1 ab2 z i hi
      have hqID : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) :=
        (d78_analyticAt_pi hqIAn).differentiableAt
      have htauID : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) :=
        htauIAn.differentiableAt
      have hphiD : DifferentiableAt ℂ (C.phi i j) (atlasCoord C.phi (C.Q x ab1 ab2 z) i) :=
        (hInc.1.2.2.2.1 i j).differentiableAt ((hInc.1.2.1 i j).1.mem_nhds hmemO)
      have hcD : DifferentiableAt ℂ (C.c i j) (atlasCoord C.phi (C.Q x ab1 ab2 z) i) :=
        (hInc.2.1.1.1 i j).differentiableAt ((hInc.1.2.1 i j).1.mem_nhds hmemO)
      have haD : DifferentiableAt ℂ (C.a i j) (atlasCoord C.phi (C.Q x ab1 ab2 z) i) :=
        (hTor.1 i j).differentiableAt ((hInc.1.2.1 i j).1.mem_nhds hmemO)
      have hqJ0 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) (x, z)
          (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i) • v,
            C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i) • w) = 0 := by
        have hcomp : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.phi i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)) (x, z) =
            (fderiv ℂ (C.phi i j) (atlasCoord C.phi (C.Q x ab1 ab2 z) i)).comp
              (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z)) :=
          (hphiD.hasFDerivAt.comp (x, z) hqID.hasFDerivAt).fderiv
        rw [hqJ_eq.fderiv_eq, hcomp]
        change fderiv ℂ (C.phi i j) _ (fderiv ℂ _ (x, z) (C.c i j _ • (v, w))) = 0
        rw [map_smul, hq0, smul_zero, map_zero]
      have htauJ1 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 j) (x, z)
          (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i) • v,
            C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i) • w) = 1 := by
        rw [htauJ_eq.fderiv_eq]
        have hcInvD : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => (C.c i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i))⁻¹) (x, z) :=
          (hcD.comp (x, z) hqID).inv hcij_ne
        have haCompD : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.a i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)) (x, z) :=
          haD.comp (x, z) hqID
        have hf : fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
            (C.c i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i))⁻¹ * C.tau y.1 ab1 ab2 y.2 i +
              C.a i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)) (x, z) =
            (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i))⁻¹ •
              fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) +
            C.tau x ab1 ab2 z i •
              fderiv ℂ (fun y : MPt × (ℂ × ℂ) => (C.c i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i))⁻¹) (x, z) +
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.a i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)) (x, z) :=
          ((hcInvD.hasFDerivAt.mul htauID.hasFDerivAt).add haCompD.hasFDerivAt).fderiv
        rw [hf]
        have hcomp_c : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => (C.c i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i))⁻¹) (x, z) (v, w) = 0 := by
          have h1 : DifferentiableAt ℂ (fun z' : Fin 5 → ℂ => (C.c i j z')⁻¹) (atlasCoord C.phi (C.Q x ab1 ab2 z) i) :=
            hcD.fun_inv hcij_ne
          have h1' := h1.hasFDerivAt.comp (x, z) hqID.hasFDerivAt
          have h2 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => (C.c i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i))⁻¹) (x, z) =
              (fderiv ℂ (fun z' : Fin 5 → ℂ => (C.c i j z')⁻¹) (atlasCoord C.phi (C.Q x ab1 ab2 z) i)).comp
                (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z)) :=
            h1'.fderiv
          rw [h2]; simp [hq0]
        have hcomp_a : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.a i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)) (x, z) (v, w) = 0 := by
          have h2 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.a i j (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)) (x, z) =
              (fderiv ℂ (C.a i j) (atlasCoord C.phi (C.Q x ab1 ab2 z) i)).comp
                (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z)) :=
            (haD.hasFDerivAt.comp (x, z) hqID.hasFDerivAt).fderiv
          rw [h2]; simp [hq0]
        change (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i))⁻¹ * fderiv ℂ _ (x, z) (C.c i j _ • (v, w)) +
            C.tau x ab1 ab2 z i * fderiv ℂ _ (x, z) (C.c i j _ • (v, w)) +
            fderiv ℂ _ (x, z) (C.c i j _ • (v, w)) = 1
        simp only [map_smul, smul_eq_mul, htau1, hcomp_c, hcomp_a, mul_zero, add_zero, mul_one]
        exact inv_mul_cancel₀ hcij_ne
      rw [hRatioEq ab1 ab2 z i hi v w c0 hq0 htau1 hLv,
        hRatioEq ab1 ab2 z j hj (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i) • v)
          (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i) • w)
          (C.c i j (atlasCoord C.phi (C.Q x ab1 ab2 z) i) * c0) hqJ0 htauJ1
          (by rw [map_smul, hLv, smul_smul]),
        hsSec.2.1 ab1 ab2 z i j hi hj, mul_div_mul_left _ _ hcij_ne]
    -- Show `ratio` is locally holomorphic in `z` at every point
    have hRatioHolo : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : ι,
        (∀ᶠ z' in 𝓝 z, AtlasInChart C.O (C.Q x ab1 ab2 z') j) ∧
        DifferentiableAt ℂ (fun z' => ratio ab1 ab2 z' j) z := by
      intro ab1 ab2 z
      obtain ⟨j, hNearJ, _⟩ := hWhol ab1 ab2 (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
      have hIncl : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z :=
        continuousAt_const.prodMk continuousAt_id
      have hInZ : ∀ᶠ z' in 𝓝 z, AtlasInChart C.O (C.Q x ab1 ab2 z') j :=
        hIncl.tendsto.eventually hNearJ
      have hj : AtlasInChart C.O (C.Q x ab1 ab2 z) j := hInZ.self_of_nhds
      obtain ⟨hqAn, htauAn, e, hsrc, heq, hcd, hsymm_cd, hsymm1An, _, _⟩ := hxLoc ab1 ab2 z j hj
      let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ :=
        fun y => (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j, C.tau y.1 ab1 ab2 y.2 j)
      have heq' : ∀ y, e y = jA y := heq
      let vF : ℂ × ℂ → MPt := fun z' => fderiv ℂ (fun u => (e.symm u).1) (jA (x, z')) (0, 1)
      let p0 : Index := (p1Other ab1, p1Other ab2)
      -- At `p0`, `d78_nullDual ab1 ab2 z' p0 = ±1 ≠ 0` (independent of `z'`!)
      have hnd_p0 : ∀ z' : ℂ × ℂ, d78_nullDual ab1 ab2 z' (p1Hat ab1, p1Hat ab2) =
          (if ab1 then -1 else 1) * (if ab2 then -1 else 1) * (z'.1 * z'.2) ∧
          d78_nullDual ab1 ab2 z' p0 = (if ab1 then -1 else 1) * (if ab2 then -1 else 1) := by
        intro z'
        constructor <;> (
          cases ab1 <;> cases ab2 <;>
          simp [p0, d78_nullDual, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            FixedTangent.metric, FixedTangent.epsilonLower, nullDir, p1Spinor, p1Hat, p1Other])
      let sgn : ℂ := (if ab1 then -1 else 1) * (if ab2 then -1 else 1)
      have hsgn_ne : sgn ≠ 0 := by cases ab1 <;> cases ab2 <;> norm_num [sgn]
      have hjA_an : AnalyticAt ℂ (fun z' : ℂ × ℂ => jA (x, z')) z :=
        ((d78_analyticAt_pi hqAn).prod htauAn).comp (analyticAt_const.prod analyticAt_id)
      have hsymm1_an : AnalyticAt ℂ (fun u => (e.symm u).1) (jA (x, z)) := d78_analyticAt_pi hsymm1An
      have hfd_an : AnalyticAt ℂ (fun u => fderiv ℂ (fun u' => (e.symm u').1) u (0, 1)) (jA (x, z)) :=
        d78_analyticAt_fderiv_apply hsymm1_an (0, 1)
      have hvF_an : AnalyticAt ℂ vF z := hfd_an.comp_of_eq hjA_an rfl
      have hEqEv : (fun z' => ratio ab1 ab2 z' j 0) =ᶠ[𝓝 z]
          fun z' => s ab1 ab2 z' j / (sgn⁻¹ * L.symm (vF z') p0) := by
        have hsrc_ev : ∀ᶠ z' in 𝓝 z, (x, z') ∈ e.source :=
          hIncl.tendsto.eventually (e.open_source.mem_nhds hsrc)
        have hcd_ev : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ jA (x, z') ∧ DifferentiableAt ℂ e.symm (jA (x, z')) := by
          have h1 := hIncl.tendsto.eventually (hcd.eventually (by simp))
          have h2 := hjA_an.continuousAt.tendsto.eventually (hsymm_cd.eventually (by simp))
          filter_upwards [h1, h2] with z' hz1 hz2
          have heq_f : jA = fun y => e y := funext fun y => (heq' y).symm
          exact ⟨by rw [heq_f]; exact hz1.differentiableAt (by simp), hz2.differentiableAt (by simp)⟩
        filter_upwards [hInZ, hsrc_ev, hcd_ev] with z' hz' hsrc' ⟨hd1, hd2⟩
        let vw' := fderiv ℂ e.symm (jA (x, z')) (0, 1)
        have hcomp_id' : (jA ∘ e.symm) =ᶠ[𝓝 (jA (x, z'))] id := by
          filter_upwards [e.open_target.mem_nhds (by rw [← heq' (x, z')]; exact e.map_source hsrc')] with u hu
          show jA (e.symm u) = u
          rw [← heq' (e.symm u)]
          exact e.right_inv hu
        have hfd' : fderiv ℂ jA (x, z') vw' = (0, 1) := by
          have h1 : fderiv ℂ (jA ∘ e.symm) (jA (x, z')) (0, 1) = (0, 1) := by
            rw [hcomp_id'.fderiv_eq, fderiv_id]; rfl
          have hleft' : e.symm (jA (x, z')) = (x, z') := by rw [← heq' (x, z')]; exact e.left_inv hsrc'
          have h2 : fderiv ℂ (jA ∘ e.symm) (jA (x, z')) =
              (fderiv ℂ jA (e.symm (jA (x, z')))).comp (fderiv ℂ e.symm (jA (x, z'))) :=
            fderiv_comp (jA (x, z')) (by rwa [hleft']) hd2
          rw [hleft'] at h2
          rw [h2] at h1; exact h1
        have hqD' : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) (x, z') :=
          (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) ℂ).differentiableAt.comp (x, z') hd1
        have htD' : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 j) (x, z') :=
          (ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) ℂ).differentiableAt.comp (x, z') hd1
        rw [(hqD'.hasFDerivAt.prodMk htD'.hasFDerivAt).fderiv] at hfd'
        have hq0' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) (x, z') vw' = 0 :=
          congrArg Prod.fst hfd'
        have ht1' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 j) (x, z') vw' = 1 :=
          congrArg Prod.snd hfd'
        obtain ⟨v'', w'', c'', hq0'', ht1'', _, hLv'', hUniq''⟩ := hUnitKer ab1 ab2 z' j hz'
        have hveq : vw' = (v'', w'') := by
          have := hUniq'' vw'.1 vw'.2 hq0'
          rw [ht1', one_smul] at this; exact this
        have hvF_eq : vF z' = v'' := by
          have h1 : fderiv ℂ (fun u => (e.symm u).1) (jA (x, z')) (0, 1) = (fderiv ℂ e.symm (jA (x, z')) (0, 1)).1 :=
            congrArg (fun f => f (0, 1)) ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp (jA (x, z')) hd2.hasFDerivAt).fderiv
          dsimp only [vF]; rw [h1]; exact congrArg Prod.fst hveq
        have hc_eq : sgn⁻¹ * L.symm (vF z') p0 = c'' := by
          rw [hvF_eq, hLv'', Pi.smul_apply, smul_eq_mul, (hnd_p0 z').2]
          change sgn⁻¹ * (c'' * sgn) = c''
          field_simp [hsgn_ne]
        rw [hc_eq]
        exact hRatioEq ab1 ab2 z' j hz' v'' w'' c'' hq0'' ht1'' hLv''
      have hden_ne : sgn⁻¹ * L.symm (vF z) p0 ≠ 0 := by
        obtain ⟨v'', w'', c'', hq0'', ht1'', hc''ne, hLv'', hUniq''⟩ := hUnitKer ab1 ab2 z j hj
        have hcomp_id' : (jA ∘ e.symm) =ᶠ[𝓝 (jA (x, z))] id := by
          filter_upwards [e.open_target.mem_nhds (by rw [← heq' (x, z)]; exact e.map_source hsrc)] with u hu
          show jA (e.symm u) = u; rw [← heq' (e.symm u)]; exact e.right_inv hu
        have hd1 : DifferentiableAt ℂ jA (x, z) := by
          have heq_f : jA = fun y => e y := funext fun y => (heq' y).symm
          rw [heq_f]; exact hcd.differentiableAt (by simp)
        have hd2 := hsymm_cd.differentiableAt (by simp)
        let vw0 := fderiv ℂ e.symm (jA (x, z)) (0, 1)
        have hfd' : fderiv ℂ jA (x, z) vw0 = (0, 1) := by
          have h1 : fderiv ℂ (jA ∘ e.symm) (jA (x, z)) (0, 1) = (0, 1) := by
            rw [hcomp_id'.fderiv_eq, fderiv_id]; rfl
          have hleft' : e.symm (jA (x, z)) = (x, z) := by rw [← heq' (x, z)]; exact e.left_inv hsrc
          have h2 : fderiv ℂ (jA ∘ e.symm) (jA (x, z)) =
              (fderiv ℂ jA (e.symm (jA (x, z)))).comp (fderiv ℂ e.symm (jA (x, z))) :=
            fderiv_comp (jA (x, z)) (by rwa [hleft']) hd2
          rw [hleft'] at h2; rw [h2] at h1; exact h1
        have hqD' : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) (x, z) :=
          (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) ℂ).differentiableAt.comp (x, z) hd1
        have htD' : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 j) (x, z) :=
          (ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) ℂ).differentiableAt.comp (x, z) hd1
        rw [(hqD'.hasFDerivAt.prodMk htD'.hasFDerivAt).fderiv] at hfd'
        have hq0' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) (x, z) vw0 = 0 :=
          congrArg Prod.fst hfd'
        have ht1' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 j) (x, z) vw0 = 1 :=
          congrArg Prod.snd hfd'
        have hveq : vw0 = (v'', w'') := by
          have := hUniq'' vw0.1 vw0.2 hq0'
          rw [ht1', one_smul] at this; exact this
        have hvF_eq : vF z = v'' := by
          have h1 : fderiv ℂ (fun u => (e.symm u).1) (jA (x, z)) (0, 1) = (fderiv ℂ e.symm (jA (x, z)) (0, 1)).1 :=
            congrArg (fun f => f (0, 1)) ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp (jA (x, z)) hd2.hasFDerivAt).fderiv
          dsimp only [vF]; rw [h1]; exact congrArg Prod.fst hveq
        rw [hvF_eq, hLv'', Pi.smul_apply, smul_eq_mul, (hnd_p0 z).2]
        change sgn⁻¹ * (c'' * sgn) ≠ 0
        rw [show sgn⁻¹ * (c'' * sgn) = c'' by field_simp [hsgn_ne]]
        exact hc''ne
      have hsDiff : DifferentiableAt ℂ (fun z' => s ab1 ab2 z' j) z :=
        (hsSec.1 ab1 ab2 j).differentiableAt (by
          obtain ⟨U', hU's, hU'o, hU'm⟩ := mem_nhds_iff.mp hInZ
          exact Filter.mem_of_superset (hU'o.mem_nhds hU'm) hU's)
      have hdenDiff : DifferentiableAt ℂ (fun z' => sgn⁻¹ * L.symm (vF z') p0) z := by
        have hLclm : DifferentiableAt ℂ (fun z' => L.symm (vF z')) z :=
          (L.symm.toLinearMap.toContinuousLinearMap.differentiableAt).comp z hvF_an.differentiableAt
        exact (differentiableAt_const _).mul (differentiableAt_pi.mp hLclm p0)
      refine ⟨j, hInZ, ?_⟩
      rw [differentiableAt_pi]
      intro idx; fin_cases idx
      have hdiv : DifferentiableAt ℂ (fun z' => s ab1 ab2 z' j / (sgn⁻¹ * L.symm (vF z') p0)) z := by
        have hmul : DifferentiableAt ℂ (fun z' => s ab1 ab2 z' j * (sgn⁻¹ * L.symm (vF z') p0)⁻¹) z :=
          hsDiff.mul (hdenDiff.fun_inv hden_ne)
        simpa only [div_eq_mul_inv] using hmul
      exact hdiv.congr_of_eventuallyEq hEqEv
    -- Glue `ratio` across charts and use `T_p1p1_section_O00_vec`
    obtain ⟨gS, hgS_diff, hgS_eq⟩ := hGlue ι 5 C.O (C.Q x) (Fin 1 → ℂ) ratio hRatioHolo hRatioChart
    have hGlue1 : ∀ (b : Bool) (z : ℂ × ℂ), z.1 ≠ 0 → gS false b z = gS true b (z.1⁻¹, z.2) := by
      intro b z hz1
      obtain ⟨i, hNearI, _⟩ := hWhol false b (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
      have hi1 : AtlasInChart C.O (C.Q x false b z) i := hNearI.self_of_nhds
      have hsame := hxSky.1 false b z true b (z.1⁻¹, z.2)
        ⟨Or.inr ⟨Bool.false_ne_true, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      have hi2 : AtlasInChart C.O (C.Q x true b (z.1⁻¹, z.2)) i :=
        (d78_atlasInChart_of_same hInc.1 hsame hi1).1
      rw [hgS_eq false b z i hi1, hgS_eq true b (z.1⁻¹, z.2) i hi2]
      funext idx; fin_cases idx
      obtain ⟨v, w, c0, hq0, htau1, hc0ne, hLv, _⟩ := hUnitKer false b z i hi1
      let inv1 : MPt × (ℂ × ℂ) → MPt × (ℂ × ℂ) := fun y => (y.1, (y.2.1⁻¹, y.2.2))
      have hinv1D : DifferentiableAt ℂ inv1 (x, z) := by
        have h1 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => y.1) (x, z) :=
          (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).differentiableAt
        have h21 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => y.2.1) (x, z) :=
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).differentiableAt
        have h22 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => y.2.2) (x, z) :=
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).differentiableAt
        exact h1.prodMk ((h21.fun_inv hz1).prodMk h22)
      have hq_inv : (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 false b y.2) i) =ᶠ[𝓝 (x, z)]
          (fun y => atlasCoord C.phi (C.Q y.1 true b y.2) i) ∘ inv1 := by
        have hfst : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuous_fst.continuousAt.tendsto
        have hz1ev : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z), y.2.1 ≠ 0 :=
          (continuousAt_fst.comp continuousAt_snd).eventually_ne hz1
        filter_upwards [hfst.eventually hxSkyEv, hNearI, hz1ev] with y hySky hyI hyz1
        have hs' := hySky.1 false b y.2 true b (y.2.1⁻¹, y.2.2)
          ⟨Or.inr ⟨Bool.false_ne_true, hyz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact (d78_atlasInChart_of_same hInc.1 hs' hyI).2.symm
      have htau_inv : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 false b y.2 i) =ᶠ[𝓝 (x, z)]
          (fun y => C.tau y.1 true b y.2 i) ∘ inv1 := by
        have hfst : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuous_fst.continuousAt.tendsto
        have hz1ev : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z), y.2.1 ≠ 0 :=
          (continuousAt_fst.comp continuousAt_snd).eventually_ne hz1
        filter_upwards [hfst.eventually hxSkyEv, hfst.eventually hxLiftEv, hNearI, hz1ev] with y hySky hyL hyI hyz1
        have hs' := hySky.1 false b y.2 true b (y.2.1⁻¹, y.2.2)
          ⟨Or.inr ⟨Bool.false_ne_true, hyz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        have hi2' : AtlasInChart C.O (C.Q y.1 true b (y.2.1⁻¹, y.2.2)) i :=
          (d78_atlasInChart_of_same hInc.1 hs' hyI).1
        exact hyL.2.1 b y.2 i hyz1 hyI hi2'
      obtain ⟨hq2An, ht2An, _, _, _, _, _, _, _, _⟩ := hxLoc true b (z.1⁻¹, z.2) i hi2
      have hq2D : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 true b y.2) i) (x, (z.1⁻¹, z.2)) :=
        (d78_analyticAt_pi hq2An).differentiableAt
      have ht2D : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 true b y.2 i) (x, (z.1⁻¹, z.2)) :=
        ht2An.differentiableAt
      let vw2 := fderiv ℂ inv1 (x, z) (v, w)
      have hvw2_fst : vw2.1 = v := by
        have h1 := (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp (x, z) hinv1D.hasFDerivAt
        have h12 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.1)
            ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).comp (fderiv ℂ inv1 (x, z))) (x, z) := h1
        have h2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.1)
            (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)) (x, z) :=
          (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt
        exact congrArg (fun L => L (v, w)) (h12.unique h2)
      have hq2_0 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 true b y.2) i) (x, (z.1⁻¹, z.2)) vw2 = 0 := by
        rw [hq_inv.fderiv_eq, fderiv_comp (x, z) hq2D hinv1D] at hq0
        exact hq0
      have ht2_1 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 true b y.2 i) (x, (z.1⁻¹, z.2)) vw2 = 1 := by
        rw [htau_inv.fderiv_eq, fderiv_comp (x, z) ht2D hinv1D] at htau1
        exact htau1
      have hLv2 : L.symm vw2.1 = (c0 * z.1) • d78_nullDual true b (z.1⁻¹, z.2) := by
        rw [hvw2_fst, hLv, d78_nullDual_scale1 b z hz1, smul_smul]
      rw [hRatioEq false b z i hi1 v w c0 hq0 htau1 hLv,
        hRatioEq true b (z.1⁻¹, z.2) i hi2 vw2.1 vw2.2 (c0 * z.1) hq2_0 ht2_1 hLv2,
        hsSec.2.2.1 b z i hz1 hi1 hi2]
      have hzpow : z.1 ^ (-1 : ℤ) = z.1⁻¹ := zpow_neg_one z.1
      rw [hzpow]; field_simp [hz1, hc0ne]
    have hGlue2 : ∀ (a : Bool) (z : ℂ × ℂ), z.2 ≠ 0 → gS a false z = gS a true (z.1, z.2⁻¹) := by
      intro a z hz2
      obtain ⟨i, hNearI, _⟩ := hWhol a false (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
      have hi1 : AtlasInChart C.O (C.Q x a false z) i := hNearI.self_of_nhds
      have hsame := hxSky.1 a false z a true (z.1, z.2⁻¹)
        ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz2, rfl⟩⟩
      have hi2 : AtlasInChart C.O (C.Q x a true (z.1, z.2⁻¹)) i :=
        (d78_atlasInChart_of_same hInc.1 hsame hi1).1
      rw [hgS_eq a false z i hi1, hgS_eq a true (z.1, z.2⁻¹) i hi2]
      funext idx; fin_cases idx
      obtain ⟨v, w, c0, hq0, htau1, hc0ne, hLv, _⟩ := hUnitKer a false z i hi1
      let inv2 : MPt × (ℂ × ℂ) → MPt × (ℂ × ℂ) := fun y => (y.1, (y.2.1, y.2.2⁻¹))
      have hinv2D : DifferentiableAt ℂ inv2 (x, z) := by
        have h1 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => y.1) (x, z) :=
          (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).differentiableAt
        have h21 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => y.2.1) (x, z) :=
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).differentiableAt
        have h22 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => y.2.2) (x, z) :=
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).differentiableAt
        exact h1.prodMk (h21.prodMk (h22.fun_inv hz2))
      have hq_inv : (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a false y.2) i) =ᶠ[𝓝 (x, z)]
          (fun y => atlasCoord C.phi (C.Q y.1 a true y.2) i) ∘ inv2 := by
        have hfst : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuous_fst.continuousAt.tendsto
        have hz2ev : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z), y.2.2 ≠ 0 :=
          (continuousAt_snd.comp continuousAt_snd).eventually_ne hz2
        filter_upwards [hfst.eventually hxSkyEv, hNearI, hz2ev] with y hySky hyI hyz2
        have hs' := hySky.1 a false y.2 a true (y.2.1, y.2.2⁻¹)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hyz2, rfl⟩⟩
        exact (d78_atlasInChart_of_same hInc.1 hs' hyI).2.symm
      have htau_inv : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 a false y.2 i) =ᶠ[𝓝 (x, z)]
          (fun y => C.tau y.1 a true y.2 i) ∘ inv2 := by
        have hfst : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuous_fst.continuousAt.tendsto
        have hz2ev : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z), y.2.2 ≠ 0 :=
          (continuousAt_snd.comp continuousAt_snd).eventually_ne hz2
        filter_upwards [hfst.eventually hxSkyEv, hfst.eventually hxLiftEv, hNearI, hz2ev] with y hySky hyL hyI hyz2
        have hs' := hySky.1 a false y.2 a true (y.2.1, y.2.2⁻¹)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hyz2, rfl⟩⟩
        have hi2' : AtlasInChart C.O (C.Q y.1 a true (y.2.1, y.2.2⁻¹)) i :=
          (d78_atlasInChart_of_same hInc.1 hs' hyI).1
        exact hyL.2.2.1 a y.2 i hyz2 hyI hi2'
      obtain ⟨hq2An, ht2An, _, _, _, _, _, _, _, _⟩ := hxLoc a true (z.1, z.2⁻¹) i hi2
      have hq2D : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a true y.2) i) (x, (z.1, z.2⁻¹)) :=
        (d78_analyticAt_pi hq2An).differentiableAt
      have ht2D : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 a true y.2 i) (x, (z.1, z.2⁻¹)) :=
        ht2An.differentiableAt
      let vw2 := fderiv ℂ inv2 (x, z) (v, w)
      have hvw2_fst : vw2.1 = v := by
        have h1 := (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp (x, z) hinv2D.hasFDerivAt
        have h12 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.1)
            ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).comp (fderiv ℂ inv2 (x, z))) (x, z) := h1
        have h2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.1)
            (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)) (x, z) :=
          (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt
        exact congrArg (fun L => L (v, w)) (h12.unique h2)
      have hq2_0 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a true y.2) i) (x, (z.1, z.2⁻¹)) vw2 = 0 := by
        rw [hq_inv.fderiv_eq, fderiv_comp (x, z) hq2D hinv2D] at hq0
        exact hq0
      have ht2_1 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 a true y.2 i) (x, (z.1, z.2⁻¹)) vw2 = 1 := by
        rw [htau_inv.fderiv_eq, fderiv_comp (x, z) ht2D hinv2D] at htau1
        exact htau1
      have hLv2 : L.symm vw2.1 = (c0 * z.2) • d78_nullDual a true (z.1, z.2⁻¹) := by
        rw [hvw2_fst, hLv, d78_nullDual_scale2 a z hz2, smul_smul]
      rw [hRatioEq a false z i hi1 v w c0 hq0 htau1 hLv,
        hRatioEq a true (z.1, z.2⁻¹) i hi2 vw2.1 vw2.2 (c0 * z.2) hq2_0 ht2_1 hLv2,
        hsSec.2.2.2 a z i hz2 hi1 hi2]
      have hzpow : z.2 ^ (-1 : ℤ) = z.2⁻¹ := zpow_neg_one z.2
      rw [hzpow]; field_simp [hz2, hc0ne]
    obtain ⟨cVec, hcVec⟩ := hO00 1 gS hgS_diff hGlue1 hGlue2
    let cx : ℂ := cVec 0
    have hcx_ne : cx ≠ 0 := by
      obtain ⟨i0, hNear0, _⟩ := hWhol false false (x, (0, 0)) ⟨mem_of_mem_nhds hxW, Set.mem_univ _⟩
      have hi0 : AtlasInChart C.O (C.Q x false false (0, 0)) i0 := hNear0.self_of_nhds
      obtain ⟨v, w, c0, hq0, ht1, hc0ne, hLv, _⟩ := hUnitKer false false (0, 0) i0 hi0
      have heq := congrFun ((hgS_eq false false (0, 0) i0 hi0).symm.trans (hcVec false false (0, 0))) 0
      rw [hRatioEq false false (0, 0) i0 hi0 v w c0 hq0 ht1 hLv] at heq
      dsimp only [cx]
      rw [← heq]
      exact div_ne_zero (hsNz false false (0, 0) i0 hi0) hc0ne
    -- Build `gx` via `L.symm`
    let Lmat : Matrix Index Index ℂ := LinearMap.toMatrix' L.symm.toLinearMap
    let gx : Matrix Index Index ℂ := cx • (Lmat.transpose * FixedTangent.metric * Lmat)
    have hgx_pair : ∀ v u : MPt, metricPair gx v u = cx * metricPair FixedTangent.metric (L.symm v) (L.symm u) := by
      intro v u
      have hLv : Lmat.mulVec v = L.symm v := LinearMap.toMatrix'_mulVec L.symm.toLinearMap v
      have hLu : Lmat.mulVec u = L.symm u := LinearMap.toMatrix'_mulVec L.symm.toLinearMap u
      unfold metricPair gx
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLu, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, hLv]
    have hgx_sym : ∀ p q : Index, gx p q = gx q p := by
      intro p q
      have h1 : gx p q = metricPair gx (Pi.single p 1) (Pi.single q 1) := by
        unfold metricPair; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h2 : gx q p = metricPair gx (Pi.single q 1) (Pi.single p 1) := by
        unfold metricPair; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [h1, h2, hgx_pair, hgx_pair]
      congr 1
      unfold metricPair
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [FixedTangent.metric_symmetric b a]; ring
    have hgx_det : gx.det ≠ 0 := by
      have hLdet : Lmat.det ≠ 0 := by
        have hmul : Lmat * LinearMap.toMatrix' L.toLinearMap = 1 := by
          rw [← LinearMap.toMatrix'_comp]
          have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext v; simp
          rw [hcomp, LinearMap.toMatrix'_id]
        intro h0
        have := congrArg Matrix.det hmul
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
        exact zero_ne_one this
      have hMdet : FixedTangent.metric.det ≠ 0 := by
        have h := congrArg Matrix.det FixedTangent.metric_mul_self
        rw [Matrix.det_mul, Matrix.det_one] at h
        intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
      simp only [gx, Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, Matrix.det_mul,
        Matrix.det_transpose]
      exact mul_ne_zero (pow_ne_zero _ hcx_ne) (mul_ne_zero (mul_ne_zero hLdet hMdet) hLdet)
    refine ⟨gx, hgx_sym, hgx_det, ?_⟩
    intro ab1 ab2 z i hi v w hq0 u
    obtain ⟨v0, w0, c0, hq00, htau1, hc0ne, hLv0, hUniq⟩ := hUnitKer ab1 ab2 z i hi
    let lam := fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w)
    have hvw_eq : (v, w) = lam • (v0, w0) := hUniq v w hq0
    have hv_eq : v = lam • v0 := congrArg Prod.fst hvw_eq
    have hcx_eq : cx = s ab1 ab2 z i / c0 := by
      have heq := congrFun ((hcVec ab1 ab2 z).symm.trans (hgS_eq ab1 ab2 z i hi)) 0
      rw [hRatioEq ab1 ab2 z i hi v0 w0 c0 hq00 htau1 hLv0] at heq
      exact heq
    have hsk := hsKod (L.symm u) ab1 ab2 z i hi
    rw [LinearEquiv.apply_symm_apply] at hsk
    unfold affineVerticalPairing
    change metricPair gx v u = lam * skyKod C.phi C.alpha C.Q x u ab1 ab2 z i
    rw [hsk, hgx_pair, hv_eq, map_smul, hLv0, smul_smul, metricPair, smul_dotProduct, smul_eq_mul,
      ← metricPair, d78_metricPair_nullDual, hcx_eq]
    field_simp [hc0ne]
  -- Step 2: Solve `V(x) * g(x) = M(x)` analytically near `0` using the 4 corners `(ab1, ab2, (0, 0))`
  let corner : Index → Bool × Bool := fun p => (p.1 == 1, p.2 == 1)
  have hCornerChart : ∀ p : Index, ∃ i : ι, AtlasInChart C.O (C.Q 0 (corner p).1 (corner p).2 (0, 0)) i := by
    intro p
    obtain ⟨i, hNear, _⟩ := hWhol (corner p).1 (corner p).2 (0, (0, 0)) ⟨mem_of_mem_nhds hW_inc, Set.mem_univ _⟩
    exact ⟨i, hNear.self_of_nhds⟩
  choose iC hiC using hCornerChart
  have hLoc0 := hLocAll.self_of_nhds
  let eC : ∀ p : Index, OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ) :=
    fun p => (hLoc0 (corner p).1 (corner p).2 (0, 0) (iC p) (hiC p)).2.2.choose
  have heC_spec : ∀ p : Index,
      ((0 : MPt), ((0 : ℂ), (0 : ℂ))) ∈ (eC p).source ∧
      (∀ y, eC p y = (atlasCoord C.phi (C.Q y.1 (corner p).1 (corner p).2 y.2) (iC p),
        C.tau y.1 (corner p).1 (corner p).2 y.2 (iC p))) ∧
      ContDiffAt ℂ 2 (eC p) (0, (0, 0)) ∧
      ContDiffAt ℂ 2 (eC p).symm (eC p (0, (0, 0))) ∧
      (∀ q : Index, AnalyticAt ℂ (fun u => ((eC p).symm u).1 q) (eC p (0, (0, 0)))) := by
    intro p
    have hsp := (hLoc0 (corner p).1 (corner p).2 (0, 0) (iC p) (hiC p)).2.2.choose_spec
    have he0 : eC p (0, (0, 0)) = (atlasCoord C.phi (C.Q 0 (corner p).1 (corner p).2 (0, 0)) (iC p),
        C.tau 0 (corner p).1 (corner p).2 (0, 0) (iC p)) := hsp.2.1 (0, (0, 0))
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, by rw [he0]; exact hsp.2.2.2.1,
      fun q => by rw [he0]; exact hsp.2.2.2.2.1 q⟩
  let jAC : Index → MPt → (Fin 5 → ℂ) × ℂ :=
    fun p x => (atlasCoord C.phi (C.Q x (corner p).1 (corner p).2 (0, 0)) (iC p),
      C.tau x (corner p).1 (corner p).2 (0, 0) (iC p))
  let vC : Index → MPt → MPt := fun p x => fderiv ℂ (fun u => ((eC p).symm u).1) (jAC p x) (0, 1)
  let Vmat : MPt → Matrix Index Index ℂ := fun x => Matrix.of fun p q => vC p x q
  let Mmat : MPt → Matrix Index Index ℂ :=
    fun x => Matrix.of fun p q => skyKod C.phi C.alpha C.Q x (Pi.single q 1) (corner p).1 (corner p).2 (0, 0) (iC p)
  have hV_an : ∀ p q : Index, AnalyticAt ℂ (fun x => Vmat x p q) 0 := by
    intro p q
    have hsp0 := hLoc0 (corner p).1 (corner p).2 (0, 0) (iC p) (hiC p)
    have hjAC_an : AnalyticAt ℂ (jAC p) 0 :=
      ((d78_analyticAt_pi hsp0.1).prod hsp0.2.1).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hsymm_an : AnalyticAt ℂ (fun u => ((eC p).symm u).1) (jAC p 0) := by
      have h5 := (heC_spec p).2.2.2.2
      rw [(heC_spec p).2.1] at h5
      exact d78_analyticAt_pi h5
    have h1 := (d78_analyticAt_fderiv_apply hsymm_an (0, 1)).comp_of_eq hjAC_an rfl
    exact d78_analyticAt_proj h1 q
  have hM_an : ∀ p q : Index, AnalyticAt ℂ (fun x => Mmat x p q) 0 := by
    intro p q
    have hsp0 := hLoc0 (corner p).1 (corner p).2 (0, 0) (iC p) (hiC p)
    have hq_an : AnalyticAt ℂ (fun x => atlasCoord C.phi (C.Q x (corner p).1 (corner p).2 (0, 0)) (iC p)) 0 :=
      (d78_analyticAt_pi hsp0.1).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hmemU : atlasCoord C.phi (C.Q 0 (corner p).1 (corner p).2 (0, 0)) (iC p) ∈ C.U (iC p) :=
      d78_atlasCoord_mem_U hInc.1 (hiC p)
    have hcomp_an : ∀ k : Fin 5, AnalyticAt ℂ (fun y : Fin 5 → ℂ => C.alpha (iC p) y (Pi.single k 1))
        (atlasCoord C.phi (C.Q 0 (corner p).1 (corner p).2 (0, 0)) (iC p)) := fun k =>
      hOsg (Fin 5 → ℂ) (C.U (iC p)) (fun y => C.alpha (iC p) y (Pi.single k 1)) (hInc.1.1 (iC p))
        (fun y hy =>
          let happ : DifferentiableAt ℂ (fun L : (Fin 5 → ℂ) →L[ℂ] ℂ => L (Pi.single k 1)) (C.alpha (iC p) y) :=
            (ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)).differentiableAt
          happ.comp_differentiableWithinAt y ((hInc.2.1.2.1 (iC p)) y hy)) _ hmemU
    have hfd_an : AnalyticAt ℂ (fun x => fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' (corner p).1 (corner p).2 (0, 0)) (iC p)) x
        (Pi.single q 1)) 0 := d78_analyticAt_fderiv_apply hq_an (Pi.single q 1)
    have hsum_eq : (fun x => Mmat x p q) = fun x =>
        ∑ k : Fin 5, C.alpha (iC p) (atlasCoord C.phi (C.Q x (corner p).1 (corner p).2 (0, 0)) (iC p)) (Pi.single k 1) *
          fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' (corner p).1 (corner p).2 (0, 0)) (iC p)) x (Pi.single q 1) k := by
      funext x
      change C.alpha (iC p) _ (fderiv ℂ _ x (Pi.single q 1)) = _
      conv_lhs => rw [d78_pi_sum_single (fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' (corner p).1 (corner p).2 (0, 0)) (iC p)) x (Pi.single q 1))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]; ring
    rw [hsum_eq]
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      ((hcomp_an k).comp_of_eq hq_an rfl).mul (d78_analyticAt_proj hfd_an k)
  -- Show `(Vmat 0).det ≠ 0` and `Vmat x * gx = Mmat x` near `0`
  have hVM_eq : ∀ᶠ x in 𝓝 (0 : MPt), ∀ gx : Matrix Index Index ℂ,
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
          ∀ u : MPt, metricPair gx v u = affineVerticalPairing C x ab1 ab2 z i v w u) →
      Vmat x * gx = Mmat x := by
    have hAllP : ∀ p : Index, ∀ᶠ x in 𝓝 (0 : MPt),
        AtlasInChart C.O (C.Q x (corner p).1 (corner p).2 (0, 0)) (iC p) ∧
        (x, ((0 : ℂ), (0 : ℂ))) ∈ (eC p).source ∧
        DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) =>
          (atlasCoord C.phi (C.Q y.1 (corner p).1 (corner p).2 y.2) (iC p),
            C.tau y.1 (corner p).1 (corner p).2 y.2 (iC p))) (x, (0, 0)) ∧
        DifferentiableAt ℂ (eC p).symm (jAC p x) := by
      intro p
      have hIncl : ContinuousAt (fun x : MPt => (x, ((0 : ℂ), (0 : ℂ)))) 0 :=
        continuousAt_id.prodMk continuousAt_const
      obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol (corner p).1 (corner p).2 (0, (0, 0)) ⟨mem_of_mem_nhds hW_inc, Set.mem_univ _⟩
      have hmemJI : atlasCoord C.phi (C.Q 0 (corner p).1 (corner p).2 (0, 0)) j ∈ C.O j (iC p) :=
        (d78_atlasCoord_overlap hInc.1 hNearJ.self_of_nhds (hiC p)).1
      have hInEv : ∀ᶠ x in 𝓝 (0 : MPt), AtlasInChart C.O (C.Q x (corner p).1 (corner p).2 (0, 0)) (iC p) := by
        filter_upwards [hIncl.tendsto.eventually hNearJ,
          hIncl.tendsto.eventually (hDiffJ.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j (iC p)).1.mem_nhds hmemJI))]
          with x hx1 hx2
        exact (d78_atlasInChart_of_trans hInc.1 hx1 hx2).1
      have hsp0 := hLoc0 (corner p).1 (corner p).2 (0, 0) (iC p) (hiC p)
      have hjAC_cont : ContinuousAt (jAC p) 0 :=
        (((d78_analyticAt_pi hsp0.1).prod hsp0.2.1).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).continuousAt
      have hsymm_cd0 : ContDiffAt ℂ 2 (eC p).symm (jAC p 0) := by
        have h0' : jAC p 0 = eC p (0, (0, 0)) := ((heC_spec p).2.1 (0, (0, 0))).symm
        rw [h0']; exact (heC_spec p).2.2.2.1
      filter_upwards [hInEv, hIncl.tendsto.eventually ((eC p).open_source.mem_nhds (heC_spec p).1),
        hIncl.tendsto.eventually ((heC_spec p).2.2.1.eventually (by simp)),
        hjAC_cont.tendsto.eventually (hsymm_cd0.eventually (by simp))] with x hxIn hxSrc hxCd1 hxCd2
      refine ⟨hxIn, hxSrc, ?_, hxCd2.differentiableAt (by simp)⟩
      have heq' : (fun y : MPt × (ℂ × ℂ) => (atlasCoord C.phi (C.Q y.1 (corner p).1 (corner p).2 y.2) (iC p),
          C.tau y.1 (corner p).1 (corner p).2 y.2 (iC p))) = fun y => eC p y := funext fun y => ((heC_spec p).2.1 y).symm
      rw [heq']; exact hxCd1.differentiableAt (by simp)
    have hAllFin : ∀ᶠ x in 𝓝 (0 : MPt), ∀ p : Index,
        AtlasInChart C.O (C.Q x (corner p).1 (corner p).2 (0, 0)) (iC p) ∧
        (x, ((0 : ℂ), (0 : ℂ))) ∈ (eC p).source ∧
        DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) =>
          (atlasCoord C.phi (C.Q y.1 (corner p).1 (corner p).2 y.2) (iC p),
            C.tau y.1 (corner p).1 (corner p).2 y.2 (iC p))) (x, (0, 0)) ∧
        DifferentiableAt ℂ (eC p).symm (jAC p x) :=
      eventually_all.mpr hAllP
    filter_upwards [hAllFin] with x hxAll gx hgx
    ext p q
    obtain ⟨hxIn, hxSrc, hd1, hd2⟩ := hxAll p
    let jAp : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ :=
      fun y => (atlasCoord C.phi (C.Q y.1 (corner p).1 (corner p).2 y.2) (iC p),
        C.tau y.1 (corner p).1 (corner p).2 y.2 (iC p))
    have heCp' : ∀ y, eC p y = jAp y := (heC_spec p).2.1
    let vw := fderiv ℂ (eC p).symm (jAC p x) (0, 1)
    have hcomp_id : (jAp ∘ (eC p).symm) =ᶠ[𝓝 (jAC p x)] id := by
      have htgt : jAC p x ∈ (eC p).target := by
        have := (eC p).map_source hxSrc; rwa [heCp'] at this
      filter_upwards [(eC p).open_target.mem_nhds htgt] with u hu
      show jAp ((eC p).symm u) = u
      rw [← heCp' ((eC p).symm u)]
      exact (eC p).right_inv hu
    have hfd : fderiv ℂ jAp (x, (0, 0)) vw = (0, 1) := by
      have h1 : fderiv ℂ (jAp ∘ (eC p).symm) (jAC p x) (0, 1) = (0, 1) := by
        rw [hcomp_id.fderiv_eq, fderiv_id]; rfl
      have hleft : (eC p).symm (jAC p x) = (x, (0, 0)) := by
        have := (eC p).left_inv hxSrc; rwa [heCp'] at this
      have h2 : fderiv ℂ (jAp ∘ (eC p).symm) (jAC p x) =
          (fderiv ℂ jAp ((eC p).symm (jAC p x))).comp (fderiv ℂ (eC p).symm (jAC p x)) :=
        fderiv_comp (jAC p x) (by rw [hleft]; exact hd1) hd2
      rw [hleft] at h2; rw [h2] at h1; exact h1
    have hqD : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 (corner p).1 (corner p).2 y.2) (iC p)) (x, (0, 0)) :=
      (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) ℂ).differentiableAt.comp (x, ((0 : ℂ), (0 : ℂ))) hd1
    have htD : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 (corner p).1 (corner p).2 y.2 (iC p)) (x, (0, 0)) :=
      (ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) ℂ).differentiableAt.comp (x, ((0 : ℂ), (0 : ℂ))) hd1
    rw [(hqD.hasFDerivAt.prodMk htD.hasFDerivAt).fderiv] at hfd
    have hq0 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 (corner p).1 (corner p).2 y.2) (iC p)) (x, (0, 0)) vw = 0 :=
      congrArg Prod.fst hfd
    have ht1 : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 (corner p).1 (corner p).2 y.2 (iC p)) (x, (0, 0)) vw = 1 :=
      congrArg Prod.snd hfd
    have hvC_eq : vC p x = vw.1 :=
      congrArg (fun f => f (0, 1)) ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp (jAC p x) hd2.hasFDerivAt).fderiv
    have hpair := hgx (corner p).1 (corner p).2 (0, 0) (iC p) hxIn vw.1 vw.2 hq0 (Pi.single q 1)
    unfold affineVerticalPairing at hpair
    rw [ht1, one_mul] at hpair
    change ∑ r : Index, vC p x r * gx r q = skyKod C.phi C.alpha C.Q x (Pi.single q 1) (corner p).1 (corner p).2 (0, 0) (iC p)
    rw [← hpair, hvC_eq]
    unfold metricPair
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Prove `(Vmat 0).det ≠ 0` using `hMark0` and `hSegre` at `0`!
  have hV0_det : (Vmat 0).det ≠ 0 := by
    have hVM0 : Vmat 0 * FixedTangent.metric = Mmat 0 := hVM_eq.self_of_nhds FixedTangent.metric
      (fun ab1 ab2 z i hi v w hq0 u => (hMark0 ab1 ab2 z i hi v w hq0 u).symm)
    -- `Mmat 0` has rows `s_p * nullDir (corner p) (0, 0) ∘ L_0⁻¹` which are linearly independent!
    obtain ⟨L0, s0, _, hs0Nz, hs0Kod⟩ := hSegre ι C.O C.phi C.alpha C.c C.Q 0 hInc.2.2.2.self_of_nhds
    have hM0_det : (Mmat 0).det ≠ 0 := by
      -- Express `Mmat 0 = diag(s_p) * P_perm * L0⁻¹_mat`
      let L0mat : Matrix Index Index ℂ := LinearMap.toMatrix' L0.symm.toLinearMap
      have hM0_row : ∀ p q : Index, Mmat 0 p q =
          s0 (corner p).1 (corner p).2 (0, 0) (iC p) * L0.symm (Pi.single q 1) p := by
        intro p q
        have hsk := hs0Kod (L0.symm (Pi.single q 1)) (corner p).1 (corner p).2 (0, 0) (iC p) (hiC p)
        rw [LinearEquiv.apply_symm_apply] at hsk
        change skyKod C.phi C.alpha C.Q 0 (Pi.single q 1) (corner p).1 (corner p).2 (0, 0) (iC p) = _
        rw [hsk]
        congr 1
        rw [Finset.sum_eq_single p]
        · have hnd1 : nullDir (corner p) (0, 0) p = 1 := by
            rcases p with ⟨a, b⟩
            fin_cases a <;> fin_cases b <;>
              simp [corner, nullDir, p1Spinor, p1Hat]
          rw [hnd1, one_mul]
        · intro r _ hr
          have hnd0 : nullDir (corner p) (0, 0) r = 0 := by
            rcases p with ⟨a, b⟩; rcases r with ⟨c, d⟩
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
              first | exact absurd rfl hr | simp [corner, nullDir, p1Spinor, p1Hat]
          rw [hnd0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hM0_eq : Mmat 0 = Matrix.diagonal (fun p => s0 (corner p).1 (corner p).2 (0, 0) (iC p)) * L0mat := by
        ext p q
        rw [hM0_row p q, Matrix.diagonal_mul]
        rfl
      rw [hM0_eq, Matrix.det_mul, Matrix.det_diagonal]
      have hL0det : L0mat.det ≠ 0 := by
        have hmul : L0mat * LinearMap.toMatrix' L0.toLinearMap = 1 := by
          rw [← LinearMap.toMatrix'_comp]
          have hcomp : L0.symm.toLinearMap.comp L0.toLinearMap = LinearMap.id := by ext v; simp
          rw [hcomp, LinearMap.toMatrix'_id]
        intro h0
        have := congrArg Matrix.det hmul
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
        exact zero_ne_one this
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => hs0Nz _ _ _ _ (hiC p)) hL0det
    intro h0
    have := congrArg Matrix.det hVM0
    rw [Matrix.det_mul, h0, zero_mul] at this
    exact hM0_det this.symm
  -- Define `g(x) := (Vmat x)⁻¹ * Mmat x`!
  let g : MetricField := fun x => (Vmat x)⁻¹ * Mmat x
  have hg_an : ∀ p q : Index, AnalyticAt ℂ (fun x => g x p q) 0 := by
    intro p q
    have hVinv_an := fun a b => AnalyticMatrixInverse.analyticAt_inverse_component Vmat hV_an hV0_det a b
    show AnalyticAt ℂ (fun x => ∑ r : Index, (Vmat x)⁻¹ p r * Mmat x r q) 0
    exact Finset.analyticAt_fun_sum Finset.univ fun r _ => (hVinv_an p r).mul (hM_an r q)
  have hVdet_ev : ∀ᶠ x in 𝓝 (0 : MPt), (Vmat x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det Vmat hV_an).continuousAt.eventually_ne hV0_det
  have hg_rec : CalibratedAffineRecovers C g := by
    refine ⟨hg_an, ?_⟩
    filter_upwards [hPointwise, hVM_eq, hVdet_ev] with x ⟨gx, hsym, hdet, hpair⟩ hVM hVd
    have heq_g : g x = gx := by
      have h1 := hVM gx hpair
      have h2 := congrArg ((Vmat x)⁻¹ * ·) h1
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hVd), Matrix.one_mul] at h2
      exact h2.symm
    rw [heq_g]
    exact ⟨hsym, hdet, hpair⟩
  have hg0 : g 0 = FixedTangent.metric := by
    have hVM0 : Vmat 0 * FixedTangent.metric = Mmat 0 := hVM_eq.self_of_nhds FixedTangent.metric
      (fun ab1 ab2 z i hi v w hq0 u => (hMark0 ab1 ab2 z i hi v w hq0 u).symm)
    have h2 := congrArg ((Vmat 0)⁻¹ * ·) hVM0
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV0_det), Matrix.one_mul] at h2
    exact h2.symm
  refine ⟨⟨g, hg_rec, hg0⟩, ?_⟩
  intro g1 g2 hr1 hr2
  filter_upwards [hr1.2, hr2.2, hVM_eq, hVdet_ev] with x h1 h2 hVM hVd
  have h1' := congrArg ((Vmat x)⁻¹ * ·) (hVM (g1 x) h1.2.2)
  have h2' := congrArg ((Vmat x)⁻¹ * ·) (hVM (g2 x) h2.2.2)
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hVd), Matrix.one_mul] at h1' h2'
  exact h1'.trans h2'.symm

/-! ### Part 3c: Every `τ`-Parametrized `q`-Fiber Is an Affinely Parametrized Null Geodesic -/

private lemma d78_christoffelAction_mulVec (g : MetricField) (x v : MPt)
    (hdet : (g x).det ≠ 0) (a : Index) :
    ((g x).mulVec (christoffelAction g x v v)) a =
      ∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g x) b c a * v b * v c := by
  unfold christoffelAction connection
  simp only [Matrix.mulVec, dotProduct, ordinaryMetricInverse]
  calc ∑ m : Index, g x a m * ∑ b : Index, ∑ c : Index,
          (∑ d : Index, (g x)⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g x) b c d) * v b * v c
      = ∑ b : Index, ∑ c : Index,
          (∑ d : Index, (∑ m : Index, g x a m * (g x)⁻¹ m d) * CoordinateCurvature.lowerConnection (metricFirst g x) b c d) * v b * v c := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g x) b c a * v b * v c := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        congr 2
        have hmul : ∀ d : Index, (∑ m : Index, g x a m * (g x)⁻¹ m d) = if a = d then 1 else 0 := by
          intro d
          change (g x * (g x)⁻¹) a d = _
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
        simp_rw [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma d78_tau_ray_is_null_geodesic (hOsg : T_holo_osgood)
    {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau)
    (g : MetricField) (hRec : CalibratedAffineRecovers C g) :
    ∀ᶠ x0 in 𝓝 (0 : MPt),
      ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
        (D : Set ℂ) (u0 : ℂ),
        IsOpen D → u0 ∈ D → gamma u0 = x0 →
        DifferentiableOn ℂ gamma D → DifferentiableOn ℂ z D →
        (∀ u ∈ D, AtlasInChart C.O (C.Q (gamma u) ab1 ab2 (z u)) i ∧
          atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i = zc) →
        ∀ lam : ℂ, lam ≠ 0 →
          (∀ u ∈ D, C.tau (gamma u) ab1 ab2 (z u) i = C.tau (gamma u0) ab1 ab2 (z u0) i + lam * (u - u0)) →
          metricPair (g (gamma u0)) (deriv gamma u0) (deriv gamma u0) = 0 ∧
          HasDerivAt (deriv gamma)
            (-christoffelAction g (gamma u0) (deriv gamma u0) (deriv gamma u0)) u0 := by
  have hLocAll := d78_local_jA_inv hOsg C hInc hLift
  obtain ⟨W_inc, hW_inc, hWhol⟩ := hInc.2.2.1
  have hgAn_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) x :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (hRec.1 a b).eventually_analyticAt
  filter_upwards [hInc.2.2.2.eventually_nhds, hLocAll,
    hRec.2.eventually_nhds, hgAn_ev, hW_inc]
    with x0 hxSkyEv hxLoc hxRecEv hxGAn hxWinc
  intro i zc ab1 ab2 gamma z D u0 hDopen hu0 hgx0 hgamD hzD hInD lam _ htauLin
  subst hgx0
  have hxRec := hxRecEv.self_of_nhds
  have hi0 : AtlasInChart C.O (C.Q (gamma u0) ab1 ab2 (z u0)) i := (hInD u0 hu0).1
  have hzc0 : atlasCoord C.phi (C.Q (gamma u0) ab1 ab2 (z u0)) i = zc := (hInD u0 hu0).2
  obtain ⟨hqAn, htauAn, e, hsrc, heq, _, _, hsymm1An, hsymm21An, hsymm22An⟩ :=
    hxLoc ab1 ab2 (z u0) i hi0
  let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
  let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
  let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
  have heq' : ∀ y, e y = jA y := heq
  let tau0 : ℂ := tauF (gamma u0, z u0)
  have hqDiff0 : DifferentiableAt ℂ q (gamma u0, z u0) := (d78_analyticAt_pi hqAn).differentiableAt
  have htauDiff0 : DifferentiableAt ℂ tauF (gamma u0, z u0) := htauAn.differentiableAt
  have hpath0 : HasDerivAt (fun u => (gamma u, z u)) (deriv gamma u0, deriv z u0) u0 :=
    d78_hasDerivAt_prodMk (hgamD.differentiableAt (hDopen.mem_nhds hu0)).hasDerivAt
      (hzD.differentiableAt (hDopen.mem_nhds hu0)).hasDerivAt
  -- First prove nullity at `u0` (and in fact at every nearby `y`)
  have hq0_ker : fderiv ℂ q (gamma u0, z u0) (deriv gamma u0, deriv z u0) = 0 := by
    have h1 := hqDiff0.hasFDerivAt.comp_hasDerivAt u0 hpath0
    have h2 : HasDerivAt (fun u => q (gamma u, z u)) 0 u0 :=
      (hasDerivAt_const u0 zc).congr_of_eventuallyEq (Filter.Eventually.mono (hDopen.mem_nhds hu0) fun u hu => (hInD u hu).2)
    exact h1.unique h2
  have htau0_der : fderiv ℂ tauF (gamma u0, z u0) (deriv gamma u0, deriv z u0) = lam := by
    have h1 := htauDiff0.hasFDerivAt.comp_hasDerivAt u0 hpath0
    have h2 : HasDerivAt (fun u => tauF (gamma u, z u)) lam u0 := by
      have hlin : HasDerivAt (fun u => tau0 + lam * (u - u0)) lam u0 :=
        ((((hasDerivAt_id u0).sub_const u0).const_mul lam).const_add tau0).congr_deriv (mul_one lam)
      exact hlin.congr_of_eventuallyEq (Filter.Eventually.mono (hDopen.mem_nhds hu0) fun u hu => htauLin u hu)
    exact h1.unique h2
  have hNull0 : metricPair (g (gamma u0)) (deriv gamma u0) (deriv gamma u0) = 0 := by
    have hp := hxRec.2.2 ab1 ab2 (z u0) i hi0 (deriv gamma u0) (deriv z u0) hq0_ker (deriv gamma u0)
    rw [hp]
    unfold affineVerticalPairing
    rw [htau0_der]
    have hsk0 : skyKod C.phi C.alpha C.Q (gamma u0) (deriv gamma u0) ab1 ab2 (z u0) i = 0 := by
      unfold skyKod
      have hsplit : fderiv ℂ (fun x' => q (x', z u0)) (gamma u0) (deriv gamma u0) +
          fderiv ℂ (fun z' => q (gamma u0, z')) (z u0) (deriv z u0) = 0 := by
        have h1 : HasFDerivAt (fun x' : MPt => (x', z u0)) (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)) (gamma u0) :=
          (hasFDerivAt_id (gamma u0)).prodMk (hasFDerivAt_const (z u0) (gamma u0))
        have h2 : HasFDerivAt (fun z' : ℂ × ℂ => (gamma u0, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) (z u0) :=
          (hasFDerivAt_const (gamma u0) (z u0)).prodMk (hasFDerivAt_id (z u0))
        have h1' : fderiv ℂ (fun x' => q (x', z u0)) (gamma u0) (deriv gamma u0) =
            fderiv ℂ q (gamma u0, z u0) (deriv gamma u0, 0) :=
          congrArg (fun f => f (deriv gamma u0)) (hqDiff0.hasFDerivAt.comp (gamma u0) h1).fderiv
        have h2' : fderiv ℂ (fun z' => q (gamma u0, z')) (z u0) (deriv z u0) =
            fderiv ℂ q (gamma u0, z u0) (0, deriv z u0) :=
          congrArg (fun f => f (deriv z u0)) (hqDiff0.hasFDerivAt.comp (z u0) h2).fderiv
        rw [h1', h2', ← map_add]
        simpa using hq0_ker
      have hleg := hxSkyEv.self_of_nhds.2.2.1 ab1 ab2 (z u0) i hi0 (deriv z u0)
      have hadd := congrArg (C.alpha i (q (gamma u0, z u0))) hsplit
      rw [map_add, map_zero, hleg, add_zero] at hadd
      exact hadd
    rw [hsk0, mul_zero]
  refine ⟨hNull0, ?_⟩
  -- Define the smooth scaled velocity field `vField(y) := lam • fderiv (e.symm ·.1) (jA y) (0, 1)`
  let vwField : MPt × (ℂ × ℂ) → MPt × (ℂ × ℂ) := fun y => lam • fderiv ℂ e.symm (jA y) (0, 1)
  let vField : MPt × (ℂ × ℂ) → MPt := fun y => (vwField y).1
  let wField : MPt × (ℂ × ℂ) → ℂ × ℂ := fun y => (vwField y).2
  have hsymm_an : AnalyticAt ℂ e.symm (jA (gamma u0, z u0)) :=
    (d78_analyticAt_pi hsymm1An).prod (hsymm21An.prod hsymm22An)
  have hjA_an : AnalyticAt ℂ jA (gamma u0, z u0) := (d78_analyticAt_pi hqAn).prod htauAn
  have hfd_an : AnalyticAt ℂ (fun y => fderiv ℂ e.symm (jA y) (0, 1)) (gamma u0, z u0) :=
    (d78_analyticAt_fderiv_apply hsymm_an (0, 1)).comp_of_eq hjA_an rfl
  have hvwF_an : AnalyticAt ℂ vwField (gamma u0, z u0) :=
    (analyticAt_const (v := lam)).smul hfd_an
  have hvF_an : AnalyticAt ℂ vField (gamma u0, z u0) := analyticAt_fst.comp_of_eq hvwF_an rfl
  -- On a neighborhood of `u0`, `(gamma u, z u) = e.symm (zc, tau0 + lam * (u - u0))`
  have hpath_eq : (fun u => (gamma u, z u)) =ᶠ[𝓝 u0] fun u => e.symm (zc, tau0 + lam * (u - u0)) := by
    have hcont : ContinuousAt (fun u => (gamma u, z u)) u0 :=
      (hgamD.differentiableAt (hDopen.mem_nhds hu0)).continuousAt.prodMk
        (hzD.differentiableAt (hDopen.mem_nhds hu0)).continuousAt
    filter_upwards [hDopen.mem_nhds hu0, hcont.tendsto.eventually (e.open_source.mem_nhds hsrc)] with u hu hmem
    have h1 := e.left_inv hmem
    rw [heq' (gamma u, z u)] at h1
    change e.symm (q (gamma u, z u), tauF (gamma u, z u)) = (gamma u, z u) at h1
    have hq_u : q (gamma u, z u) = zc := (hInD u hu).2
    have ht_u : tauF (gamma u, z u) = tau0 + lam * (u - u0) := htauLin u hu
    rw [hq_u, ht_u] at h1
    exact h1.symm
  have hgam_eq : gamma =ᶠ[𝓝 u0] fun u => (e.symm (zc, tau0 + lam * (u - u0))).1 :=
    hpath_eq.mono fun u hu => congrArg Prod.fst hu
  have hgam_an : AnalyticAt ℂ gamma u0 := by
    have hlin : AnalyticAt ℂ (fun u => (zc, tau0 + lam * (u - u0))) u0 :=
      analyticAt_const.prod (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
    have h0' : (zc, tau0 + lam * (u0 - u0)) = jA (gamma u0, z u0) :=
      Prod.ext hzc0.symm (by simp [jA, tau0])
    have hsymm_an' : AnalyticAt ℂ e.symm (zc, tau0 + lam * (u0 - u0)) := by rw [h0']; exact hsymm_an
    exact ((analyticAt_fst.comp_of_eq hsymm_an' rfl).comp_of_eq hlin rfl).congr hgam_eq.symm
  -- On a neighborhood of `(gamma u0, z u0)`, `fderiv q y (vwField y) = 0`, `fderiv tauF y (vwField y) = lam`,
  -- and `metricPair (g y.1) (vField y) (vField y) = 0`
  have hNearAll : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (gamma u0, z u0),
      AtlasInChart C.O (C.Q y.1 ab1 ab2 y.2) i ∧
      y ∈ e.source ∧
      (∀ a b : Index, g y.1 a b = g y.1 b a) ∧
      (∀ (v : MPt) (w : ℂ × ℂ), fderiv ℂ q y (v, w) = 0 →
        ∀ u : MPt, metricPair (g y.1) v u = affineVerticalPairing C y.1 ab1 ab2 y.2 i v w u) ∧
      (∀ w' : ℂ × ℂ, C.alpha i (q y) (fderiv ℂ (fun z' => q (y.1, z')) y.2 w') = 0) ∧
      DifferentiableAt ℂ q y ∧ DifferentiableAt ℂ tauF y ∧
      DifferentiableAt ℂ jA y ∧ DifferentiableAt ℂ e.symm (jA y) ∧
      fderiv ℂ q y (vwField y) = 0 ∧
      fderiv ℂ tauF y (vwField y) = lam ∧
      metricPair (g y.1) (vField y) (vField y) = 0 := by
    have hfst : Tendsto Prod.fst (𝓝 (gamma u0, z u0)) (𝓝 (gamma u0)) := continuous_fst.continuousAt.tendsto
    have hInEv : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (gamma u0, z u0), AtlasInChart C.O (C.Q y.1 ab1 ab2 y.2) i := by
      obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol ab1 ab2 (gamma u0, z u0) ⟨hxWinc, Set.mem_univ _⟩
      have hmemJI : atlasCoord C.phi (C.Q (gamma u0) ab1 ab2 (z u0)) j ∈ C.O j i :=
        (d78_atlasCoord_overlap hInc.1 hNearJ.self_of_nhds hi0).1
      filter_upwards [hNearJ, hDiffJ.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j i).1.mem_nhds hmemJI)]
        with y hy1 hy2
      exact (d78_atlasInChart_of_trans hInc.1 hy1 hy2).1
    filter_upwards [hInEv, e.open_source.mem_nhds hsrc, hfst.eventually hxRecEv,
      hfst.eventually hxSkyEv, (d78_analyticAt_pi hqAn).eventually_analyticAt, htauAn.eventually_analyticAt,
      hjA_an.continuousAt.tendsto.eventually hsymm_an.eventually_analyticAt]
      with y hyIn hySrc hyRec hySky hyqAn hytAn hysymmAn
    have hqDy : DifferentiableAt ℂ q y := hyqAn.differentiableAt
    have htDy : DifferentiableAt ℂ tauF y := hytAn.differentiableAt
    have hjADy : DifferentiableAt ℂ jA y := hqDy.prodMk htDy
    have hsymmDy : DifferentiableAt ℂ e.symm (jA y) := hysymmAn.differentiableAt
    have hcomp_id : (jA ∘ e.symm) =ᶠ[𝓝 (jA y)] id := by
      filter_upwards [e.open_target.mem_nhds (by rw [← heq' y]; exact e.map_source hySrc)] with u hu
      show jA (e.symm u) = u
      rw [← heq' (e.symm u)]; exact e.right_inv hu
    have hfd_unit : fderiv ℂ jA y (fderiv ℂ e.symm (jA y) (0, 1)) = (0, 1) := by
      have h1 : fderiv ℂ (jA ∘ e.symm) (jA y) (0, 1) = (0, 1) := by
        rw [hcomp_id.fderiv_eq, fderiv_id]; rfl
      have hleft : e.symm (jA y) = y := by rw [← heq' y]; exact e.left_inv hySrc
      have h2 := fderiv_comp (jA y) (by rw [hleft]; exact hjADy) hsymmDy
      rw [hleft] at h2; rw [h2] at h1; exact h1
    have hjA_fd : fderiv ℂ jA y = (fderiv ℂ q y).prod (fderiv ℂ tauF y) :=
      (hqDy.hasFDerivAt.prodMk htDy.hasFDerivAt).fderiv
    rw [hjA_fd] at hfd_unit
    have hq_u : fderiv ℂ q y (fderiv ℂ e.symm (jA y) (0, 1)) = 0 := congrArg Prod.fst hfd_unit
    have ht_u : fderiv ℂ tauF y (fderiv ℂ e.symm (jA y) (0, 1)) = 1 := congrArg Prod.snd hfd_unit
    have hq_vw : fderiv ℂ q y (vwField y) = 0 := by
      change fderiv ℂ q y (lam • fderiv ℂ e.symm (jA y) (0, 1)) = 0
      rw [map_smul, hq_u, smul_zero]
    have ht_vw : fderiv ℂ tauF y (vwField y) = lam := by
      change fderiv ℂ tauF y (lam • fderiv ℂ e.symm (jA y) (0, 1)) = lam
      rw [map_smul, ht_u, smul_eq_mul, mul_one]
    have hnull_y : metricPair (g y.1) (vField y) (vField y) = 0 := by
      have hp := hyRec.2.2 ab1 ab2 y.2 i hyIn (vField y) (wField y) hq_vw (vField y)
      rw [hp]; unfold affineVerticalPairing; rw [ht_vw]
      have hsk0 : skyKod C.phi C.alpha C.Q y.1 (vField y) ab1 ab2 y.2 i = 0 := by
        unfold skyKod
        have h1 : HasFDerivAt (fun x' : MPt => (x', y.2)) (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)) y.1 :=
          (hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)
        have h2 : HasFDerivAt (fun z' : ℂ × ℂ => (y.1, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) y.2 :=
          (hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2)
        have hsplit : fderiv ℂ (fun x' => q (x', y.2)) y.1 (vField y) +
            fderiv ℂ (fun z' => q (y.1, z')) y.2 (wField y) = 0 := by
          have h1' : fderiv ℂ (fun x' => q (x', y.2)) y.1 (vField y) = fderiv ℂ q y (vField y, 0) :=
            congrArg (fun f => f (vField y)) (hqDy.hasFDerivAt.comp y.1 h1).fderiv
          have h2' : fderiv ℂ (fun z' => q (y.1, z')) y.2 (wField y) = fderiv ℂ q y (0, wField y) :=
            congrArg (fun f => f (wField y)) (hqDy.hasFDerivAt.comp y.2 h2).fderiv
          rw [h1', h2', ← map_add]
          simpa using hq_vw
        have hadd := congrArg (C.alpha i (q y)) hsplit
        rw [map_add, map_zero, hySky.2.2.1 ab1 ab2 y.2 i hyIn (wField y), add_zero] at hadd
        exact hadd
      rw [hsk0, mul_zero]
    exact ⟨hyIn, hySrc, hyRec.1, hyRec.2.2 ab1 ab2 y.2 i hyIn, hySky.2.2.1 ab1 ab2 y.2 i hyIn,
      hqDy, htDy, hjADy, hsymmDy, hq_vw, ht_vw, hnull_y⟩
  -- For `u` near `u0`, `(deriv gamma u, deriv z u) = vwField (gamma u, z u)`
  have hvw_path : (fun u => (deriv gamma u, deriv z u)) =ᶠ[𝓝 u0] fun u => vwField (gamma u, z u) := by
    have hcont : ContinuousAt (fun u => (gamma u, z u)) u0 :=
      (hgamD.differentiableAt (hDopen.mem_nhds hu0)).continuousAt.prodMk
        (hzD.differentiableAt (hDopen.mem_nhds hu0)).continuousAt
    filter_upwards [hpath_eq.eventually_nhds, hDopen.mem_nhds hu0,
      hcont.tendsto.eventually hNearAll] with u huEq huD hyAll
    have hlin_d : HasDerivAt (fun s => (zc, tau0 + lam * (s - u0))) ((0 : Fin 5 → ℂ), lam) u :=
      d78_hasDerivAt_prodMk (hasDerivAt_const u zc)
        ((((hasDerivAt_id u).sub_const u0).const_mul lam).const_add tau0 |>.congr_deriv (mul_one lam))
    have hja_eq : (zc, tau0 + lam * (u - u0)) = jA (gamma u, z u) :=
      Prod.ext (hInD u huD).2.symm (htauLin u huD).symm
    have hsymm_u : DifferentiableAt ℂ e.symm (zc, tau0 + lam * (u - u0)) := by
      rw [hja_eq]; exact hyAll.2.2.2.2.2.2.2.2.1
    have hd_rhs := hsymm_u.hasFDerivAt.comp_hasDerivAt u hlin_d
    have hd_lhs : HasDerivAt (fun s => (gamma s, z s)) (deriv gamma u, deriv z u) u :=
      d78_hasDerivAt_prodMk (hgamD.differentiableAt (hDopen.mem_nhds huD)).hasDerivAt
        (hzD.differentiableAt (hDopen.mem_nhds huD)).hasDerivAt
    have heq_d := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq huEq)
    rw [hja_eq] at heq_d
    rw [heq_d]
    have hsm : ((0 : Fin 5 → ℂ), lam) = lam • ((0 : Fin 5 → ℂ), (1 : ℂ)) := by ext <;> simp
    dsimp only [vwField]
    rw [hsm, map_smul]
  -- Now prove the geodesic equation coordinatewise: `g(x0) * γ''(u0) = - g(x0) * Γ(x0)(v0, v0)`
  have hgam_d2 : HasDerivAt (deriv gamma) (deriv (deriv gamma) u0) u0 :=
    hgam_an.deriv.differentiableAt.hasDerivAt
  have hEqMat : (g (gamma u0)).mulVec (deriv (deriv gamma) u0) =
      -((g (gamma u0)).mulVec (christoffelAction g (gamma u0) (deriv gamma u0) (deriv gamma u0))) := by
    funext a
    let y0 : MPt × (ℂ × ℂ) := (gamma u0, z u0)
    let v0 : MPt := deriv gamma u0
    let w0 : ℂ × ℂ := deriv z u0
    have hvw0_eq : vwField y0 = (v0, w0) := hvw_path.self_of_nhds.symm
    have hv0_eq : vField y0 = v0 := congrArg Prod.fst hvw0_eq
    -- Way 2: differentiate `u ↦ ∑ b, g (gamma u) a b * deriv gamma u b` directly
    have hWay2 : HasDerivAt (fun u => ∑ b : Index, g (gamma u) a b * deriv gamma u b)
        (∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) c a b * v0 c * v0 b +
          ∑ b : Index, g (gamma u0) a b * deriv (deriv gamma) u0 b) u0 := by
      have hterm : ∀ b : Index, HasDerivAt (fun u => g (gamma u) a b * deriv gamma u b)
          ((∑ c : Index, metricFirst g (gamma u0) c a b * v0 c) * v0 b +
            g (gamma u0) a b * deriv (deriv gamma) u0 b) u0 := by
        intro b
        have hg_comp : HasDerivAt (fun u => g (gamma u) a b)
            (fderiv ℂ (fun x => g x a b) (gamma u0) v0) u0 :=
          (hxGAn a b).differentiableAt.hasFDerivAt.comp_hasDerivAt u0
            (hgamD.differentiableAt (hDopen.mem_nhds hu0)).hasDerivAt
        have hg_exp : fderiv ℂ (fun x => g x a b) (gamma u0) v0 =
            ∑ c : Index, metricFirst g (gamma u0) c a b * v0 c := by
          conv_lhs => rw [d78_pi_sum_single v0]
          rw [map_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_smul, smul_eq_mul,
            ← ActualSpinTaylor.coordPartial_eq_fderiv (fun x => g x a b) (gamma u0) (hxGAn a b).differentiableAt c, mul_comm]
          rfl
        rw [hg_exp] at hg_comp
        have hdb : HasDerivAt (fun u => deriv gamma u b) (deriv (deriv gamma) u0 b) u0 :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt.comp_hasDerivAt u0 hgam_d2
        exact hg_comp.mul hdb
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hterm b
      refine hsum.congr_deriv ?_
      rw [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    -- Way 1: for `u` near `u0`, `∑ b, g (gamma u) a b * deriv gamma u b = lam * C.alpha i zc (fderiv q (gamma u, z u) (Pi.single a 1, 0))`
    have hP_eq : (fun u => ∑ b : Index, g (gamma u) a b * deriv gamma u b) =ᶠ[𝓝 u0]
        fun u => lam * C.alpha i zc (fderiv ℂ q (gamma u, z u) (Pi.single a 1, 0)) := by
      have hcont : ContinuousAt (fun u => (gamma u, z u)) u0 :=
        (hgamD.differentiableAt (hDopen.mem_nhds hu0)).continuousAt.prodMk
          (hzD.differentiableAt (hDopen.mem_nhds hu0)).continuousAt
      filter_upwards [hDopen.mem_nhds hu0, hvw_path, hcont.tendsto.eventually hNearAll]
        with u huD hvwu hyAll
      have hpair := hyAll.2.2.2.1 (vField (gamma u, z u)) (wField (gamma u, z u))
        hyAll.2.2.2.2.2.2.2.2.2.1 (Pi.single a 1)
      have hv_u : deriv gamma u = vField (gamma u, z u) := congrArg Prod.fst hvwu
      rw [hv_u]
      have hLHS : ∑ b : Index, g (gamma u) a b * vField (gamma u, z u) b =
          metricPair (g (gamma u)) (vField (gamma u, z u)) (Pi.single a 1) := by
        unfold metricPair
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [hyAll.2.2.1 a b]; simp [mul_comm]
        · intro c _ hc; simp [Pi.single_eq_of_ne hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hpair]
      unfold affineVerticalPairing skyKod
      rw [hyAll.2.2.2.2.2.2.2.2.2.2.1]
      congr 1
      have hq_zc : atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i = zc := (hInD u huD).2
      rw [hq_zc]
      congr 1
      have h1 : HasFDerivAt (fun x' : MPt => (x', z u)) (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)) (gamma u) :=
        (hasFDerivAt_id (gamma u)).prodMk (hasFDerivAt_const (z u) (gamma u))
      exact congrArg (fun f => f (Pi.single a 1)) (hyAll.2.2.2.2.2.1.hasFDerivAt.comp (gamma u) h1).fderiv
    -- Differentiate the RHS of `hP_eq` using symmetry of the second derivative of `q`
    have hq_an_vec : AnalyticAt ℂ q y0 := d78_analyticAt_pi hqAn
    have hq_cd2 : ContDiffAt ℂ 2 q y0 := hq_an_vec.contDiffAt
    have hfd_ea_an : AnalyticAt ℂ (fun y => fderiv ℂ q y (Pi.single a 1, 0)) y0 :=
      d78_analyticAt_fderiv_apply hq_an_vec (Pi.single a 1, 0)
    have hWay1_raw : HasDerivAt (fun u => lam * C.alpha i zc (fderiv ℂ q (gamma u, z u) (Pi.single a 1, 0)))
        (lam * C.alpha i zc (fderiv ℂ (fun y => fderiv ℂ q y (Pi.single a 1, 0)) y0 (v0, w0))) u0 := by
      have h1 := hfd_ea_an.differentiableAt.hasFDerivAt.comp_hasDerivAt u0 hpath0
      have h2 := (C.alpha i zc).hasFDerivAt.comp_hasDerivAt u0 h1
      exact h2.const_mul lam
    have hSymmSnd : fderiv ℂ (fun y => fderiv ℂ q y (Pi.single a 1, 0)) y0 (v0, w0) =
        fderiv ℂ (fun y => fderiv ℂ q y (v0, w0)) y0 (Pi.single a 1, 0) := by
      have hsym := (hq_cd2.isSymmSndFDerivAt (by simp)).eq (Pi.single a 1, 0) (v0, w0)
      have hL : fderiv ℂ (fun y => fderiv ℂ q y (Pi.single a 1, 0)) y0 (v0, w0) =
          fderiv ℂ (fderiv ℂ q) y0 (v0, w0) (Pi.single a 1, 0) := by
        have h1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) (Pi.single a 1, 0)) (fderiv ℂ q y))
            ((ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) (Pi.single a 1, 0)).comp (fderiv ℂ (fderiv ℂ q) y0)) y0 :=
          (ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) (Pi.single a 1, 0)).hasFDerivAt.comp y0 hq_an_vec.fderiv.differentiableAt.hasFDerivAt
        exact congrArg (fun f => f (v0, w0)) h1.fderiv
      have hR : fderiv ℂ (fun y => fderiv ℂ q y (v0, w0)) y0 (Pi.single a 1, 0) =
          fderiv ℂ (fderiv ℂ q) y0 (Pi.single a 1, 0) (v0, w0) := by
        have h1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) (v0, w0)) (fderiv ℂ q y))
            ((ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) (v0, w0)).comp (fderiv ℂ (fderiv ℂ q) y0)) y0 :=
          (ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) (v0, w0)).hasFDerivAt.comp y0 hq_an_vec.fderiv.differentiableAt.hasFDerivAt
        exact congrArg (fun f => f (Pi.single a 1, 0)) h1.fderiv
      rw [hL, hR, hsym]
    -- Differentiate `y ↦ fderiv q y (vwField y) = 0` in direction `(Pi.single a 1, 0)` at `y0`
    -- via finite-dimensional coordinate expansion (avoids `clm_apply`)
    have hBilin0 : fderiv ℂ (fun y => fderiv ℂ q y (v0, w0)) y0 (Pi.single a 1, 0) +
        fderiv ℂ q y0 (fderiv ℂ vwField y0 (Pi.single a 1, 0)) = 0 := by
      funext m
      have hdecomp : ∀ (L : (MPt × (ℂ × ℂ)) →L[ℂ] (Fin 5 → ℂ)) (vw : MPt × (ℂ × ℂ)),
          L vw m = (∑ p : Index, L (Pi.single p 1, 0) m * vw.1 p) +
            L (0, (1, 0)) m * vw.2.1 + L (0, (0, 1)) m * vw.2.2 := by
        intro L vw
        have hv_dec : vw = (∑ p : Index, vw.1 p • (Pi.single p 1, (0 : ℂ × ℂ))) +
            vw.2.1 • ((0 : MPt), ((1 : ℂ), (0 : ℂ))) + vw.2.2 • ((0 : MPt), ((0 : ℂ), (1 : ℂ))) := by
          apply Prod.ext
          · funext p; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
          · apply Prod.ext <;> simp [Prod.snd_sum]
        conv_lhs => rw [hv_dec]
        simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hmul_c : (∑ p : Index, vw.1 p * L (Pi.single p 1, 0) m) =
            ∑ p : Index, L (Pi.single p 1, 0) m * vw.1 p :=
          Finset.sum_congr rfl fun p _ => mul_comm _ _
        rw [hmul_c]
        ring
      have hev0 : (fun y => fderiv ℂ q y (vwField y) m) =ᶠ[𝓝 y0] fun _ => (0 : ℂ) :=
        hNearAll.mono fun y hy => congrFun hy.2.2.2.2.2.2.2.2.2.1 m
      have hfd_zero : fderiv ℂ (fun y => fderiv ℂ q y (vwField y) m) y0 (Pi.single a 1, 0) = 0 := by
        rw [hev0.fderiv_eq]; simp
      have hbasisD : ∀ e0 : MPt × (ℂ × ℂ), HasFDerivAt (fun y => fderiv ℂ q y e0 m)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).comp
            ((ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) e0).comp (fderiv ℂ (fderiv ℂ q) y0))) y0 := fun e0 =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).hasFDerivAt.comp y0
          ((ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) e0).hasFDerivAt.comp y0
            hq_an_vec.fderiv.differentiableAt.hasFDerivAt)
      have hvw1D : ∀ p : Index, HasFDerivAt (fun y => (vwField y).1 p)
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).comp
            (fderiv ℂ vwField y0)) y0 := fun p =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).hasFDerivAt.comp y0
          hvwF_an.differentiableAt.hasFDerivAt
      have hvw21D : HasFDerivAt (fun y => (vwField y).2.1)
          (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).comp
            (fderiv ℂ vwField y0)) y0 :=
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).hasFDerivAt.comp y0
          hvwF_an.differentiableAt.hasFDerivAt
      have hvw22D : HasFDerivAt (fun y => (vwField y).2.2)
          (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).comp
            (fderiv ℂ vwField y0)) y0 :=
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).hasFDerivAt.comp y0
          hvwF_an.differentiableAt.hasFDerivAt
      have hsumD := (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
          (hbasisD (Pi.single p 1, 0)).mul (hvw1D p)).add
        ((hbasisD (0, (1, 0))).mul hvw21D) |>.add ((hbasisD (0, (0, 1))).mul hvw22D)
      have heq_fun : (fun y => fderiv ℂ q y (vwField y) m) =
          fun y => (∑ p : Index, fderiv ℂ q y (Pi.single p 1, 0) m * (vwField y).1 p) +
            fderiv ℂ q y (0, (1, 0)) m * (vwField y).2.1 +
            fderiv ℂ q y (0, (0, 1)) m * (vwField y).2.2 :=
        funext fun y => hdecomp (fderiv ℂ q y) (vwField y)
      have hsumD_fd : fderiv ℂ (fun y =>
          (∑ p : Index, fderiv ℂ q y (Pi.single p 1, 0) m * (vwField y).1 p) +
            fderiv ℂ q y (0, (1, 0)) m * (vwField y).2.1 +
            fderiv ℂ q y (0, (0, 1)) m * (vwField y).2.2) y0 = _ := hsumD.fderiv
      rw [heq_fun, hsumD_fd] at hfd_zero
      have hR : fderiv ℂ (fun y => fderiv ℂ q y (v0, w0)) y0 (Pi.single a 1, 0) m =
          fderiv ℂ (fderiv ℂ q) y0 (Pi.single a 1, 0) (v0, w0) m := by
        have h1 := (ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) (v0, w0)).hasFDerivAt.comp y0
          hq_an_vec.fderiv.differentiableAt.hasFDerivAt
        exact congrFun (congrArg (fun f => f (Pi.single a 1, 0)) h1.fderiv) m
      rw [Pi.add_apply, hR,
        hdecomp (fderiv ℂ (fderiv ℂ q) y0 (Pi.single a 1, 0)) (v0, w0),
        hdecomp (fderiv ℂ q y0) (fderiv ℂ vwField y0 (Pi.single a 1, 0))]
      have hfd_exp : (∑ p : Index, (fderiv ℂ q y0 (Pi.single p 1, 0) m * (fderiv ℂ vwField y0 (Pi.single a 1, 0)).1 p +
            (vwField y0).1 p * fderiv ℂ (fderiv ℂ q) y0 (Pi.single a 1, 0) (Pi.single p 1, 0) m)) +
          (fderiv ℂ q y0 (0, (1, 0)) m * (fderiv ℂ vwField y0 (Pi.single a 1, 0)).2.1 +
            (vwField y0).2.1 * fderiv ℂ (fderiv ℂ q) y0 (Pi.single a 1, 0) (0, (1, 0)) m) +
          (fderiv ℂ q y0 (0, (0, 1)) m * (fderiv ℂ vwField y0 (Pi.single a 1, 0)).2.2 +
            (vwField y0).2.2 * fderiv ℂ (fderiv ℂ q) y0 (Pi.single a 1, 0) (0, (0, 1)) m) = 0 := by
        simpa only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
          d78_clm_fst_apply, d78_clm_snd_apply, smul_eq_mul] using hfd_zero
      simp_rw [Finset.sum_add_distrib] at hfd_exp
      rw [hvw0_eq] at hfd_exp
      dsimp only at hfd_exp
      have hm1 : (∑ p : Index, v0 p * fderiv ℂ (fderiv ℂ q) y0 (Pi.single a 1, 0) (Pi.single p 1, 0) m) =
          ∑ p : Index, fderiv ℂ (fderiv ℂ q) y0 (Pi.single a 1, 0) (Pi.single p 1, 0) m * v0 p :=
        Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [hm1] at hfd_exp
      rw [Pi.zero_apply]
      linear_combination hfd_exp
    -- Apply `lam * C.alpha i zc` to `hBilin0`
    have hAlphaVal : lam * C.alpha i zc (fderiv ℂ (fun y => fderiv ℂ q y (Pi.single a 1, 0)) y0 (v0, w0)) =
        -metricPair (g (gamma u0)) v0 (fderiv ℂ vField y0 (Pi.single a 1, 0)) := by
      rw [hSymmSnd]
      have hneg : fderiv ℂ (fun y => fderiv ℂ q y (v0, w0)) y0 (Pi.single a 1, 0) =
          -(fderiv ℂ q y0 (fderiv ℂ vwField y0 (Pi.single a 1, 0))) := eq_neg_of_add_eq_zero_left hBilin0
      rw [hneg, map_neg, mul_neg]
      congr 1
      let dvw := fderiv ℂ vwField y0 (Pi.single a 1, 0)
      have hdvw1 : dvw.1 = fderiv ℂ vField y0 (Pi.single a 1, 0) := by
        have h1 := (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp y0 hvwF_an.differentiableAt.hasFDerivAt
        exact (congrArg (fun f => f (Pi.single a 1, 0)) h1.fderiv).symm
      have hsplit : fderiv ℂ q y0 dvw = fderiv ℂ (fun x' => q (x', z u0)) (gamma u0) dvw.1 +
          fderiv ℂ (fun z' => q (gamma u0, z')) (z u0) dvw.2 := by
        have h1 : HasFDerivAt (fun x' : MPt => (x', z u0)) (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)) (gamma u0) :=
          (hasFDerivAt_id (gamma u0)).prodMk (hasFDerivAt_const (z u0) (gamma u0))
        have h2 : HasFDerivAt (fun z' : ℂ × ℂ => (gamma u0, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) (z u0) :=
          (hasFDerivAt_const (gamma u0) (z u0)).prodMk (hasFDerivAt_id (z u0))
        have h1' : fderiv ℂ (fun x' => q (x', z u0)) (gamma u0) dvw.1 = fderiv ℂ q y0 (dvw.1, 0) :=
          congrArg (fun f => f dvw.1) (hqDiff0.hasFDerivAt.comp (gamma u0) h1).fderiv
        have h2' : fderiv ℂ (fun z' => q (gamma u0, z')) (z u0) dvw.2 = fderiv ℂ q y0 (0, dvw.2) :=
          congrArg (fun f => f dvw.2) (hqDiff0.hasFDerivAt.comp (z u0) h2).fderiv
        rw [h1', h2', ← map_add]
        simp
      have hleg0 : C.alpha i zc (fderiv ℂ (fun z' => q (gamma u0, z')) (z u0) dvw.2) = 0 := by
        rw [← hzc0]; exact hxSkyEv.self_of_nhds.2.2.1 ab1 ab2 (z u0) i hi0 dvw.2
      rw [hsplit, map_add, hleg0, add_zero, hdvw1]
      have hpair := hxRec.2.2 ab1 ab2 (z u0) i hi0 v0 w0 hq0_ker (fderiv ℂ vField y0 (Pi.single a 1, 0))
      unfold affineVerticalPairing skyKod at hpair
      have htau0_der' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (gamma u0, z u0) (v0, w0) = lam :=
        htau0_der
      rw [htau0_der', hzc0] at hpair
      exact hpair.symm
    -- Differentiate `y ↦ metricPair (g y.1) (vField y) (vField y) = 0` in direction `(Pi.single a 1, 0)` at `y0`
    have hNullDeriv : -metricPair (g (gamma u0)) v0 (fderiv ℂ vField y0 (Pi.single a 1, 0)) =
        (1 / 2 : ℂ) * ∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) a b c * v0 b * v0 c := by
      have hev0 : (fun y : MPt × (ℂ × ℂ) => ∑ b : Index, ∑ c : Index, g y.1 b c * vField y b * vField y c) =ᶠ[𝓝 y0]
          fun _ => (0 : ℂ) := by
        filter_upwards [hNearAll] with y hy
        have h := hy.2.2.2.2.2.2.2.2.2.2.2
        unfold metricPair at h
        simp only [dotProduct, Matrix.mulVec] at h
        have heq_sum : (∑ b : Index, ∑ c : Index, g y.1 b c * vField y b * vField y c) =
            ∑ b : Index, vField y b * ∑ c : Index, g y.1 b c * vField y c := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rwa [heq_sum]
      have hfd_sum : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => ∑ b : Index, ∑ c : Index, g y.1 b c * vField y b * vField y c)
          (∑ b : Index, ∑ c : Index,
            ((v0 b * v0 c) • ((fderiv ℂ (fun x => g x b c) (gamma u0)).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) +
             (g (gamma u0) b c * v0 c) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).comp (fderiv ℂ vField y0)) +
             (g (gamma u0) b c * v0 b) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).comp (fderiv ℂ vField y0)))) y0 := by
        refine HasFDerivAt.fun_sum fun b _ => HasFDerivAt.fun_sum fun c _ => ?_
        have hgD0 : HasFDerivAt (fun x => g x b c) (fderiv ℂ (fun x => g x b c) (gamma u0))
            ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)) y0) := (hxGAn b c).differentiableAt.hasFDerivAt
        have hgD : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => g y.1 b c)
            ((fderiv ℂ (fun x => g x b c) (gamma u0)).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) y0 :=
          hgD0.comp y0 (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt
        have hvbD : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => vField y b)
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).comp (fderiv ℂ vField y0)) y0 :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt.comp y0 hvF_an.differentiableAt.hasFDerivAt
        have hvcD : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => vField y c)
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).comp (fderiv ℂ vField y0)) y0 :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).hasFDerivAt.comp y0 hvF_an.differentiableAt.hasFDerivAt
        have hprod := (hgD.mul hvbD).mul hvcD
        convert hprod using 1
        apply ContinuousLinearMap.ext
        intro d
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          d78_clm_fst_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply, smul_eq_mul, hv0_eq, y0]
        ring
      have hzero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => ∑ b : Index, ∑ c : Index, g y.1 b c * vField y b * vField y c)
          y0 (Pi.single a 1, 0) = 0 := by
        rw [hev0.fderiv_eq]; simp
      rw [hfd_sum.fderiv] at hzero
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, d78_clm_fst_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul] at hzero
      have hmp_exp : metricPair (g (gamma u0)) v0 (fderiv ℂ vField y0 (Pi.single a 1, 0)) =
          ∑ b : Index, ∑ c : Index, g (gamma u0) b c * v0 b * fderiv ℂ vField y0 (Pi.single a 1, 0) c := by
        unfold metricPair; simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      have hsym_sum : (∑ b : Index, ∑ c : Index, g (gamma u0) b c * v0 c * fderiv ℂ vField y0 (Pi.single a 1, 0) b) =
          metricPair (g (gamma u0)) v0 (fderiv ℂ vField y0 (Pi.single a 1, 0)) := by
        rw [hmp_exp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hxRec.1 c b]
      simp_rw [Finset.sum_add_distrib] at hzero
      rw [hsym_sum, ← hmp_exp] at hzero
      have hfirst : (∑ b : Index, ∑ c : Index,
            v0 b * v0 c * fderiv ℂ (fun x => g x b c) (gamma u0) (Pi.single a 1)) =
          ∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) a b c * v0 b * v0 c := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
          rw [← ActualSpinTaylor.coordPartial_eq_fderiv (fun x => g x b c) (gamma u0) (hxGAn b c).differentiableAt a]
          unfold metricFirst; ring
      rw [hfirst] at hzero
      linear_combination -(1 / 2 : ℂ) * hzero
    -- Equate Way 1 and Way 2!
    have hEqDer := hWay2.unique (hWay1_raw.congr_of_eventuallyEq hP_eq)
    rw [hAlphaVal, hNullDeriv] at hEqDer
    rw [Pi.neg_apply, d78_christoffelAction_mulVec g (gamma u0) (deriv gamma u0) hxRec.2.1 a]
    change ∑ b : Index, g (gamma u0) a b * deriv (deriv gamma) u0 b =
      -(∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (gamma u0)) b c a * v0 b * v0 c)
    have hlow : (∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (gamma u0)) b c a * v0 b * v0 c) =
        (∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) c a b * v0 c * v0 b) -
        (1 / 2 : ℂ) * (∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) a b c * v0 b * v0 c) := by
      have hmf_sym : ∀ c b, metricFirst g (gamma u0) c b a = metricFirst g (gamma u0) c a b := fun c b =>
        coordPartial_congr (hxRecEv.mono fun x hx => hx.1 b a) c
      have hswap : (∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) b c a * v0 b * v0 c) =
          ∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) c a b * v0 c * v0 b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hmf_sym b c]
      have hswap2 : (∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) c b a * v0 b * v0 c) =
          ∑ b : Index, ∑ c : Index, metricFirst g (gamma u0) c a b * v0 c * v0 b := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hmf_sym c b]; ring
      simp only [CoordinateCurvature.lowerConnection]
      have hsplit : ∀ b c : Index,
          (metricFirst g (gamma u0) b c a + metricFirst g (gamma u0) c b a - metricFirst g (gamma u0) a b c) / 2 *
            v0 b * v0 c =
          (1 / 2 : ℂ) * (metricFirst g (gamma u0) b c a * v0 b * v0 c) +
          (1 / 2 : ℂ) * (metricFirst g (gamma u0) c b a * v0 b * v0 c) -
          (1 / 2 : ℂ) * (metricFirst g (gamma u0) a b c * v0 b * v0 c) := fun b c => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hswap, hswap2]
      ring
    rw [hlow]
    linear_combination hEqDer
  have hFinal : deriv (deriv gamma) u0 =
      -christoffelAction g (gamma u0) (deriv gamma u0) (deriv gamma u0) := by
    have h1 := congrArg (g (gamma u0))⁻¹.mulVec hEqMat
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hxRec.2.1),
      Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hxRec.2.1), Matrix.one_mulVec] at h1
    exact h1
  rwa [← hFinal]


theorem S_5_7_d78_metric_ricci_bridge_v1_v1
    (hLift : T_d_7_raw_central_affine_lift)
    (hKodJet : T_4_3_kodaira_jet)
    (hSegre : T_4_3_sky_segre_frame)
    (hGlue : T_4_3_sky_glue)
    (hO00 : T_p1p1_section_O00_vec)
    (hOsg : T_holo_osgood) :
    T_5_7_d78_metric_ricci_bridge_v1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι C hInc hTor
    exact ⟨d78_sky_lift_unique hLift C hInc hTor, d78_trivial_torsor_rejected hLift C hInc⟩
  · intro ι C hInc hLiftC
    exact d78_local_jA_inv hOsg C hInc hLiftC
  · intro ι C hInc hTor hLiftC hMark0
    exact d78_derived_metric_exists_and_unique hOsg hSegre hKodJet hGlue hO00 C hInc hTor hLiftC hMark0
  · intro ι C hInc hLiftC g hRec
    exact d78_tau_ray_is_null_geodesic hOsg C hInc hLiftC g hRec

end ProjectiveTwistorEinsteinGerms.Cards

end
