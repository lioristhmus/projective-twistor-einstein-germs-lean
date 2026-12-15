module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_sky_frame_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_line_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O11

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h4b1_analyticAt_sum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ι : Type*} (s : Finset ι) (f : ι → E → F) (a : E)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : F)) a)
  | insert b t hb ih =>
    have heq : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h4b1_an_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    AnalyticAt ℂ (fun z => g (f z)) x :=
  hg.comp hf

private lemma h4b1_an_clm_eval {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {L : E → (F →L[ℂ] G)} {x : E} (hL : AnalyticAt ℂ L x) (v : F) :
    AnalyticAt ℂ (fun z => L z v) x :=
  ((ContinuousLinearMap.apply ℂ G v).analyticAt (L x)).comp hL

private lemma h4b1_analyticAt_prod_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (a : E)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x => ∏ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (1 : ℂ)) a)
  | insert b t hb ih =>
    have heq : (fun x => ∏ i ∈ insert b t, f i x) = fun x => f b x * ∏ i ∈ t, f i x := by
      funext x; exact Finset.prod_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h4b1_analyticAt_pi_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → (Fin n → ℂ)} {a : E}
    (hf : ∀ i : Fin n, AnalyticAt ℂ (fun x => f x i) a) :
    AnalyticAt ℂ f a := by
  have heq : f = fun x => ∑ i : Fin n, (f x i) • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    funext x j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : Fin n → ℂ)) a)
  | insert b t hb ih =>
    have heq2 : (fun x => ∑ i ∈ insert b t, (f x i) • (Pi.single i (1 : ℂ) : Fin n → ℂ)) =
        fun x => (f x b) • (Pi.single b (1 : ℂ) : Fin n → ℂ) +
          ∑ i ∈ t, (f x i) • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
      funext x; exact Finset.sum_insert hb
    rw [heq2]
    exact ((hf b).smul analyticAt_const).add ih

private lemma h4b1_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : E → Matrix n n ℂ) (a : E)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) a) :
    AnalyticAt ℂ (fun x => (M x).det) a := by
  have heq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M x (σ i) i := by
    funext x
    simp [Matrix.det_apply, Units.smul_def]
  rw [heq]
  exact h4b1_analyticAt_sum Finset.univ _ a fun σ _ =>
    analyticAt_const.mul (h4b1_analyticAt_prod_finset Finset.univ _ a fun i _ => hM (σ i) i)

private lemma h4b1_analyticAt_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : E → Matrix n n ℂ) (a : E)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) a) (i j : n) :
    AnalyticAt ℂ (fun x => (M x).adjugate i j) a := by
  have heq : (fun x => (M x).adjugate i j) =
      fun x => ((M x).updateRow j (Pi.single i 1)).det := by
    funext x; exact Matrix.adjugate_apply (M x) i j
  rw [heq]
  refine h4b1_analyticAt_det (fun x => (M x).updateRow j (Pi.single i 1)) a fun r c => ?_
  by_cases hr : r = j
  · subst hr
    have : (fun x : E => (M x).updateRow r (Pi.single i (1 : ℂ)) r c) =
        fun _ : E => (Pi.single i (1 : ℂ) : n → ℂ) c := by
      funext x; simp [Matrix.updateRow_self]
    rw [this]; exact analyticAt_const
  · have : (fun x : E => (M x).updateRow j (Pi.single i (1 : ℂ)) r c) = fun x => M x r c := by
      funext x; simp [Matrix.updateRow_ne hr]
    rw [this]; exact hM r c

private def finProj {m : ℕ} (i : Fin m) : (Fin m → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i

@[simp] private lemma finProj_apply {m : ℕ} (i : Fin m) (x : Fin m → ℂ) : finProj i x = x i := rfl

private abbrev p9Proj (i : Fin 5) : P9Pt →L[ℂ] ℂ := finProj i

private def p81ContactFormCLM (x : P9Pt) : P9Pt →L[ℂ] ℂ :=
  p9Proj 0 + x 2 • p9Proj 1 + x 3 • p9Proj 4

@[simp]

private lemma p81ContactFormCLM_apply (x v : P9Pt) :
    p81ContactFormCLM x v = p81ContactForm x v := by
  simp [p81ContactFormCLM, p81ContactForm]

private lemma h4b1_c_div_inv_mul {z a b : ℂ} (hz : z ≠ 0) (hb : b ≠ 0) :
    a / (z⁻¹ * b) = z * (a / b) := by
  field_simp [hz, hb]

private lemma h4b1_c_ratio_cancel {c0 c1 s11 s : ℂ} (hc1 : c1 ≠ 0) (hs11 : s11 ≠ 0) :
    c0 * s11 / (c1 * s11) * (c1 * s) = c0 * s := by
  field_simp [hc1, hs11]

private lemma h4b1_c_div_mul_cancel {a b c : ℂ} (hb : b ≠ 0) :
    a / b * c * b = a * c := by
  field_simp [hb]

private lemma h4b1_osgood_pi (hOsgood : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {U : Set E} {f : E → (Fin n → ℂ)}
    (hOU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  refine h4b1_analyticAt_pi_fin fun i => ?_
  have hfi : DifferentiableOn ℂ (fun y => f y i) U := fun y hy =>
    (finProj i).differentiableAt.comp_differentiableWithinAt y (hf y hy)
  exact hOsgood E U (fun y => f y i) hOU hfi x hx

private lemma h4b1_atlas_same_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) : AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hAtlas.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hAtlas.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private lemma h4b1_atlas_same_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have hcoc := hAtlas.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  exact ⟨hcoc.1, by rw [← hcoc.2, hpq.2, hqr.2]⟩

private lemma h4b1_atlas_inChart_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  have h2 : AtlasSame O φ (i, atlasCoord φ p i) p := h4b1_atlas_same_symm hAtlas h1
  have h3 : AtlasSame O φ p (j, atlasCoord φ p j) := ⟨hj, rfl⟩
  exact h4b1_atlas_same_trans hAtlas h2 h3

private lemma h4b1_atlas_same_inChart {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O q i) :
    AtlasInChart O p i ∧ atlasCoord φ p i = atlasCoord φ q i :=
  h4b1_atlas_same_trans hAtlas hpq (r := (i, atlasCoord φ q i)) ⟨hi, rfl⟩

private lemma h4b1_sky_coord_open_analytic
    (hOsgood : T_holo_osgood)
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt} {W : Set MPt}
    (hAtlas : IsHoloAtlas 5 U O φ) (hOW : IsOpen W)
    (hHol : ∀ a b, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2))
    (a b : Bool) (i : ι) :
    IsOpen {p : MPt × (ℂ × ℂ) | p.1 ∈ W ∧ AtlasInChart O (Q p.1 a b p.2) i} ∧
    AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i)
      {p : MPt × (ℂ × ℂ) | p.1 ∈ W ∧ AtlasInChart O (Q p.1 a b p.2) i} := by
  let D : Set (MPt × (ℂ × ℂ)) := {p | p.1 ∈ W ∧ AtlasInChart O (Q p.1 a b p.2) i}
  have hLoc : ∀ p ∈ D, (D ∈ 𝓝 p) ∧
      DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) p := by
    intro p hp
    obtain ⟨j, hj_ev, hj_diff⟩ := hHol a b p ⟨hp.1, trivial⟩
    have hj_p : AtlasInChart O (Q p.1 a b p.2) j := hj_ev.self_of_nhds
    have hji := h4b1_atlas_inChart_trans hAtlas hj_p hp.2
    have hOji_open : IsOpen (O j i) := (hAtlas.2.1 j i).1
    have hPreOji : {y : MPt × (ℂ × ℂ) | atlasCoord φ (Q y.1 a b y.2) j ∈ O j i} ∈ 𝓝 p :=
      hj_diff.continuousAt.preimage_mem_nhds (hOji_open.mem_nhds hji.1)
    have hPreW : {y : MPt × (ℂ × ℂ) | y.1 ∈ W} ∈ 𝓝 p :=
      continuous_fst.continuousAt.preimage_mem_nhds (hOW.mem_nhds hp.1)
    have hNhd := Filter.inter_mem hPreW (Filter.inter_mem hj_ev hPreOji)
    have hD_nhds : D ∈ 𝓝 p := by
      filter_upwards [hNhd] with y hy
      refine ⟨hy.1, ?_⟩
      exact (hAtlas.2.2.2.2.2.2.1 (Q y.1 a b y.2).1 j i (Q y.1 a b y.2).2 hy.2.1 hy.2.2).1
    have hEqEv : (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) =ᶠ[𝓝 p]
        fun y => φ j i (atlasCoord φ (Q y.1 a b y.2) j) := by
      filter_upwards [hNhd] with y hy
      exact ((hAtlas.2.2.2.2.2.2.1 (Q y.1 a b y.2).1 j i (Q y.1 a b y.2).2 hy.2.1 hy.2.2).2).symm
    have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (Q p.1 a b p.2) j) :=
      (hAtlas.2.2.2.1 j i).differentiableAt (hOji_open.mem_nhds hji.1)
    exact ⟨hD_nhds, (hφ_diff.comp p hj_diff).congr_of_eventuallyEq hEqEv⟩
  have hOD : IsOpen D := isOpen_iff_mem_nhds.mpr fun p hp => (hLoc p hp).1
  refine ⟨hOD, h4b1_osgood_pi hOsgood hOD fun p hp => (hLoc p hp).2.differentiableWithinAt⟩

private lemma h4b1_corner_poly_self (t1 t2 : Bool) (z : ℂ × ℂ) (d : Bool × Bool → ℂ) :
    (match t1, t2 with
     | false, false => ((if (false, false) = (t1, t2) then (1 : ℂ) else 0) / d (false, false)) +
         ((if (true, false) = (t1, t2) then 1 else 0) / d (true, false)) * z.1 +
         ((if (false, true) = (t1, t2) then 1 else 0) / d (false, true)) * z.2 +
         ((if (true, true) = (t1, t2) then 1 else 0) / d (true, true)) * (z.1 * z.2)
     | true, false => ((if (true, false) = (t1, t2) then (1 : ℂ) else 0) / d (true, false)) +
         ((if (false, false) = (t1, t2) then 1 else 0) / d (false, false)) * z.1 +
         ((if (true, true) = (t1, t2) then 1 else 0) / d (true, true)) * z.2 +
         ((if (false, true) = (t1, t2) then 1 else 0) / d (false, true)) * (z.1 * z.2)
     | false, true => ((if (false, true) = (t1, t2) then (1 : ℂ) else 0) / d (false, true)) +
         ((if (true, true) = (t1, t2) then 1 else 0) / d (true, true)) * z.1 +
         ((if (false, false) = (t1, t2) then 1 else 0) / d (false, false)) * z.2 +
         ((if (true, false) = (t1, t2) then 1 else 0) / d (true, false)) * (z.1 * z.2)
     | true, true => ((if (true, true) = (t1, t2) then (1 : ℂ) else 0) / d (true, true)) +
         ((if (false, true) = (t1, t2) then 1 else 0) / d (false, true)) * z.1 +
         ((if (true, false) = (t1, t2) then 1 else 0) / d (true, false)) * z.2 +
         ((if (false, false) = (t1, t2) then 1 else 0) / d (false, false)) * (z.1 * z.2)) =
    (d (t1, t2))⁻¹ := by
  cases t1 <;> cases t2 <;> simp [one_div]

private lemma h4b1_corner_poly_11 (t1 t2 : Bool) (d : Bool × Bool → ℂ) :
    ((if (false, false) = (t1, t2) then (1 : ℂ) else 0) / d (false, false)) +
    ((if (true, false) = (t1, t2) then 1 else 0) / d (true, false)) * 1 +
    ((if (false, true) = (t1, t2) then 1 else 0) / d (false, true)) * 1 +
    ((if (true, true) = (t1, t2) then 1 else 0) / d (true, true)) * (1 * 1) =
    (d (t1, t2))⁻¹ := by
  cases t1 <;> cases t2 <;> simp [one_div]

private lemma h4b1_part3a_build_skyFrame
    (hOsgood : T_holo_osgood)
    (hKodSec : T_4_3_kodaira_line_section)
    (hO11 : T_p1p1_section_O11)
    {Lam : ℂ} {n : ℕ} (C_Darb : CalibratedAffineTuple (Fin n))
    (hC_Darb : IsCalibratedAffineObject Lam C_Darb)
    (hDarb : h4IsDarbouxCalibratedAffine C_Darb)
    (W_cov : Set MPt) (hOW_cov : IsOpen W_cov) (h0W_cov : (0 : MPt) ∈ W_cov)
    (hCovD : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n, AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a)
    (modPatch : Fin n → P1P1Chart)
    (hPatchCov : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a) :
    ∃ (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ) (W_sky : Set MPt),
      W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      (∀ x ∈ W_sky, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a) ∧
      (∀ a : Fin n,
        let σ := modPatch a
        let D_a : Set (MPt × (ℂ × ℂ)) :=
          {p | p.1 ∈ W_sky ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a}
        IsOpen D_a ∧
        AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) => skyFrame p.1 a p.2) D_a ∧
        ∀ p ∈ D_a, skyFrame p.1 a p.2 ≠ 0) ∧
      (∀ (x : MPt) (a b : Fin n) (q : ℂ × ℂ),
        x ∈ W_sky →
        let σ := modPatch a
        let τ := modPatch b
        (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) a →
        AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) b →
        C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * skyFrame x a q =
          h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q)) := by
  have hAtlasD := hC_Darb.1.1
  have hLineD := hC_Darb.1.2.1.1
  obtain ⟨W_holD, hW_holD_nhds, hQ_holD⟩ := hC_Darb.1.2.2.1
  have hKodD := hKodSec (Fin n) C_Darb.U C_Darb.O C_Darb.phi C_Darb.alpha C_Darb.c C_Darb.Q hC_Darb.1
  obtain ⟨W_d0, hW_d0_sub, hOW_d0, h0W_d0⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hOW_cov.mem_nhds h0W_cov)
      (Filter.inter_mem hW_holD_nhds (Filter.inter_mem hC_Darb.1.2.2.2 hKodD)))
  have hHolD : ∀ a b, IsAtlasHolOn C_Darb.O C_Darb.phi (W_d0 ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C_Darb.Q y.1 a b y.2) := fun a b y hy =>
    hQ_holD a b y ⟨(hW_d0_sub hy.1).2.1, hy.2⟩
  -- Pick 4 corner charts a_σ covering Q 0 σ.1 σ.2 (0, 0) and a_11 covering Q 0 false false (1, 1)
  have hCor0 : ∀ σ : P1P1Chart, ∃ a : Fin n, AtlasInChart C_Darb.O (C_Darb.Q 0 σ.1 σ.2 (0, 0)) a :=
    fun σ => hCovD 0 h0W_cov σ.1 σ.2 (0, 0)
  choose a_cor ha_cor0 using hCor0
  obtain ⟨a_11, ha_11_0⟩ := hCovD 0 h0W_cov false false (1, 1)
  -- Open neighborhood W_d1 ⊆ W_d0 of 0 where all 4 corners stay in a_cor σ and (1,1) stays in a_11
  have hOpenCor : ∀ σ : P1P1Chart,
      IsOpen {x : MPt | x ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 (0, 0)) (a_cor σ)} := fun σ => by
    obtain ⟨hOD, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD σ.1 σ.2 (a_cor σ)
    exact hOD.preimage (continuous_id.prodMk continuous_const)
  have hOpen11 : IsOpen {x : MPt | x ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q x false false (1, 1)) a_11} := by
    obtain ⟨hOD, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD false false a_11
    exact hOD.preimage (continuous_id.prodMk continuous_const)
  let W_d1 : Set MPt :=
    {x | x ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q x false false (1, 1)) a_11} ∩
    ⋂ σ : P1P1Chart, {x | x ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 (0, 0)) (a_cor σ)}
  have hOW_d1 : IsOpen W_d1 := hOpen11.inter (isOpen_iInter_of_finite hOpenCor)
  have h0W_d1 : (0 : MPt) ∈ W_d1 := ⟨⟨h0W_d0, ha_11_0⟩, Set.mem_iInter.mpr fun σ => ⟨h0W_d0, ha_cor0 σ⟩⟩
  -- Joint analyticity of skyKod on C_Darb for any fixed v : MPt
  have hSkyKod_an : ∀ (ab1 ab2 : Bool) (a : Fin n) (v : MPt),
      AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q p.1 v ab1 ab2 p.2 a)
        {p : MPt × (ℂ × ℂ) | p.1 ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 ab1 ab2 p.2) a} := by
    intro ab1 ab2 a v
    obtain ⟨hOD, hAn⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD ab1 ab2 a
    intro p hp
    have hfd_eq : ∀ q ∈ {q : MPt × (ℂ × ℂ) | q.1 ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q q.1 ab1 ab2 q.2) a},
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q q.1 v ab1 ab2 q.2 a =
          p81ContactFormCLM (atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a)
            (fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0)) := by
      intro q hq
      have hLine : HasFDerivAt (fun x' : MPt => (x', q.2))
          ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] (ℂ × ℂ))) q.1 :=
        (hasFDerivAt_id (𝕜 := ℂ) q.1).prodMk (hasFDerivAt_const q.2 q.1)
      have hcomp := (hAn q hq).differentiableAt.hasFDerivAt.comp q.1 hLine
      unfold skyKod
      have hfd : fderiv ℂ (fun x' => atlasCoord C_Darb.phi (C_Darb.Q x' ab1 ab2 q.2) a) q.1 =
          (fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q).comp
            ((ContinuousLinearMap.id ℂ MPt).prod 0) := hcomp.fderiv
      have hMem : atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a ∈ C_Darb.U a :=
        (hAtlasD.2.1 a (C_Darb.Q q.1 ab1 ab2 q.2).1).2 (hAtlasD.2.2.2.2.1 _ _ hq.2)
      rw [hfd]
      exact (hDarb a _ hMem _).trans (p81ContactFormCLM_apply _ _).symm
    have hAnRHS : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
        p81ContactFormCLM (atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a)
          (fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0))) p := by
      have h1 (m : Fin 5) : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
          atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a m) p :=
        h4b1_an_comp (hAn p hp) ((p9Proj m).analyticAt _)
      have h2 (m : Fin 5) : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
          fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0) m) p :=
        h4b1_an_comp (h4b1_an_clm_eval (hAn.fderiv p hp) (v, (0 : ℂ × ℂ))) ((p9Proj m).analyticAt _)
      have heq : (fun q : MPt × (ℂ × ℂ) =>
          p81ContactFormCLM (atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a)
            (fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0))) =
          fun q =>
            fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0) 0 +
            atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a 2 *
              fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0) 1 +
            atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a 3 *
              fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0) 4 := by
        funext q; simp [p81ContactFormCLM_apply, p81ContactForm]
      rw [heq]
      exact ((h2 0).add ((h1 2).mul (h2 1))).add ((h1 3).mul (h2 4))
    refine hAnRHS.congr ?_
    filter_upwards [hOD.mem_nhds hp] with q hq
    exact (hfd_eq q hq).symm
  -- O(1, 1) bilinear factorization lemma for skyKod on C_Darb at any x ∈ W_d1
  have hFactorO11 : ∀ x ∈ W_d1, ∀ (s0 : Bool → Bool → ℂ × ℂ → Fin n → ℂ),
      IsSkyLineSection C_Darb.O C_Darb.phi C_Darb.c (C_Darb.Q x) (-1) (-1) s0 →
      SkyNowhereZero C_Darb.O (C_Darb.Q x) s0 →
      ∀ v : MPt,
        let α := skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false false (0, 0) (a_cor (false, false)) /
          s0 false false (0, 0) (a_cor (false, false))
        let β := skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true false (0, 0) (a_cor (true, false)) /
          s0 true false (0, 0) (a_cor (true, false))
        let γ := skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false true (0, 0) (a_cor (false, true)) /
          s0 false true (0, 0) (a_cor (false, true))
        let δ := skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true true (0, 0) (a_cor (true, true)) /
          s0 true true (0, 0) (a_cor (true, true))
        ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n), AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a →
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z a =
            (match ab1, ab2 with
             | false, false => α + β * z.1 + γ * z.2 + δ * (z.1 * z.2)
             | true,  false => β + α * z.1 + δ * z.2 + γ * (z.1 * z.2)
             | false, true  => γ + δ * z.1 + α * z.2 + β * (z.1 * z.2)
             | true,  true  => δ + γ * z.1 + β * z.2 + α * (z.1 * z.2)) * s0 ab1 ab2 z a := by
    intro x hx s0 hs0 hs0NZ v
    have hxd0 : x ∈ W_d0 := hx.1.1
    have hxcov : x ∈ W_cov := (hW_d0_sub hxd0).1
    have hSkyX := (hW_d0_sub hxd0).2.2.1
    have hKodX := (hW_d0_sub hxd0).2.2.2 v
    dsimp only [IsSkyLineSection] at hKodX
    have hcD_ne : ∀ a b, ∀ w ∈ C_Darb.O a b, C_Darb.c a b w ≠ 0 := fun a b w hw => by
      have h1 := hLineD.2.2 a b a w hw (hAtlasD.2.2.2.2.1 a b hw)
      rw [hLineD.2.1 a w ((hAtlasD.2.1 a b).2 hw)] at h1
      exact right_ne_zero_of_mul_eq_one h1
    let fv : Bool → Bool → ℂ × ℂ → ℂ := fun ab1 ab2 z =>
      let a := (hCovD x hxcov ab1 ab2 z).choose
      skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z a / s0 ab1 ab2 z a
    have hfv_eq : ∀ ab1 ab2 z a, AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a →
        fv ab1 ab2 z = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z a / s0 ab1 ab2 z a := by
      intro ab1 ab2 z a ha
      set a0 := (hCovD x hxcov ab1 ab2 z).choose
      have ha0 := (hCovD x hxcov ab1 ab2 z).choose_spec
      have htr := h4b1_atlas_inChart_trans hAtlasD ha0 ha
      have hcn := hcD_ne a0 a _ htr.1
      have hs0a := hs0NZ ab1 ab2 z a ha
      have hs0a0 := hs0NZ ab1 ab2 z a0 ha0
      dsimp only [fv]
      rw [hKodX.2.1 ab1 ab2 z a0 a ha0 ha, hs0.2.1 ab1 ab2 z a0 a ha0 ha, mul_div_mul_left _ _ hcn]
    have hfv_diff : ∀ ab1 ab2 : Bool, Differentiable ℂ (fv ab1 ab2) := by
      intro ab1 ab2 z
      obtain ⟨a, ha⟩ := hCovD x hxcov ab1 ab2 z
      obtain ⟨hOD, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD ab1 ab2 a
      have hOpenZ : IsOpen {z' : ℂ × ℂ | AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z') a} := by
        have heq : {z' : ℂ × ℂ | AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z') a} =
            (fun z' => (x, z')) ⁻¹' {q | q.1 ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q q.1 ab1 ab2 q.2) a} := by
          ext z'; simp [hxd0]
        rw [heq]; exact hOD.preimage (continuous_const.prodMk continuous_id)
      have hEqEv : fv ab1 ab2 =ᶠ[𝓝 z] fun z' =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z' a / s0 ab1 ab2 z' a := by
        filter_upwards [hOpenZ.mem_nhds ha] with z' hz'
        exact hfv_eq ab1 ab2 z' a hz'
      have h1 : DifferentiableAt ℂ (fun z' : ℂ × ℂ => skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z' a) z :=
        (hKodX.1 ab1 ab2 a).differentiableAt (hOpenZ.mem_nhds ha)
      have h2 : DifferentiableAt ℂ (fun z' : ℂ × ℂ => s0 ab1 ab2 z' a) z :=
        (hs0.1 ab1 ab2 a).differentiableAt (hOpenZ.mem_nhds ha)
      have h2inv : DifferentiableAt ℂ (fun z' : ℂ × ℂ => (s0 ab1 ab2 z' a)⁻¹) z :=
        h2.inv (hs0NZ ab1 ab2 z a ha)
      have hEqEv' : fv ab1 ab2 =ᶠ[𝓝 z] fun z' =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z' a * (s0 ab1 ab2 z' a)⁻¹ :=
        hEqEv.mono fun z' hz' => by rw [hz']; dsimp only; exact div_eq_mul_inv _ _
      exact (h1.mul h2inv).congr_of_eventuallyEq hEqEv'
    have hfv_tr1 : ∀ (b : Bool) (z : ℂ × ℂ), z.1 ≠ 0 → fv false b z = z.1 * fv true b (z.1⁻¹, z.2) := by
      intro b z hz1
      obtain ⟨a, ha⟩ := hCovD x hxcov false b z
      have hSame := hSkyX.1 false b z true b (z.1⁻¹, z.2)
        ⟨Or.inr ⟨by decide, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      have ha' : AtlasInChart C_Darb.O (C_Darb.Q x true b (z.1⁻¹, z.2)) a :=
        (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSame) ha).1
      rw [hfv_eq false b z a ha, hfv_eq true b (z.1⁻¹, z.2) a ha',
        hKodX.2.2.1 b z a hz1 ha ha', hs0.2.2.1 b z a hz1 ha ha']
      simp only [zpow_zero, one_mul, zpow_neg_one]
      have hsnz := hs0NZ true b (z.1⁻¹, z.2) a ha'
      exact h4b1_c_div_inv_mul hz1 hsnz
    have hfv_tr2 : ∀ (a1 : Bool) (z : ℂ × ℂ), z.2 ≠ 0 → fv a1 false z = z.2 * fv a1 true (z.1, z.2⁻¹) := by
      intro a1 z hz2
      obtain ⟨a, ha⟩ := hCovD x hxcov a1 false z
      have hSame := hSkyX.1 a1 false z a1 true (z.1, z.2⁻¹)
        ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz2, rfl⟩⟩
      have ha' : AtlasInChart C_Darb.O (C_Darb.Q x a1 true (z.1, z.2⁻¹)) a :=
        (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSame) ha).1
      rw [hfv_eq a1 false z a ha, hfv_eq a1 true (z.1, z.2⁻¹) a ha',
        hKodX.2.2.2 a1 z a hz2 ha ha', hs0.2.2.2 a1 z a hz2 ha ha']
      simp only [zpow_zero, one_mul, zpow_neg_one]
      have hsnz := hs0NZ a1 true (z.1, z.2⁻¹) a ha'
      exact h4b1_c_div_inv_mul hz2 hsnz
    obtain ⟨α0, β0, γ0, δ0, hPoly⟩ := hO11 fv hfv_diff hfv_tr1 hfv_tr2
    have hCor := Set.mem_iInter.mp hx.2
    have hα_eq : α0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false false (0, 0) (a_cor (false, false)) /
        s0 false false (0, 0) (a_cor (false, false)) := by
      have h0 := (hPoly (0, 0)).1
      rw [hfv_eq false false (0, 0) (a_cor (false, false)) (hCor (false, false)).2] at h0
      simpa using h0.symm
    have hβ_eq : β0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true false (0, 0) (a_cor (true, false)) /
        s0 true false (0, 0) (a_cor (true, false)) := by
      have h0 := (hPoly (0, 0)).2.1
      rw [hfv_eq true false (0, 0) (a_cor (true, false)) (hCor (true, false)).2] at h0
      simpa using h0.symm
    have hγ_eq : γ0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false true (0, 0) (a_cor (false, true)) /
        s0 false true (0, 0) (a_cor (false, true)) := by
      have h0 := (hPoly (0, 0)).2.2.1
      rw [hfv_eq false true (0, 0) (a_cor (false, true)) (hCor (false, true)).2] at h0
      simpa using h0.symm
    have hδ_eq : δ0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true true (0, 0) (a_cor (true, true)) /
        s0 true true (0, 0) (a_cor (true, true)) := by
      have h0 := (hPoly (0, 0)).2.2.2
      rw [hfv_eq true true (0, 0) (a_cor (true, true)) (hCor (true, true)).2] at h0
      simpa using h0.symm
    dsimp only
    intro ab1 ab2 z a ha
    have hdiv := hfv_eq ab1 ab2 z a ha
    have hsnz := hs0NZ ab1 ab2 z a ha
    rw [← div_eq_iff hsnz, ← hdiv]
    cases ab1 <;> cases ab2
    · rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq]; exact (hPoly z).1
    · rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq]; exact (hPoly z).2.2.1
    · rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq]; exact (hPoly z).2.1
    · rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq]; exact (hPoly z).2.2.2
  -- 4-corner Kodaira evaluation matrix M(x)
  let chartToIdx : P1P1Chart → FixedTangent.Index := fun σ =>
    (if σ.1 then 1 else 0, if σ.2 then 1 else 0)
  let basisMPt : P1P1Chart → MPt := fun τ => Pi.single (chartToIdx τ) (1 : ℂ)
  let Mmat : MPt → Matrix P1P1Chart P1P1Chart ℂ := fun x σ τ =>
    skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (basisMPt τ) σ.1 σ.2 (0, 0) (a_cor σ)
  have hMmat_an : ∀ σ τ : P1P1Chart, AnalyticOnNhd ℂ (fun x => Mmat x σ τ) W_d1 := by
    intro σ τ x hx
    have hPair : AnalyticAt ℂ (fun y : MPt => (y, ((0, 0) : ℂ × ℂ))) x :=
      analyticAt_id.prod analyticAt_const
    exact h4b1_an_comp hPair (hSkyKod_an σ.1 σ.2 (a_cor σ) (basisMPt τ) (x, (0, 0))
      (Set.mem_iInter.mp hx.2 σ))
  -- Mmat 0 is invertible!
  have hMdet0 : (Mmat 0).det ≠ 0 := by
    intro hdet
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : MPt := ∑ τ : P1P1Chart, c τ • basisMPt τ
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hc_ne
      ext τ
      have h := congrFun hv0 (chartToIdx τ)
      have hsum : (∑ μ : P1P1Chart, c μ • basisMPt μ) (chartToIdx τ) = c τ := by
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single τ]
        · simp [basisMPt]
        · intro μ _ hμ
          have hne : chartToIdx τ ≠ chartToIdx μ := by
            have hbit : ∀ b1 b2 : Bool, (if b1 then (1 : Fin 2) else 0) = (if b2 then 1 else 0) → b1 = b2 := by
              decide
            intro heq
            exact hμ (Prod.ext (hbit _ _ (congrArg Prod.fst heq)) (hbit _ _ (congrArg Prod.snd heq))).symm
          simp [basisMPt, hne]
        · intro hmem; exact (hmem (Finset.mem_univ τ)).elim
      dsimp only [v] at h
      rw [hsum] at h
      exact h
    have hv_cor : ∀ σ : P1P1Chart,
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q 0 v σ.1 σ.2 (0, 0) (a_cor σ) = 0 := by
      intro σ
      have hlin : skyKod C_Darb.phi C_Darb.alpha C_Darb.Q 0 v σ.1 σ.2 (0, 0) (a_cor σ) =
          ∑ τ : P1P1Chart, c τ * Mmat 0 σ τ := by
        dsimp only [v, Mmat]
        unfold skyKod
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun τ _ => by rw [map_smul, map_smul, smul_eq_mul]
      rw [hlin]
      have hrow := congrFun hMc σ
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hrow
    have hSkyD0 := (hW_d0_sub h0W_d0).2.2.1
    obtain ⟨s0, hs0, hs0NZ⟩ := hSkyD0.2.2.2.1
    have hfac := hFactorO11 0 h0W_d1 s0 hs0 hs0NZ v
    have hv_all : ∀ ab1 ab2 z a, AtlasInChart C_Darb.O (C_Darb.Q 0 ab1 ab2 z) a →
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q 0 v ab1 ab2 z a = 0 := by
      intro ab1 ab2 z a ha
      rw [hfac ab1 ab2 z a ha, hv_cor (false, false), hv_cor (true, false),
        hv_cor (false, true), hv_cor (true, true)]
      cases ab1 <;> cases ab2 <;> simp
    exact hv_ne (hSkyD0.2.2.2.2.1 v hv_all)
  -- Shrink W_d1 to open W_sky around 0 where (Mmat x).det ≠ 0
  have hMdet_an : AnalyticOnNhd ℂ (fun x => (Mmat x).det) W_d1 := fun x hx =>
    h4b1_analyticAt_det Mmat x fun σ τ => hMmat_an σ τ x hx
  let W_sky : Set MPt := {x ∈ W_d1 | (Mmat x).det ≠ 0}
  have hOW_sky : IsOpen W_sky := hMdet_an.continuousOn.isOpen_inter_preimage hOW_d1 isOpen_ne
  have h0W_sky : (0 : MPt) ∈ W_sky := ⟨h0W_d1, hMdet0⟩
  -- Holomorphic corner-dual vectors v_τ(x) = ∑ μ, (M(x)⁻¹)_{μ, τ} • basisMPt μ
  let v_cor : P1P1Chart → MPt → MPt := fun τ x =>
    ∑ μ : P1P1Chart, ((Mmat x).det⁻¹ * (Mmat x).adjugate μ τ) • basisMPt μ
  have hv_cor_val : ∀ x ∈ W_sky, ∀ σ τ : P1P1Chart,
      skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) σ.1 σ.2 (0, 0) (a_cor σ) =
        if σ = τ then 1 else 0 := by
    intro x hx σ τ
    have hlin : skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) σ.1 σ.2 (0, 0) (a_cor σ) =
        ∑ μ : P1P1Chart, Mmat x σ μ * ((Mmat x).det⁻¹ * (Mmat x).adjugate μ τ) := by
      dsimp only [v_cor, Mmat]
      unfold skyKod
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rw [hlin]
    have hmul : Mmat x * ((Mmat x).det⁻¹ • (Mmat x).adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hx.2, one_smul]
    have hst := congrFun (congrFun hmul σ) τ
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using hst
  -- Evaluating K_{v_τ(x)} at (false, false, (1, 1), a_11) gives nonzero holomorphic normalization
  let k11 : P1P1Chart → MPt → ℂ := fun τ x =>
    skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) false false (1, 1) a_11
  have hk11_an : ∀ τ : P1P1Chart, AnalyticOnNhd ℂ (k11 τ) W_sky := by
    intro τ x hx
    have hEq : k11 τ = fun y => ∑ μ : P1P1Chart,
        ((Mmat y).det⁻¹ * (Mmat y).adjugate μ τ) *
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q y (basisMPt μ) false false (1, 1) a_11 := by
      funext y; dsimp only [k11, v_cor]; unfold skyKod; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, map_smul, smul_eq_mul]
    rw [hEq]
    refine h4b1_analyticAt_sum Finset.univ _ x fun μ _ => ?_
    have hMatAt : ∀ r c, AnalyticAt ℂ (fun y => Mmat y r c) x := fun r c => hMmat_an r c x hx.1
    have hPair : AnalyticAt ℂ (fun y : MPt => (y, ((1, 1) : ℂ × ℂ))) x :=
      analyticAt_id.prod analyticAt_const
    exact (((h4b1_analyticAt_det Mmat x hMatAt).inv hx.2).mul
      (h4b1_analyticAt_adjugate Mmat x hMatAt μ τ)).mul
      (h4b1_an_comp hPair (hSkyKod_an false false a_11 (basisMPt μ) (x, (1, 1)) hx.1.1))
  -- Global rescaled section s(x, ab1, ab2, z, a) and exact proportionality to s0
  let r_cor : P1P1Chart → MPt → ℂ := fun τ x => k11 (false, false) x / k11 τ x
  let s_glob : MPt → Bool → Bool → ℂ × ℂ → Fin n → ℂ := fun x ab1 ab2 z a =>
    r_cor (ab1, ab2) x * skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor (ab1, ab2) x) ab1 ab2 z a
  have hs_prop : ∀ x ∈ W_sky, ∃ (s0 : Bool → Bool → ℂ × ℂ → Fin n → ℂ) (c00 : ℂ),
      IsSkyLineSection C_Darb.O C_Darb.phi C_Darb.c (C_Darb.Q x) (-1) (-1) s0 ∧
      SkyNowhereZero C_Darb.O (C_Darb.Q x) s0 ∧ c00 ≠ 0 ∧
      (∀ τ : P1P1Chart, k11 τ x ≠ 0) ∧
      ∀ ab1 ab2 z a, AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a →
        s_glob x ab1 ab2 z a = c00 * s0 ab1 ab2 z a := by
    intro x hx
    have hSkyX := (hW_d0_sub hx.1.1.1).2.2.1
    obtain ⟨s0, hs0, hs0NZ⟩ := hSkyX.2.2.2.1
    have hCorX := Set.mem_iInter.mp hx.1.2
    let c_τ : P1P1Chart → ℂ := fun τ => (s0 τ.1 τ.2 (0, 0) (a_cor τ))⁻¹
    have hc_τ_ne : ∀ τ, c_τ τ ≠ 0 := fun τ =>
      inv_ne_zero (hs0NZ τ.1 τ.2 (0, 0) (a_cor τ) (hCorX τ).2)
    have hv_self : ∀ (τ : P1P1Chart) (z : ℂ × ℂ) (a : Fin n),
        AtlasInChart C_Darb.O (C_Darb.Q x τ.1 τ.2 z) a →
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) τ.1 τ.2 z a = c_τ τ * s0 τ.1 τ.2 z a := by
      intro τ z a ha
      have hfac := hFactorO11 x hx.1 s0 hs0 hs0NZ (v_cor τ x) τ.1 τ.2 z a ha
      rw [hv_cor_val x hx (false, false) τ, hv_cor_val x hx (true, false) τ,
        hv_cor_val x hx (false, true) τ, hv_cor_val x hx (true, true) τ] at hfac
      rcases τ with ⟨t1, t2⟩
      dsimp only at hfac
      rw [h4b1_corner_poly_self t1 t2 z (fun σ => s0 σ.1 σ.2 (0, 0) (a_cor σ))] at hfac
      exact hfac
    have hk11_val : ∀ τ : P1P1Chart, k11 τ x = c_τ τ * s0 false false (1, 1) a_11 := by
      intro τ
      have hfac := hFactorO11 x hx.1 s0 hs0 hs0NZ (v_cor τ x) false false (1, 1) a_11 hx.1.1.2
      rw [hv_cor_val x hx (false, false) τ, hv_cor_val x hx (true, false) τ,
        hv_cor_val x hx (false, true) τ, hv_cor_val x hx (true, true) τ] at hfac
      rcases τ with ⟨t1, t2⟩
      dsimp only at hfac
      rw [h4b1_corner_poly_11 t1 t2 (fun σ => s0 σ.1 σ.2 (0, 0) (a_cor σ))] at hfac
      exact hfac
    have hs11_ne : s0 false false (1, 1) a_11 ≠ 0 := hs0NZ false false (1, 1) a_11 hx.1.1.2
    have hk11_ne : ∀ τ, k11 τ x ≠ 0 := fun τ => by
      rw [hk11_val τ]; exact mul_ne_zero (hc_τ_ne τ) hs11_ne
    refine ⟨s0, c_τ (false, false), hs0, hs0NZ, hc_τ_ne (false, false), hk11_ne, fun ab1 ab2 z a ha => ?_⟩
    dsimp only [s_glob, r_cor]
    rw [hv_self (ab1, ab2) z a ha, hk11_val (false, false), hk11_val (ab1, ab2)]
    exact h4b1_c_ratio_cancel (hc_τ_ne (ab1, ab2)) hs11_ne
  -- Define skyFrame x a q := h4P1Phase σ.1 * h4P1Phase σ.2 * s_glob x σ.1 σ.2 q a
  let skyFrame : MPt → Fin n → ℂ × ℂ → ℂ := fun x a q =>
    h4P1Phase (modPatch a).1 * h4P1Phase (modPatch a).2 *
      s_glob x (modPatch a).1 (modPatch a).2 q a
  have hPhase_ne : ∀ b : Bool, h4P1Phase b ≠ 0 := fun b => by
    cases b <;> simp [h4P1Phase, Complex.I_ne_zero]
  refine ⟨skyFrame, W_sky,
    hOW_sky.mem_nhds h0W_sky, hOW_sky,
    fun x hx ab1 ab2 z => hPatchCov x (hW_d0_sub hx.1.1.1).1 ab1 ab2 z,
    ?_, ?_⟩
  · -- Openness, joint analyticity, and nowhere-vanishing of skyFrame on D_a
    intro a
    dsimp only
    let σ := modPatch a
    let D_a : Set (MPt × (ℂ × ℂ)) :=
      {p | p.1 ∈ W_sky ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a}
    obtain ⟨hOD0, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD σ.1 σ.2 a
    have hOD_a : IsOpen D_a := by
      have heq : D_a = {p | p.1 ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a} ∩
          (fun p : MPt × (ℂ × ℂ) => p.1) ⁻¹' W_sky := by
        ext p; constructor
        · intro hp; exact ⟨⟨hp.1.1.1.1, hp.2⟩, hp.1⟩
        · rintro ⟨⟨_, hp2⟩, hp1⟩; exact ⟨hp1, hp2⟩
      rw [heq]; exact hOD0.inter (hOW_sky.preimage continuous_fst)
    refine ⟨hOD_a, ?_, ?_⟩
    · intro p hp
      obtain ⟨_, _, _, _, _, hk11_ne, _⟩ := hs_prop p.1 hp.1
      have hr_an : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) => r_cor σ q.1) p :=
        h4b1_an_comp analyticAt_fst
          ((hk11_an (false, false) p.1 hp.1).div (hk11_an σ p.1 hp.1) (hk11_ne σ))
      have hKodV_eq : (fun q : MPt × (ℂ × ℂ) =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q q.1 (v_cor σ q.1) σ.1 σ.2 q.2 a) =
          fun q => ∑ μ : P1P1Chart, ((Mmat q.1).det⁻¹ * (Mmat q.1).adjugate μ σ) *
            skyKod C_Darb.phi C_Darb.alpha C_Darb.Q q.1 (basisMPt μ) σ.1 σ.2 q.2 a := by
        funext q; dsimp only [v_cor]; unfold skyKod; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, map_smul, smul_eq_mul]
      have hKodV_an : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q q.1 (v_cor σ q.1) σ.1 σ.2 q.2 a) p := by
        rw [hKodV_eq]
        refine h4b1_analyticAt_sum Finset.univ _ p fun μ _ => ?_
        have hMatAt : ∀ r c, AnalyticAt ℂ (fun y => Mmat y r c) p.1 := fun r c =>
          hMmat_an r c p.1 hp.1.1
        have hCoeff : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
            (Mmat q.1).det⁻¹ * (Mmat q.1).adjugate μ σ) p :=
          h4b1_an_comp analyticAt_fst
            (((h4b1_analyticAt_det Mmat p.1 hMatAt).inv hp.1.2).mul
              (h4b1_analyticAt_adjugate Mmat p.1 hMatAt μ σ))
        exact hCoeff.mul (hSkyKod_an σ.1 σ.2 a (basisMPt μ) p ⟨hp.1.1.1.1, hp.2⟩)
      exact (analyticAt_const.mul (hr_an.mul hKodV_an))
    · intro p hp
      obtain ⟨s0, c00, _, hs0NZ, hc00, _, hsEq⟩ := hs_prop p.1 hp.1
      dsimp only [skyFrame]
      rw [hsEq σ.1 σ.2 p.2 a hp.2]
      exact mul_ne_zero (mul_ne_zero (hPhase_ne σ.1) (hPhase_ne σ.2))
        (mul_ne_zero hc00 (hs0NZ σ.1 σ.2 p.2 a hp.2))
  · -- Exact h4P1RootTrans transition law for skyFrame!
    intro x a b q hx
    dsimp only
    intro hq1 hq2 ha hb
    let σ := modPatch a
    let τ := modPatch b
    obtain ⟨s0, c00, hs0, _, _, _, hsEq⟩ := hs_prop x hx
    have hSkyX := (hW_d0_sub hx.1.1.1).2.2.1
    have hP1Same : P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
      refine ⟨?_, ?_⟩
      · by_cases h1 : σ.1 = τ.1
        · left; exact ⟨h1, by simp [p1p1Coord, p1FactorCoord, h1]⟩
        · right; exact ⟨h1, hq1 h1, by simp [p1p1Coord, p1FactorCoord, h1]⟩
      · by_cases h2 : σ.2 = τ.2
        · left; exact ⟨h2, by simp [p1p1Coord, p1FactorCoord, h2]⟩
        · right; exact ⟨h2, hq2 h2, by simp [p1p1Coord, p1FactorCoord, h2]⟩
    have hSameQ := hSkyX.1 σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) hP1Same
    have hb_τ : AtlasInChart C_Darb.O (C_Darb.Q x τ.1 τ.2 (p1p1Coord σ τ q)) b :=
      (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSameQ) hb).1
    -- Express s0 σ.1 σ.2 q b in terms of s0 τ.1 τ.2 (p1p1Coord σ τ q) b
    have hs0_p1 : ∀ (a1 a2 b1 : Bool) (w : ℂ × ℂ), (a1 ≠ a2 → w.1 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x a1 b1 w) b →
        AtlasInChart C_Darb.O (C_Darb.Q x a2 b1 (p1FactorCoord a1 a2 w.1, w.2)) b →
        s0 a1 b1 w b = (if a1 = a2 then 1 else w.1⁻¹) * s0 a2 b1 (p1FactorCoord a1 a2 w.1, w.2) b := by
      intro a1 a2 b1 w hw1 h1 h2
      cases a1 <;> cases a2
      · simp [p1FactorCoord]
      · have hw : w.1 ≠ 0 := hw1 (by decide)
        simpa [p1FactorCoord, zpow_neg_one] using hs0.2.2.1 b1 w b hw h1 h2
      · have hw : w.1 ≠ 0 := hw1 (by decide)
        have hinv := hs0.2.2.1 b1 (w.1⁻¹, w.2) b (inv_ne_zero hw) h2 (by simpa [inv_inv] using h1)
        simp only [zpow_neg_one, inv_inv, p1FactorCoord, Bool.true_eq_false, ↓reduceIte] at hinv ⊢
        rw [hinv, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      · simp [p1FactorCoord]
    have hs0_p2 : ∀ (a2 b1 b2 : Bool) (w : ℂ × ℂ), (b1 ≠ b2 → w.2 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x a2 b1 w) b →
        AtlasInChart C_Darb.O (C_Darb.Q x a2 b2 (w.1, p1FactorCoord b1 b2 w.2)) b →
        s0 a2 b1 w b = (if b1 = b2 then 1 else w.2⁻¹) * s0 a2 b2 (w.1, p1FactorCoord b1 b2 w.2) b := by
      intro a2 b1 b2 w hw2 h1 h2
      cases b1 <;> cases b2
      · simp [p1FactorCoord]
      · have hw : w.2 ≠ 0 := hw2 (by decide)
        simpa [p1FactorCoord, zpow_neg_one] using hs0.2.2.2 a2 w b hw h1 h2
      · have hw : w.2 ≠ 0 := hw2 (by decide)
        have hinv := hs0.2.2.2 a2 (w.1, w.2⁻¹) b (inv_ne_zero hw) h2 (by simpa [inv_inv] using h1)
        simp only [zpow_neg_one, inv_inv, p1FactorCoord, Bool.true_eq_false, ↓reduceIte] at hinv ⊢
        rw [hinv, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      · simp [p1FactorCoord]
    have hSameMid : AtlasSame C_Darb.O C_Darb.phi (C_Darb.Q x σ.1 σ.2 q)
        (C_Darb.Q x τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2)) :=
      hSkyX.1 σ.1 σ.2 q τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2) ⟨hP1Same.1, Or.inl ⟨rfl, rfl⟩⟩
    have hb_mid : AtlasInChart C_Darb.O (C_Darb.Q x τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2)) b :=
      (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSameMid) hb).1
    have hs0_chain : C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * s0 σ.1 σ.2 q a =
        (if σ.1 = τ.1 then 1 else q.1⁻¹) * (if σ.2 = τ.2 then 1 else q.2⁻¹) *
          s0 τ.1 τ.2 (p1p1Coord σ τ q) b := by
      rw [← hs0.2.1 σ.1 σ.2 q a b ha hb, hs0_p1 σ.1 τ.1 σ.2 q hq1 hb hb_mid,
        hs0_p2 τ.1 σ.2 τ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2) hq2 hb_mid hb_τ]
      dsimp only [p1p1Coord]; ring
    dsimp only [skyFrame, h4P1RootTrans]
    rw [hsEq σ.1 σ.2 q a ha, hsEq τ.1 τ.2 (p1p1Coord σ τ q) b hb_τ]
    have hEq1 : C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) *
          (h4P1Phase σ.1 * h4P1Phase σ.2 * (c00 * s0 σ.1 σ.2 q a)) =
        h4P1Phase σ.1 * h4P1Phase σ.2 * c00 *
          (C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * s0 σ.1 σ.2 q a) := by ring
    rw [hEq1, hs0_chain]
    have hPh1 : (if σ.1 = τ.1 then (1 : ℂ) else h4P1Phase σ.1 / h4P1Phase τ.1 * q.1⁻¹) * h4P1Phase τ.1 =
        h4P1Phase σ.1 * (if σ.1 = τ.1 then 1 else q.1⁻¹) := by
      by_cases h1 : σ.1 = τ.1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        exact h4b1_c_div_mul_cancel (hPhase_ne τ.1)
    have hPh2 : (if σ.2 = τ.2 then (1 : ℂ) else h4P1Phase σ.2 / h4P1Phase τ.2 * q.2⁻¹) * h4P1Phase τ.2 =
        h4P1Phase σ.2 * (if σ.2 = τ.2 then 1 else q.2⁻¹) := by
      by_cases h2 : σ.2 = τ.2
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        exact h4b1_c_div_mul_cancel (hPhase_ne τ.2)
    calc h4P1Phase σ.1 * h4P1Phase σ.2 * c00 *
            ((if σ.1 = τ.1 then 1 else q.1⁻¹) * (if σ.2 = τ.2 then 1 else q.2⁻¹) *
              s0 τ.1 τ.2 (p1p1Coord σ τ q) b)
        = (h4P1Phase σ.1 * (if σ.1 = τ.1 then 1 else q.1⁻¹)) *
            (h4P1Phase σ.2 * (if σ.2 = τ.2 then 1 else q.2⁻¹)) *
            (c00 * s0 τ.1 τ.2 (p1p1Coord σ τ q) b) := by ring
      _ = ((if σ.1 = τ.1 then 1 else h4P1Phase σ.1 / h4P1Phase τ.1 * q.1⁻¹) * h4P1Phase τ.1) *
            ((if σ.2 = τ.2 then 1 else h4P1Phase σ.2 / h4P1Phase τ.2 * q.2⁻¹) * h4P1Phase τ.2) *
            (c00 * s0 τ.1 τ.2 (p1p1Coord σ τ q) b) := by rw [← hPh1, ← hPh2]
      _ = (if σ.1 = τ.1 then 1 else h4P1Phase σ.1 / h4P1Phase τ.1 * q.1⁻¹) *
            (if σ.2 = τ.2 then 1 else h4P1Phase σ.2 / h4P1Phase τ.2 * q.2⁻¹) *
            (h4P1Phase τ.1 * h4P1Phase τ.2 * (c00 * s0 τ.1 τ.2 (p1p1Coord σ τ q) b)) := by ring

theorem S_9_7_prescribed_sky_frame_v1_v1 (hOsgood : T_holo_osgood)
    (hKodSec : T_4_3_kodaira_line_section) (hO11 : T_p1p1_section_O11) :
    T_9_7_prescribed_sky_frame_v1 := by
  intro Lam n C hC hDarb W hWO h0W modPatch hCov
  exact h4b1_part3a_build_skyFrame hOsgood hKodSec hO11 C hC hDarb W hWO h0W
    (fun x hx a b z => let ⟨i, _, hIn⟩ := hCov x hx a b z; ⟨i, hIn⟩) modPatch hCov

end ProjectiveTwistorEinsteinGerms.Cards

end
