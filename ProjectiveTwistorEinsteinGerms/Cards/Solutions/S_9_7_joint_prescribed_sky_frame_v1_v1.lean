module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_joint_prescribed_sky_frame_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O11
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Constructions.SumProd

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

set_option maxHeartbeats 1400000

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

/-- Two representatives of the same point have the same coordinates in a chart containing the
second. -/
private theorem family_kod_same_coord {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (p p' : ι × (Fin 5 → ℂ)) (i : ι)
    (hs : AtlasSame O φ p p') (hi : AtlasInChart O p' i) :
    atlasCoord φ p i = atlasCoord φ p' i := by
  have h := hatlas.2.2.2.2.2.2.1 p.1 p'.1 i p.2 hs.1 (by rw [hs.2]; exact hi)
  rw [hs.2] at h
  exact h.2.symm

/-- Change of chart for a point in two charts. -/
private theorem family_kod_chart_change {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (r : ι) (y : Fin 5 → ℂ) (i j : ι)
    (hyi : y ∈ O r i) (hyj : y ∈ O r j) :
    φ r j y = φ i j (φ r i y) ∧ φ r i y ∈ O i j := by
  have hu : φ r i y ∈ O i r := hatlas.2.2.2.2.1 r i hyi
  have hback : φ i r (φ r i y) = y := hatlas.2.2.2.2.2.1 r i y hyi
  have h := hatlas.2.2.2.2.2.2.1 i r j (φ r i y) hu (by rw [hback]; exact hyj)
  rw [hback] at h
  exact ⟨h.2, h.1⟩

/-- `∂_v` of the chart coordinates of the sky family, as the joint derivative on `(v, 0)`. -/
private theorem family_kod_dx (q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)) (x : MPt)
    (z : ℂ × ℂ) (v : MPt) (hq : DifferentiableAt ℂ q (x, z)) :
    fderiv ℂ (fun x' => q (x', z)) x v = fderiv ℂ q (x, z) (v, 0) := by
  have h : HasFDerivAt (fun x' => q (x', z))
      ((fderiv ℂ q (x, z)).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) x :=
    hq.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z)
  rw [h.fderiv]
  rfl

/-- The Kodaira function in a chart that contains a neighborhood, with `C²` coordinates, is
differentiable in `z`. -/
private theorem family_kod_kod_diff (q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ))
    (αj : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (x : MPt) (z : ℂ × ℂ) (v : MPt)
    (hC : ContDiffAt ℂ 2 q (x, z)) (hα : DifferentiableAt ℂ αj (q (x, z))) :
    DifferentiableAt ℂ (fun z' => αj (q (x, z')) (fderiv ℂ (fun x' => q (x', z')) x v)) z := by
  have hpair : Filter.Tendsto (fun z' : ℂ × ℂ => (x, z')) (nhds z) (nhds (x, z)) :=
    (continuous_const.prodMk continuous_id).tendsto z
  have hpd : DifferentiableAt ℂ (fun z' : ℂ × ℂ => (x, z')) z :=
    (differentiableAt_const x).prodMk differentiableAt_id
  have hqd : ∀ᶠ z' in nhds z, DifferentiableAt ℂ q (x, z') :=
    hpair.eventually ((hC.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp))
  have hDq : DifferentiableAt ℂ (fderiv ℂ q) (x, z) :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : DifferentiableAt ℂ (fun z' => q (x, z')) z := by
    have h := (hC.differentiableAt (by simp)).comp z hpd
    exact h
  have h2 : DifferentiableAt ℂ (fun z' => fderiv ℂ q (x, z')) z := by
    have h := hDq.comp z hpd
    exact h
  have h3 : DifferentiableAt ℂ (fun z' => αj (q (x, z'))) z := by
    have h := hα.comp z h1
    exact h
  have hg : DifferentiableAt ℂ (fun z' => αj (q (x, z')) (fderiv ℂ q (x, z') (v, 0))) z :=
    h3.clm_apply (h2.clm_apply (differentiableAt_const _))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hqd] with z' hz'
  rw [family_kod_dx q x z' v hz']

private theorem family_kod_section {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {α : ι → P9Pt → P9Pt →L[ℂ] ℂ} {c : ι → ι → P9Pt → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt}
    (hatlas : IsHoloAtlas 5 U O φ) (hcont : IsHoloContact U O φ α c)
    (x : MPt) (hskyn : ∀ᶠ x' in 𝓝 x, IsSkyAt O φ α c Q x')
    (hx : ∀ a b z i, AtlasInChart O (Q x a b z) i →
      (∀ᶠ p in 𝓝 (x,z), AtlasInChart O (Q p.1 a b p.2) i) ∧
      ContDiffAt ℂ 2 (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i) (x,z))
    (v : MPt) : IsSkyLineSection O φ c (Q x) 0 0 (fun a b z i => skyKod φ α Q x v a b z i) := by
  -- coordinates near `x` with `z` fixed
  have hxz : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i →
      (∀ᶠ x' in nhds x, AtlasInChart O (Q x' a b z) i) ∧
      DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' a b z) i) x := by
    intro a b z i hi
    obtain ⟨hev, hC⟩ := hx a b z i hi
    have hpair : Filter.Tendsto (fun x' : MPt => (x', z)) (nhds x) (nhds (x, z)) :=
      (continuous_id.prodMk continuous_const).tendsto x
    refine ⟨hpair.eventually hev, ?_⟩
    have hpd : DifferentiableAt ℂ (fun x' : MPt => (x', z)) x :=
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) x z).differentiableAt
    have h := (hC.differentiableAt (by simp)).comp x hpd
    exact h
  have hU : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i →
      atlasCoord φ (Q x a b z) i ∈ U i := fun a b z i hi =>
    (hatlas.2.1 i (Q x a b z).1).2 (hatlas.2.2.2.2.1 (Q x a b z).1 i hi)
  -- gluing of two representatives
  have hglue : ∀ (a b : Bool) (z : ℂ × ℂ) (a' b' : Bool) (z' : ℂ × ℂ) (i : ι),
      P1P1Same a b z a' b' z' → AtlasInChart O (Q x a b z) i →
      AtlasInChart O (Q x a' b' z') i →
      skyKod φ α Q x v a b z i = skyKod φ α Q x v a' b' z' i := by
    intro a b z a' b' z' i hsame hi hi'
    obtain ⟨hev', -⟩ := hxz a' b' z' i hi'
    have heq : (fun x' => atlasCoord φ (Q x' a b z) i) =ᶠ[nhds x]
        fun x' => atlasCoord φ (Q x' a' b' z') i := by
      filter_upwards [hskyn, hev'] with x' hs h'
      exact family_kod_same_coord U O φ hatlas _ _ i
        (hs.1 a b z a' b' z' hsame) h'
    have hval : atlasCoord φ (Q x a b z) i = atlasCoord φ (Q x a' b' z') i := heq.self_of_nhds
    unfold skyKod
    rw [heq.fderiv_eq, hval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b j z hz
    obtain ⟨-, hC⟩ := hx a b z j hz
    have hα : DifferentiableAt ℂ (α j) (atlasCoord φ (Q x a b z) j) :=
      (hcont.2.1 j).differentiableAt ((hatlas.1 j).mem_nhds (hU a b z j hz))
    exact (family_kod_kod_diff
      (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) j) (α j) x z v hC hα)
      |>.differentiableWithinAt
  · intro a b z i j hi hj
    obtain ⟨hevi, hdi⟩ := hxz a b z i hi
    obtain ⟨hevj, -⟩ := hxz a b z j hj
    have hcc0 := family_kod_chart_change U O φ hatlas (Q x a b z).1
      (Q x a b z).2 i j hi hj
    have hφd : DifferentiableAt ℂ (φ i j) (atlasCoord φ (Q x a b z) i) :=
      (hatlas.2.2.2.1 i j).differentiableAt ((hatlas.2.1 i j).1.mem_nhds hcc0.2)
    have heq : (fun x' => atlasCoord φ (Q x' a b z) j) =ᶠ[nhds x]
        fun x' => φ i j (atlasCoord φ (Q x' a b z) i) := by
      filter_upwards [hevi, hevj] with x' h1 h2
      exact (family_kod_chart_change U O φ hatlas _ _ i j h1 h2).1
    have hcomp : HasFDerivAt (fun x' => φ i j (atlasCoord φ (Q x' a b z) i))
        ((fderiv ℂ (φ i j) (atlasCoord φ (Q x a b z) i)).comp
          (fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) i) x)) x :=
      hφd.hasFDerivAt.comp x hdi.hasFDerivAt
    have hval : atlasCoord φ (Q x a b z) j = φ i j (atlasCoord φ (Q x a b z) i) := hcc0.1
    show skyKod φ α Q x v a b z j = c i j (atlasCoord φ (Q x a b z) i) * skyKod φ α Q x v a b z i
    unfold skyKod
    rw [heq.fderiv_eq, hcomp.fderiv, hval]
    exact hcont.2.2.2.2 i j _ hcc0.2 _
  · intro b z i hz hi1 hi2
    rw [zpow_zero, one_mul]
    exact hglue false b z true b (z.1⁻¹, z.2) i
      ⟨Or.inr ⟨Bool.false_ne_true, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ hi1 hi2
  · intro a z i hz hi1 hi2
    rw [zpow_zero, one_mul]
    exact hglue a false z a true (z.1, z.2⁻¹) i
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz, rfl⟩⟩ hi1 hi2

private theorem frame_on_slice
    (hO11 : T_p1p1_section_O11)
    {n : ℕ} (C_Darb : CalibratedAffineTuple (Fin n))
    (W_cov : Set MPt) (hOW : IsOpen W_cov)
    (modPatch : Fin n → P1P1Chart)
    (a_cor : P1P1Chart → Fin n) (a_11 : Fin n)
    (hData : ∀ x ∈ W_cov, (∃ Λ : ℂ, IsCalibratedAffineObject Λ C_Darb) ∧
      IsSkyAt C_Darb.O C_Darb.phi C_Darb.alpha C_Darb.c C_Darb.Q x ∧
      (∀ b c q, ∃ i, AtlasInChart C_Darb.O (C_Darb.Q x b c q) i) ∧
      (∀ σ : P1P1Chart, AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 (0,0)) (a_cor σ)) ∧
      AtlasInChart C_Darb.O (C_Darb.Q x false false (1,1)) a_11)
    (hChart : ∀ b c i,
      let D := {p : MPt × (ℂ × ℂ) | p.1 ∈ W_cov ∧
        AtlasInChart C_Darb.O (C_Darb.Q p.1 b c p.2) i}
      IsOpen D ∧ AnalyticOnNhd ℂ
        (fun p => atlasCoord C_Darb.phi (C_Darb.Q p.1 b c p.2) i) D) :
  let chartToIdx : P1P1Chart → FixedTangent.Index := fun σ =>
    (if σ.1 then 1 else 0, if σ.2 then 1 else 0)
  let basisMPt : P1P1Chart → MPt := fun τ => Pi.single (chartToIdx τ) (1 : ℂ)
  let Mmat : MPt → Matrix P1P1Chart P1P1Chart ℂ := fun x σ τ =>
    skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (basisMPt τ) σ.1 σ.2 (0, 0) (a_cor σ)
  let v_cor : P1P1Chart → MPt → MPt := fun τ x =>
    ∑ μ : P1P1Chart, ((Mmat x).det⁻¹ * (Mmat x).adjugate μ τ) • basisMPt μ
  let k11 : P1P1Chart → MPt → ℂ := fun τ x =>
    skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) false false (1, 1) a_11
  let r_cor : P1P1Chart → MPt → ℂ := fun τ x => k11 (false, false) x / k11 τ x
  let s_glob : MPt → Bool → Bool → ℂ × ℂ → Fin n → ℂ := fun x ab1 ab2 z a =>
    r_cor (ab1, ab2) x * skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor (ab1, ab2) x) ab1 ab2 z a
  let skyFrame : MPt → Fin n → ℂ × ℂ → ℂ := fun x a q =>
    h4P1Phase (modPatch a).1 * h4P1Phase (modPatch a).2 *
      s_glob x (modPatch a).1 (modPatch a).2 q a
  ∀ x ∈ W_cov, (Mmat x).det ≠ 0 ∧ (∀ τ, k11 τ x ≠ 0) ∧
    (∀ a q, AtlasInChart C_Darb.O (C_Darb.Q x (modPatch a).1 (modPatch a).2 q) a →
      skyFrame x a q ≠ 0) ∧
    (∀ (a b : Fin n) (q : ℂ × ℂ),
      let σ := modPatch a
      let τ := modPatch b
      (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
      AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) a →
      AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) b →
      C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * skyFrame x a q =
        h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q)) := by
  intro chartToIdx basisMPt Mmat v_cor k11 r_cor s_glob skyFrame x0 hx0
  obtain ⟨⟨_,hC⟩,_,_⟩ := hData x0 hx0
  have hAtlasD := hC.1.1
  have hLineD := hC.1.2.1.1
  have hCovD := fun x hx => (hData x hx).2.2.1
  have hKod (x : MPt) (hx : x ∈ W_cov) (v : MPt) :
      IsSkyLineSection C_Darb.O C_Darb.phi C_Darb.c (C_Darb.Q x) 0 0
        (fun a b z i => skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v a b z i) := by
    refine family_kod_section hAtlasD hC.1.2.1 x
      (Filter.mem_of_superset (hOW.mem_nhds hx) fun s hs => (hData s hs).2.1) ?_ v
    intro a b z i hi
    have hd := hChart a b i
    exact ⟨Filter.mem_of_superset (hd.1.mem_nhds (x := (x,z)) ⟨hx,hi⟩) fun _ h => h.2,
      (hd.2 (x,z) ⟨hx,hi⟩).contDiffAt⟩
  have hFactorO11 : ∀ x ∈ W_cov, ∀ (s0 : Bool → Bool → ℂ × ℂ → Fin n → ℂ),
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
    have hxd0 : x ∈ W_cov := hx
    have hxcov := hx
    have hSkyX := (hData x hx).2.1
    have hKodX := hKod x hx v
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
      obtain ⟨hOD, _⟩ := hChart ab1 ab2 a
      have hOpenZ : IsOpen {z' : ℂ × ℂ | AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z') a} := by
        have heq : {z' : ℂ × ℂ | AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z') a} =
            (fun z' => (x, z')) ⁻¹' {q | q.1 ∈ W_cov ∧ AtlasInChart C_Darb.O (C_Darb.Q q.1 ab1 ab2 q.2) a} := by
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
    have hCor := (hData x hx).2.2.2.1
    have hα_eq : α0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false false (0, 0) (a_cor (false, false)) /
        s0 false false (0, 0) (a_cor (false, false)) := by
      have h0 := (hPoly (0, 0)).1
      rw [hfv_eq false false (0, 0) (a_cor (false, false)) (hCor (false, false))] at h0
      simpa using h0.symm
    have hβ_eq : β0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true false (0, 0) (a_cor (true, false)) /
        s0 true false (0, 0) (a_cor (true, false)) := by
      have h0 := (hPoly (0, 0)).2.1
      rw [hfv_eq true false (0, 0) (a_cor (true, false)) (hCor (true, false))] at h0
      simpa using h0.symm
    have hγ_eq : γ0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false true (0, 0) (a_cor (false, true)) /
        s0 false true (0, 0) (a_cor (false, true)) := by
      have h0 := (hPoly (0, 0)).2.2.1
      rw [hfv_eq false true (0, 0) (a_cor (false, true)) (hCor (false, true))] at h0
      simpa using h0.symm
    have hδ_eq : δ0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true true (0, 0) (a_cor (true, true)) /
        s0 true true (0, 0) (a_cor (true, true)) := by
      have h0 := (hPoly (0, 0)).2.2.2
      rw [hfv_eq true true (0, 0) (a_cor (true, true)) (hCor (true, true))] at h0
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
  have hMdet0 : ∀ x ∈ W_cov, (Mmat x).det ≠ 0 := by
    intro x hx hdet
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
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v σ.1 σ.2 (0, 0) (a_cor σ) = 0 := by
      intro σ
      have hlin : skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v σ.1 σ.2 (0, 0) (a_cor σ) =
          ∑ τ : P1P1Chart, c τ * Mmat x σ τ := by
        dsimp only [v, Mmat]
        unfold skyKod
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun τ _ => by rw [map_smul, map_smul, smul_eq_mul]
      rw [hlin]
      have hrow := congrFun hMc σ
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hrow
    have hSkyD0 := (hData x hx).2.1
    obtain ⟨s0, hs0, hs0NZ⟩ := hSkyD0.2.2.2.1
    have hfac := hFactorO11 x hx s0 hs0 hs0NZ v
    have hv_all : ∀ ab1 ab2 z a, AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a →
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z a = 0 := by
      intro ab1 ab2 z a ha
      rw [hfac ab1 ab2 z a ha, hv_cor (false, false), hv_cor (true, false),
        hv_cor (false, true), hv_cor (true, true)]
      cases ab1 <;> cases ab2 <;> simp
    exact hv_ne (hSkyD0.2.2.2.2.1 v hv_all)
  have hv_cor_val : ∀ x ∈ W_cov, ∀ σ τ : P1P1Chart,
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
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hMdet0 x hx), one_smul]
    have hst := congrFun (congrFun hmul σ) τ
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using hst
  have hs_prop : ∀ x ∈ W_cov, ∃ (s0 : Bool → Bool → ℂ × ℂ → Fin n → ℂ) (c00 : ℂ),
      IsSkyLineSection C_Darb.O C_Darb.phi C_Darb.c (C_Darb.Q x) (-1) (-1) s0 ∧
      SkyNowhereZero C_Darb.O (C_Darb.Q x) s0 ∧ c00 ≠ 0 ∧
      (∀ τ : P1P1Chart, k11 τ x ≠ 0) ∧
      ∀ ab1 ab2 z a, AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a →
        s_glob x ab1 ab2 z a = c00 * s0 ab1 ab2 z a := by
    intro x hx
    have hSkyX := (hData x hx).2.1
    obtain ⟨s0, hs0, hs0NZ⟩ := hSkyX.2.2.2.1
    have hCorX := (hData x hx).2.2.2.1
    let c_τ : P1P1Chart → ℂ := fun τ => (s0 τ.1 τ.2 (0, 0) (a_cor τ))⁻¹
    have hc_τ_ne : ∀ τ, c_τ τ ≠ 0 := fun τ =>
      inv_ne_zero (hs0NZ τ.1 τ.2 (0, 0) (a_cor τ) (hCorX τ))
    have hv_self : ∀ (τ : P1P1Chart) (z : ℂ × ℂ) (a : Fin n),
        AtlasInChart C_Darb.O (C_Darb.Q x τ.1 τ.2 z) a →
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) τ.1 τ.2 z a = c_τ τ * s0 τ.1 τ.2 z a := by
      intro τ z a ha
      have hfac := hFactorO11 x hx s0 hs0 hs0NZ (v_cor τ x) τ.1 τ.2 z a ha
      rw [hv_cor_val x hx (false, false) τ, hv_cor_val x hx (true, false) τ,
        hv_cor_val x hx (false, true) τ, hv_cor_val x hx (true, true) τ] at hfac
      rcases τ with ⟨t1, t2⟩
      dsimp only at hfac
      rw [h4b1_corner_poly_self t1 t2 z (fun σ => s0 σ.1 σ.2 (0, 0) (a_cor σ))] at hfac
      exact hfac
    have hk11_val : ∀ τ : P1P1Chart, k11 τ x = c_τ τ * s0 false false (1, 1) a_11 := by
      intro τ
      have hfac := hFactorO11 x hx s0 hs0 hs0NZ (v_cor τ x) false false (1, 1) a_11 (hData x hx).2.2.2.2
      rw [hv_cor_val x hx (false, false) τ, hv_cor_val x hx (true, false) τ,
        hv_cor_val x hx (false, true) τ, hv_cor_val x hx (true, true) τ] at hfac
      rcases τ with ⟨t1, t2⟩
      dsimp only at hfac
      rw [h4b1_corner_poly_11 t1 t2 (fun σ => s0 σ.1 σ.2 (0, 0) (a_cor σ))] at hfac
      exact hfac
    have hs11_ne : s0 false false (1, 1) a_11 ≠ 0 := hs0NZ false false (1, 1) a_11 (hData x hx).2.2.2.2
    have hk11_ne : ∀ τ, k11 τ x ≠ 0 := fun τ => by
      rw [hk11_val τ]; exact mul_ne_zero (hc_τ_ne τ) hs11_ne
    refine ⟨s0, c_τ (false, false), hs0, hs0NZ, hc_τ_ne (false, false), hk11_ne, fun ab1 ab2 z a ha => ?_⟩
    dsimp only [s_glob, r_cor]
    rw [hv_self (ab1, ab2) z a ha, hk11_val (false, false), hk11_val (ab1, ab2)]
    exact h4b1_c_ratio_cancel (hc_τ_ne (ab1, ab2)) hs11_ne
  have hPhase_ne : ∀ b : Bool, h4P1Phase b ≠ 0 := fun b => by
    cases b <;> simp [h4P1Phase, Complex.I_ne_zero]
  obtain ⟨s0, c00, hs0, hs0NZ, hc00, hne, hsEq⟩ := hs_prop x0 hx0
  refine ⟨hMdet0 x0 hx0, hne, ?_, ?_⟩
  · intro a q hq
    let σ := modPatch a
    dsimp only [skyFrame]
    rw [hsEq σ.1 σ.2 q a hq]
    exact mul_ne_zero (mul_ne_zero (hPhase_ne σ.1) (hPhase_ne σ.2))
      (mul_ne_zero hc00 (hs0NZ σ.1 σ.2 q a hq))
  · intro a b q
    dsimp only
    intro hq1 hq2 ha hb
    let σ := modPatch a
    let τ := modPatch b
    have hSkyX := (hData x0 hx0).2.1
    have hP1Same : P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
      refine ⟨?_, ?_⟩
      · by_cases h1 : σ.1 = τ.1
        · left; exact ⟨h1, by simp [p1p1Coord, p1FactorCoord, h1]⟩
        · right; exact ⟨h1, hq1 h1, by simp [p1p1Coord, p1FactorCoord, h1]⟩
      · by_cases h2 : σ.2 = τ.2
        · left; exact ⟨h2, by simp [p1p1Coord, p1FactorCoord, h2]⟩
        · right; exact ⟨h2, hq2 h2, by simp [p1p1Coord, p1FactorCoord, h2]⟩
    have hSameQ := hSkyX.1 σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) hP1Same
    have hb_τ : AtlasInChart C_Darb.O (C_Darb.Q x0 τ.1 τ.2 (p1p1Coord σ τ q)) b :=
      (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSameQ) hb).1
    -- Express s0 σ.1 σ.2 q b in terms of s0 τ.1 τ.2 (p1p1Coord σ τ q) b
    have hs0_p1 : ∀ (a1 a2 b1 : Bool) (w : ℂ × ℂ), (a1 ≠ a2 → w.1 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x0 a1 b1 w) b →
        AtlasInChart C_Darb.O (C_Darb.Q x0 a2 b1 (p1FactorCoord a1 a2 w.1, w.2)) b →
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
        AtlasInChart C_Darb.O (C_Darb.Q x0 a2 b1 w) b →
        AtlasInChart C_Darb.O (C_Darb.Q x0 a2 b2 (w.1, p1FactorCoord b1 b2 w.2)) b →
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
    have hSameMid : AtlasSame C_Darb.O C_Darb.phi (C_Darb.Q x0 σ.1 σ.2 q)
        (C_Darb.Q x0 τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2)) :=
      hSkyX.1 σ.1 σ.2 q τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2) ⟨hP1Same.1, Or.inl ⟨rfl, rfl⟩⟩
    have hb_mid : AtlasInChart C_Darb.O (C_Darb.Q x0 τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2)) b :=
      (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSameMid) hb).1
    have hs0_chain : C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x0 σ.1 σ.2 q) a) * s0 σ.1 σ.2 q a =
        (if σ.1 = τ.1 then 1 else q.1⁻¹) * (if σ.2 = τ.2 then 1 else q.2⁻¹) *
          s0 τ.1 τ.2 (p1p1Coord σ τ q) b := by
      rw [← hs0.2.1 σ.1 σ.2 q a b ha hb, hs0_p1 σ.1 τ.1 σ.2 q hq1 hb hb_mid,
        hs0_p2 τ.1 σ.2 τ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2) hq2 hb_mid hb_τ]
      dsimp only [p1p1Coord]; ring
    dsimp only [skyFrame, h4P1RootTrans]
    rw [hsEq σ.1 σ.2 q a ha, hsEq τ.1 τ.2 (p1p1Coord σ τ q) b hb_τ]
    have hEq1 : C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x0 σ.1 σ.2 q) a) *
          (h4P1Phase σ.1 * h4P1Phase σ.2 * (c00 * s0 σ.1 σ.2 q a)) =
        h4P1Phase σ.1 * h4P1Phase σ.2 * c00 *
          (C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x0 σ.1 σ.2 q) a) * s0 σ.1 σ.2 q a) := by ring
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

theorem S_9_7_joint_prescribed_sky_frame_v1_v1 (hO11 : T_p1p1_section_O11) :
    T_9_7_joint_prescribed_sky_frame_v1 := by
  intro B _ _ n C P patch corner one hP hD D hChart
  let Y := fun b c i (p : (B × MPt) × (ℂ × ℂ)) =>
    atlasCoord (C p.1.1).phi ((C p.1.1).Q p.1.2 b c p.2) i
  let K := fun (p : B × MPt) v b c z i =>
    skyKod (C p.1).phi (C p.1).alpha (C p.1).Q p.2 v b c z i
  have hKod (b c : Bool) (i : Fin n) (v : MPt) :
      AnalyticOnNhd ℂ (fun p => K p.1 v b c p.2 i) (D b c i) := by
    have hAn : AnalyticOnNhd ℂ (Y b c i) (D b c i) := (hChart b c i).2
    let w : (B × MPt) × (ℂ × ℂ) := ((0,v),0)
    let G := fun p => fderiv ℂ (Y b c i) p w
    have hG : AnalyticOnNhd ℂ G (D b c i) :=
      fun p hp => h4b1_an_clm_eval (hAn.fderiv p hp) w
    have hR : AnalyticOnNhd ℂ (fun p =>
        G p 0 + Y b c i p 2 * G p 1 + Y b c i p 3 * G p 4) (D b c i) := by
      intro p hp
      have h1 (m : Fin 5) : AnalyticAt ℂ (fun q => Y b c i q m) p :=
        h4b1_an_comp (hAn p hp) ((p9Proj m).analyticAt _)
      have h2 (m : Fin 5) : AnalyticAt ℂ (fun q => G q m) p :=
        h4b1_an_comp (hG p hp) ((p9Proj m).analyticAt _)
      exact ((h2 0).add ((h1 2).mul (h2 1))).add ((h1 3).mul (h2 4))
    refine AnalyticOnNhd.congr (hChart b c i).1 hR ?_
    rintro ⟨⟨s,x⟩,z⟩ hp
    obtain ⟨⟨_,hC⟩,hDarb,_⟩ := hD (s,x) hp.1
    have hAt := hC.1.1
    have hMem : Y b c i ((s,x),z) ∈ (C s).U i :=
      (hAt.2.1 i ((C s).Q x b c z).1).2 (hAt.2.2.2.2.1 _ _ hp.2)
    let L := ((0 : MPt →L[ℂ] B).prod (ContinuousLinearMap.id ℂ MPt)).prod
      (0 : MPt →L[ℂ] (ℂ × ℂ))
    have hLine : HasFDerivAt (fun u : MPt => ((s,u),z)) L x :=
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id (𝕜 := ℂ) x)).prodMk
        (hasFDerivAt_const z x)
    have hComp := (hAn ((s,x),z) hp).differentiableAt.hasFDerivAt.comp x hLine
    have hFD : fderiv ℂ (fun u => atlasCoord (C s).phi ((C s).Q u b c z) i) x =
        (fderiv ℂ (Y b c i) ((s,x),z)).comp L :=
      hComp.fderiv
    change p81ContactForm (Y b c i ((s,x),z)) (G ((s,x),z)) =
      skyKod (C s).phi (C s).alpha (C s).Q x v b c z i
    unfold skyKod
    rw [hFD]
    exact (hDarb i _ hMem _).symm
  let W (s : B) : Set MPt := {x | (s,x) ∈ P}
  have hWO (s : B) : IsOpen (W s) := hP.preimage (continuous_const.prodMk continuous_id)
  let ins := fun (s : B) (p : MPt × (ℂ × ℂ)) => ((s,p.1),p.2)
  have hIns (s : B) (p : MPt × (ℂ × ℂ)) : AnalyticAt ℂ (ins s) p :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have hSlice (s : B) (b c : Bool) (i : Fin n) :
      IsOpen (ins s ⁻¹' D b c i) ∧ AnalyticOnNhd ℂ (fun p => Y b c i (ins s p))
        (ins s ⁻¹' D b c i) :=
    ⟨(hChart b c i).1.preimage ((continuous_const.prodMk continuous_fst).prodMk continuous_snd),
      fun p hp => h4b1_an_comp (hIns s p) ((hChart b c i).2 _ hp)⟩
  let chartToIdx : P1P1Chart → FixedTangent.Index := fun σ =>
    (if σ.1 then 1 else 0, if σ.2 then 1 else 0)
  let basis : P1P1Chart → MPt := fun τ => Pi.single (chartToIdx τ) (1 : ℂ)
  let M : B × MPt → Matrix P1P1Chart P1P1Chart ℂ := fun p σ τ =>
    K p (basis τ) σ.1 σ.2 (0,0) (corner σ)
  let V : P1P1Chart → B × MPt → MPt := fun τ p =>
    ∑ μ : P1P1Chart, ((M p).det⁻¹ * (M p).adjugate μ τ) • basis μ
  let k : P1P1Chart → B × MPt → ℂ := fun τ p =>
    K p (V τ p) false false (1,1) one
  let F := fun s x (i : Fin n) (z : ℂ × ℂ) =>
    let σ := patch i
    h4P1Phase σ.1 * h4P1Phase σ.2 *
      (k (false,false) (s,x) / k σ (s,x) * K (s,x) (V σ (s,x)) σ.1 σ.2 z i)
  have hSliceData := fun (s : B) => frame_on_slice hO11 (C s) (W s) (hWO s)
    patch corner one (fun x hx => by
      obtain ⟨ha,_,hb,hc⟩ := hD (s,x) hx
      exact ⟨ha,hb,hc⟩) (hSlice s)
  have hm (p : B × MPt) (hp : p ∈ P) : (M p).det ≠ 0 :=
    (hSliceData p.1 p.2 hp).1
  have hk (p : B × MPt) (hp : p ∈ P) : ∀ τ, k τ p ≠ 0 :=
    (hSliceData p.1 p.2 hp).2.1
  have hM (p : B × MPt) (hp : p ∈ P) (σ τ : P1P1Chart) :
      AnalyticAt ℂ (fun q => M q σ τ) p := by
    have hPair : AnalyticAt ℂ (fun q : B × MPt => (q, ((0,0) : ℂ × ℂ))) p :=
      analyticAt_id.prod analyticAt_const
    exact h4b1_an_comp hPair (hKod σ.1 σ.2 (corner σ) (basis τ) (p,(0,0))
      ⟨hp,(hD p hp).2.2.2.2.1 σ⟩)
  have hV (τ : P1P1Chart) (b c : Bool) (i : Fin n) :
      AnalyticOnNhd ℂ (fun u => K u.1 (V τ u.1) b c u.2 i) (D b c i) := by
    have he : (fun u : (B × MPt) × (ℂ × ℂ) => K u.1 (V τ u.1) b c u.2 i) =
        fun u => ∑ μ : P1P1Chart, ((M u.1).det⁻¹ * (M u.1).adjugate μ τ) *
          K u.1 (basis μ) b c u.2 i := by
      funext u
      dsimp only [V,K]
      unfold skyKod
      rw [map_sum,map_sum]
      exact Finset.sum_congr rfl fun μ _ => by rw [map_smul,map_smul,smul_eq_mul]
    rw [he]
    intro u hu
    refine h4b1_analyticAt_sum Finset.univ _ u fun μ _ => ?_
    have hA : AnalyticAt ℂ (fun q => (M q).det⁻¹ * (M q).adjugate μ τ) u.1 :=
      ((h4b1_analyticAt_det M u.1 (hM u.1 hu.1)).inv (hm u.1 hu.1)).mul
        (h4b1_analyticAt_adjugate M u.1 (hM u.1 hu.1) μ τ)
    exact (h4b1_an_comp analyticAt_fst hA).mul (hKod b c i (basis μ) u hu)
  have hK (τ : P1P1Chart) (p : B × MPt) (hp : p ∈ P) : AnalyticAt ℂ (k τ) p := by
    have hPair : AnalyticAt ℂ (fun q : B × MPt => (q, ((1,1) : ℂ × ℂ))) p :=
      analyticAt_id.prod analyticAt_const
    exact h4b1_an_comp hPair (hV τ false false one (p,(1,1)) ⟨hp,(hD p hp).2.2.2.2.2⟩)
  have hF (i : Fin n) : AnalyticOnNhd ℂ (fun u => F u.1.1 u.1.2 i u.2)
      (D (patch i).1 (patch i).2 i) := by
    intro u hu
    let σ := patch i
    have hr : AnalyticAt ℂ (fun p : (B × MPt) × (ℂ × ℂ) => k (false,false) p.1 / k σ p.1) u :=
      h4b1_an_comp analyticAt_fst ((hK (false,false) u.1 hu.1).div
        (hK σ u.1 hu.1) (hk u.1 hu.1 σ))
    exact analyticAt_const.mul (hr.mul (hV σ σ.1 σ.2 i u hu))
  refine ⟨F,hF,?_,?_,fun s x hx => (hSliceData s x hx).2.2.2⟩
  · intro s b c p hp
    obtain ⟨i,hi⟩ := (hD (s,p.1) hp.1).2.2.2.1 b c p.2
    have hm' : p ∈ ins s ⁻¹' D b c i := ⟨hp.1,hi⟩
    exact ⟨i,Filter.mem_of_superset ((hSlice s b c i).1.mem_nhds hm') fun _ h => h.2,
      ((hSlice s b c i).2 p hm').differentiableAt⟩
  · intro s x hx i q hq
    have hAn := h4b1_an_comp (hIns s (x,q)) (hF i (ins s (x,q)) ⟨hx,hq⟩)
    exact ⟨hAn,
      (hSliceData s x hx).2.2.1 i q hq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
