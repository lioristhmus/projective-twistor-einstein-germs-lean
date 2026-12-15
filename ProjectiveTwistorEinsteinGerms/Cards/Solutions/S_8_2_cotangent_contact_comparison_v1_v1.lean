module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_cotangent_contact_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_proj_cotangent_annihilator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_2_cotangent_contact_comparison_v1` (`S_8_2_cotangent_contact_comparison_v1_v1`)

Combines `T_8_2_proj_cotangent_annihilator_v1` (Clauses 1 & 2) with `T_holo_osgood` to prove:
- Clause (3): compact-surface germ biholomorphism extension (manuscript L1619);
- Clause (4): unconditional flat chiral limit `IsContactSkyComparison` on BOTH pure chiral axes
  (`U⁻ = 0` via `flatAlphaSubmersionPlus` and `U⁺ = 0` via `flatAlphaSubmersionMinus`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-! ### Part 1: General holomorphic atlas & local-inverse helpers for Clause (3) -/

private lemma differentiableAt_vec3 {n : ℕ} {f0 f1 f2 : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h0 : DifferentiableAt ℂ f0 x) (h1 : DifferentiableAt ℂ f1 x) (h2 : DifferentiableAt ℂ f2 x) :
    DifferentiableAt ℂ (fun z => ![f0 z, f1 z, f2 z]) x := by
  rw [differentiableAt_pi]
  intro a; fin_cases a <;> assumption

private lemma differentiableAt_vec5 {n : ℕ} {f0 f1 f2 f3 f4 : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h0 : DifferentiableAt ℂ f0 x) (h1 : DifferentiableAt ℂ f1 x) (h2 : DifferentiableAt ℂ f2 x)
    (h3 : DifferentiableAt ℂ f3 x) (h4 : DifferentiableAt ℂ f4 x) :
    DifferentiableAt ℂ (fun z => ![f0 z, f1 z, f2 z, f3 z, f4 z]) x := by
  rw [differentiableAt_pi]
  intro a; fin_cases a <;> assumption

private lemma differentiableAt_fun_div {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (hgx : g x ≠ 0) :
    DifferentiableAt ℂ (fun y => f y / g y) x := by
  have hinv : DifferentiableAt ℂ (fun y => (g y)⁻¹) x := hg.inv hgx
  have hmul : DifferentiableAt ℂ (fun y => f y * (g y)⁻¹) x := hf.mul hinv
  have heq : (fun y => f y * (g y)⁻¹) = (fun y => f y / g y) := by
    funext y; exact (div_eq_mul_inv (f y) (g y)).symm
  rwa [heq] at hmul

private lemma fderiv_fun_inv_apply {n : ℕ} {g : (Fin n → ℂ) → ℂ} {g' : (Fin n → ℂ) →L[ℂ] ℂ}
    {x : Fin n → ℂ} (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) (v : Fin n → ℂ) :
    fderiv ℂ (fun u => (g u)⁻¹) x v = -(g' v) / (g x) ^ 2 := by
  have hinv_diff : DifferentiableAt ℂ (fun u => (g u)⁻¹) x := hg.differentiableAt.inv hgx
  have hmul := hg.mul hinv_diff.hasFDerivAt
  have hne : ∀ᶠ u in 𝓝 x, g u ≠ 0 :=
    hg.continuousAt.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hgx)
  have hev : (g * fun u => (g u)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
    filter_upwards [hne] with u hu
    exact mul_inv_cancel₀ hu
  have h0 : fderiv ℂ (g * fun u => (g u)⁻¹) x = 0 := by
    rw [hev.fderiv_eq, (hasFDerivAt_const (1 : ℂ) x).fderiv]
  have h1 := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ => L v) (hmul.fderiv.symm.trans h0)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, zero_apply] at h1
  have hmul_g := congrArg (fun z => g x * z) h1
  simp only [mul_zero] at hmul_g
  have hcancel : g x * ((g x)⁻¹ * g' v) = g' v := by
    rw [← mul_assoc, mul_inv_cancel₀ hgx, one_mul]
  have h3 : g x ^ 2 * fderiv ℂ (fun u => (g u)⁻¹) x v + g' v = 0 := by
    calc
      g x ^ 2 * fderiv ℂ (fun u => (g u)⁻¹) x v + g' v
          = g x * (g x * fderiv ℂ (fun u => (g u)⁻¹) x v) + g x * ((g x)⁻¹ * g' v) := by
            rw [hcancel]; ring
      _ = g x * (g x * fderiv ℂ (fun u => (g u)⁻¹) x v + (g x)⁻¹ * g' v) := by ring
      _ = 0 := hmul_g
  have h4 : fderiv ℂ (fun u => (g u)⁻¹) x v * g x ^ 2 = -(g' v) :=
    eq_neg_of_add_eq_zero_left (by simpa [mul_comm] using h3)
  rw [eq_div_iff (pow_ne_zero 2 hgx)]
  exact h4

private lemma fderiv_fun_div_apply {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    {f' g' : (Fin n → ℂ) →L[ℂ] ℂ} {x : Fin n → ℂ}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) (v : Fin n → ℂ) :
    fderiv ℂ (fun u => f u / g u) x v = (f' v * g x - f x * g' v) / (g x) ^ 2 := by
  have hinv_diff : DifferentiableAt ℂ (fun u => (g u)⁻¹) x := hg.differentiableAt.inv hgx
  have hm := (hf.mul hinv_diff.hasFDerivAt).fderiv
  have hfun : (f * fun u => (g u)⁻¹) = fun u => f u / g u := by
    funext u; simp only [Pi.mul_apply, div_eq_mul_inv]
  rw [hfun] at hm
  rw [hm]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, fderiv_fun_inv_apply hg hgx v]
  field_simp [hgx]
  ring

private lemma analyticAt_vec_of_diffOn {n m : ℕ} (hOsg : T_holo_osgood)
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
    funext y; ext b; simp [Finset.sum_apply, Pi.single_apply]
  rwa [heq] at hsum

private lemma atlasSame_refl_of_mem {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma atlasSame_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1,
    by rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1⟩

private lemma atlasSame_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have hcoc := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (by rw [hpq.2]; exact hqr.1)
  exact ⟨hcoc.1, by rw [← hcoc.2, hpq.2, hqr.2]⟩

private lemma atlasCoord_eq_of_atlasSame {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hpj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ q j = atlasCoord φ p j := by
  have hqp := atlasSame_symm hA hpq
  have hcoc := hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 hqp.1 (by rw [hqp.2]; exact hpj)
  exact ⟨hcoc.1, by simpa only [atlasCoord, hqp.2] using hcoc.2.symm⟩

private lemma fderiv_transition_inv {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {i j : ι} {y : Fin n → ℂ} (hy : y ∈ O i j) (v : Fin n → ℂ) :
    fderiv ℂ (φ j i) (φ i j y) (fderiv ℂ (φ i j) y v) = v := by
  rcases hA with ⟨_, hO, _, hDiff, hMaps, hInv, _, _⟩
  have hDij := (hDiff i j).differentiableAt ((hO i j).1.mem_nhds hy)
  have hDji := (hDiff j i).differentiableAt ((hO j i).1.mem_nhds (hMaps i j hy))
  have hev : (fun x => φ j i (φ i j x)) =ᶠ[𝓝 y] id := by
    filter_upwards [(hO i j).1.mem_nhds hy] with x hx
    exact hInv i j x hx
  have h1 : fderiv ℂ (fun x => φ j i (φ i j x)) y =
      (fderiv ℂ (φ j i) (φ i j y)).comp (fderiv ℂ (φ i j) y) :=
    (hDji.hasFDerivAt.comp y hDij.hasFDerivAt).fderiv
  have h2 : fderiv ℂ (fun x => φ j i (φ i j x)) y = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
    rw [hev.fderiv_eq, fderiv_id]
  simpa using congrArg (fun L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => L v) (h1.symm.trans h2)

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
    have h1 := hMaps (g y).1 j₀ hgy0
    have h2 : φ j₀ (g y).1 (φ (g y).1 j₀ (g y).2) ∈ O (g y).1 j := by
      rw [hInv (g y).1 j₀ (g y).2 hgy0]; exact hin
    exact (hCoc j₀ (g y).1 j (φ (g y).1 j₀ (g y).2) h1 h2).1
  have hpre : (fun y' => atlasCoord φ (g y') j₀) ⁻¹' O j₀ j ∈ 𝓝 y :=
    hhol.2.continuousAt.preimage_mem_nhds ((hO j₀ j).1.mem_nhds h0j)
  have hev_both : ∀ᶠ y' in 𝓝 y,
      AtlasInChart O (g y') j ∧ atlasCoord φ (g y') j = φ j₀ j (atlasCoord φ (g y') j₀) := by
    filter_upwards [hhol.1, hpre] with y' hy0 hy0j
    have hcoc := hCoc (g y').1 j₀ j (g y').2 hy0 hy0j
    exact ⟨hcoc.1, hcoc.2.symm⟩
  have hev_eq : (fun y' => atlasCoord φ (g y') j) =ᶠ[𝓝 y]
      (fun y' => φ j₀ j (atlasCoord φ (g y') j₀)) := hev_both.mono fun _ h => h.2
  have hDcomp : DifferentiableAt ℂ (fun y' => φ j₀ j (atlasCoord φ (g y') j₀)) y :=
    (((hDiff j₀ j).differentiableAt ((hO j₀ j).1.mem_nhds h0j)).hasFDerivAt.comp y
      hhol.2.hasFDerivAt).differentiableAt
  exact ⟨⟨hev_both.mono fun _ h => h.1, (hev_eq.differentiableAt_iff).mpr hDcomp⟩, hev_eq⟩

private lemma local_bihol_of_fderiv_bijective {ι κ : Type} (hOsg : T_holo_osgood)
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {U' : κ → Set (Fin 5 → ℂ)} {O' : κ → κ → Set (Fin 5 → ℂ)}
    {φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    (hA' : IsHoloAtlas 5 U' O' φ')
    (hfMap : IsAtlasMapOn O φ O' φ' V f)
    {i : ι} {W_dom : Set (Fin 5 → ℂ)} (hW_open : IsOpen W_dom) (hW_sub : W_dom ⊆ V i)
    {y : Fin 5 → ℂ} (hy : y ∈ W_dom) {j : κ} (hin : AtlasInChart O' (f (i, y)) j)
    (hBij : Function.Bijective (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y)) :
    let f_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y' => atlasCoord φ' (f (i, y')) j
    ∃ (B_src B_tgt : Set (Fin 5 → ℂ)) (g_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
      IsOpen B_src ∧ IsOpen B_tgt ∧ y ∈ B_src ∧ f_loc y ∈ B_tgt ∧
      B_src ⊆ W_dom ∧ B_tgt ⊆ U' j ∧
      (∀ y' ∈ B_src, AtlasInChart O' (f (i, y')) j ∧ f_loc y' ∈ B_tgt) ∧
      DifferentiableOn ℂ f_loc B_src ∧ DifferentiableOn ℂ g_loc B_tgt ∧
      (∀ y' ∈ B_src, g_loc (f_loc y') = y') ∧
      (∀ w' ∈ B_tgt, g_loc w' ∈ B_src ∧ f_loc (g_loc w') = w') := by
  dsimp only
  set f_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y' => atlasCoord φ' (f (i, y')) j
  set S : Set (Fin 5 → ℂ) := {y' | y' ∈ W_dom ∧ AtlasInChart O' (f (i, y')) j}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y' ⟨hy'W, hy'j⟩
    have ⟨j₀, hj₀⟩ := hfMap.2 (i, y') (hW_sub hy'W)
    have hhol := (isAtlasHolAt_of_atlasInChart hA' hj₀ hy'j).1
    filter_upwards [hW_open.mem_nhds hy'W, hhol.1] with y'' h1 h2
    exact ⟨h1, h2⟩
  have hDf_on : DifferentiableOn ℂ f_loc S := by
    intro y' ⟨hy'W, hy'j⟩
    have ⟨j₀, hj₀⟩ := hfMap.2 (i, y') (hW_sub hy'W)
    exact (isAtlasHolAt_of_atlasInChart hA' hj₀ hy'j).1.2.differentiableWithinAt
  have hAna : AnalyticAt ℂ f_loc y :=
    analyticAt_vec_of_diffOn hOsg hS_open hDf_on ⟨hy, hin⟩
  let eLin : (Fin 5 → ℂ) ≃ₗ[ℂ] (Fin 5 → ℂ) :=
    LinearEquiv.ofBijective (fderiv ℂ f_loc y).toLinearMap hBij
  let e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ) := eLin.toContinuousLinearEquiv
  have he_eq : (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) = fderiv ℂ f_loc y := by ext v; rfl
  have hstrict : HasStrictFDerivAt f_loc (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) y := by
    rw [he_eq]; exact hAna.hasStrictFDerivAt
  let ph := hstrict.toOpenPartialHomeomorph f_loc
  have hy_src : y ∈ ph.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hAna_symm : AnalyticAt ℂ ph.symm (f_loc y) := by
    have hph_ana : AnalyticAt ℂ ph y := hAna
    have hph_fderiv : fderiv ℂ ph y = (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) := he_eq.symm
    exact ph.analyticAt_symm' hy_src hph_ana hph_fderiv
  obtain ⟨U_inv, hU_inv_sub, hU_inv_open, hfy_inv⟩ :=
    mem_nhds_iff.mp hAna_symm.eventually_analyticAt
  have hpreS_open : IsOpen (ph.target ∩ ph.symm ⁻¹' S) :=
    ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hS_open
  set B_tgt : Set (Fin 5 → ℂ) :=
    (ph.target ∩ U_inv) ∩ (U' j ∩ (ph.target ∩ ph.symm ⁻¹' S))
  have hBtgt_open : IsOpen B_tgt :=
    (ph.open_target.inter hU_inv_open).inter ((hA'.1 j).inter hpreS_open)
  set B_src : Set (Fin 5 → ℂ) := ph.source ∩ ph ⁻¹' B_tgt
  have hBsrc_open : IsOpen B_src :=
    ph.continuousOn.isOpen_inter_preimage ph.open_source hBtgt_open
  have hfy_U' : f_loc y ∈ U' j :=
    (hA'.2.1 j (f (i, y)).1).2 (hA'.2.2.2.2.1 (f (i, y)).1 j hin)
  have hinv_y : ph.symm (f_loc y) = y := ph.left_inv hy_src
  have hfy_tgt : f_loc y ∈ B_tgt :=
    ⟨⟨ph.map_source hy_src, hfy_inv⟩,
      ⟨hfy_U', ⟨ph.map_source hy_src, by change ph.symm (f_loc y) ∈ S; rw [hinv_y]; exact ⟨hy, hin⟩⟩⟩⟩
  have hy_Bsrc : y ∈ B_src := ⟨hy_src, hfy_tgt⟩
  have hBsrc_sub_S : B_src ⊆ S := by
    intro y' ⟨hy'src, hy'tgt⟩
    have hmem : ph.symm (ph y') ∈ S := hy'tgt.2.2.2
    rwa [ph.left_inv hy'src] at hmem
  exact ⟨B_src, B_tgt, ph.symm, hBsrc_open, hBtgt_open, hy_Bsrc, hfy_tgt,
    fun _ h => (hBsrc_sub_S h).1, fun _ hw => hw.2.1,
    fun y' hy' => ⟨(hBsrc_sub_S hy').2, hy'.2⟩,
    hDf_on.mono hBsrc_sub_S,
    fun w' hw' => (hU_inv_sub hw'.1.2).differentiableAt.differentiableWithinAt,
    fun y' hy' => ph.left_inv hy'.1,
    fun w' hw' => ⟨⟨ph.map_target hw'.1.1,
      by simpa only [Set.mem_preimage, ph.right_inv hw'.1.1] using hw'⟩, ph.right_inv hw'.1.1⟩⟩

private lemma exists_strictMono_mem {S : Set ℕ} (hS : S.Infinite) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ m, σ m ∈ S := by
  have hstep : ∀ n : ℕ, ∃ k ∈ S, n < k := fun n => hS.exists_gt n
  choose next hnext_mem hnext_gt using hstep
  let σ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next prev)
  refine ⟨σ, strictMono_nat_of_lt_succ fun m => hnext_gt (σ m), fun m => ?_⟩
  cases m with
  | zero => exact hnext_mem 0
  | succ m => exact hnext_mem (σ m)

/-! ### Part 2: Clause (3) — Compact-surface germ biholomorphism extension (L1619) -/

private lemma compact_germ_bihol_extension {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι]
    (hOsg : T_holo_osgood)
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {U' : κ → Set (Fin 5 → ℂ)} {O' : κ → κ → Set (Fin 5 → ℂ)}
    {φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {V K : ι → Set (Fin 5 → ℂ)} {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) (hA' : IsHoloAtlas 5 U' O' φ')
    (hV : ∀ i, IsOpen (V i) ∧ V i ⊆ U i)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ V i)
    (hfU' : ∀ i, ∀ y ∈ V i, (f (i, y)).2 ∈ U' (f (i, y)).1)
    (hfMap : IsAtlasMapOn O φ O' φ' V f)
    (hfBij : ∀ i, ∀ y ∈ K i, ∀ j, AtlasInChart O' (f (i, y)) j →
      Function.Bijective (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y))
    (hfInj : ∀ i₁ i₂, ∀ y₁ ∈ K i₁, ∀ y₂ ∈ K i₂,
      AtlasSame O' φ' (f (i₁, y₁)) (f (i₂, y₂)) → AtlasSame O φ (i₁, y₁) (i₂, y₂)) :
    let S : Set (ι × (Fin 5 → ℂ)) := {p | p.2 ∈ K p.1}
    let S' : Set (κ × (Fin 5 → ℂ)) := f '' S
    ∃ (W : ι → Set (Fin 5 → ℂ)) (W' : κ → Set (Fin 5 → ℂ))
      (f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)),
      (∀ i, W i ⊆ V i) ∧
      IsAtlasNbhd U O φ W S ∧ IsAtlasNbhd U' O' φ' W' S' ∧
      IsAtlasMapOn O φ O' φ' W f ∧ IsAtlasMapOn O' φ' O φ W' f' ∧
      (∀ p q, AtlasMapsTo O φ O' φ' W f p q → AtlasMapsTo O' φ' O φ W' f' q p) ∧
      (∀ p q, AtlasMapsTo O' φ' O φ W' f' q p → AtlasMapsTo O φ O' φ' W f p q) ∧
      AtlasGermIso U O φ U' O' φ' S S' := by
  dsimp only
  have hLocK : ∀ (i : ι) (a : Fin 5 → ℂ) (ha : a ∈ K i),
      ∃ (B_src B_tgt : Set (Fin 5 → ℂ)) (g_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
        IsOpen B_src ∧ IsOpen B_tgt ∧ a ∈ B_src ∧ (f (i, a)).2 ∈ B_tgt ∧
        B_src ⊆ V i ∧ B_tgt ⊆ U' (f (i, a)).1 ∧
        (∀ y' ∈ B_src, AtlasInChart O' (f (i, y')) (f (i, a)).1 ∧
          atlasCoord φ' (f (i, y')) (f (i, a)).1 ∈ B_tgt) ∧
        DifferentiableOn ℂ (fun y' => atlasCoord φ' (f (i, y')) (f (i, a)).1) B_src ∧
        DifferentiableOn ℂ g_loc B_tgt ∧
        (∀ y' ∈ B_src, g_loc (atlasCoord φ' (f (i, y')) (f (i, a)).1) = y') ∧
        (∀ w' ∈ B_tgt, g_loc w' ∈ B_src ∧ atlasCoord φ' (f (i, g_loc w')) (f (i, a)).1 = w') := by
    intro i a ha
    have hj : AtlasInChart O' (f (i, a)) (f (i, a)).1 := by
      change (f (i, a)).2 ∈ O' (f (i, a)).1 (f (i, a)).1
      rw [(hA'.2.2.1 (f (i, a)).1).1]
      exact hfU' i a ((hK i).2 ha)
    have hfa : atlasCoord φ' (f (i, a)) (f (i, a)).1 = (f (i, a)).2 :=
      (hA'.2.2.1 (f (i, a)).1).2 (f (i, a)).2 (hfU' i a ((hK i).2 ha))
    obtain ⟨B_src, B_tgt, g_loc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      local_bihol_of_fderiv_bijective hOsg hA' hfMap (hV i).1 Subset.rfl
        ((hK i).2 ha) hj (hfBij i a ha (f (i, a)).1 hj)
    dsimp only at h4 h7 h8 h10 h11
    rw [hfa] at h4
    exact ⟨B_src, B_tgt, g_loc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  choose Bsrc Btgt gloc hBsrc_open hBtgt_open hmem_Bsrc hmem_Btgt hBsrc_sub hBtgt_sub
    hBsrc_in hBsrc_diff hBtgt_diff hBsrc_left hBtgt_right using hLocK
  let W₀ : ι → Set (Fin 5 → ℂ) := fun i => ⋃ (a : Fin 5 → ℂ) (ha : a ∈ K i), Bsrc i a ha
  have hW₀_open : ∀ i, IsOpen (W₀ i) := fun i =>
    isOpen_iUnion fun a => isOpen_iUnion fun ha => hBsrc_open i a ha
  have hW₀_sub : ∀ i, W₀ i ⊆ V i := by
    intro i y hy
    rcases mem_iUnion₂.mp hy with ⟨a, ha, hyB⟩
    exact hBsrc_sub i a ha hyB
  have hK_sub_W₀ : ∀ i, K i ⊆ W₀ i := fun i a ha =>
    mem_iUnion₂.mpr ⟨a, ha, hmem_Bsrc i a ha⟩
  have hW₀_bij : ∀ (i : ι) (y : Fin 5 → ℂ), y ∈ W₀ i → ∀ j : κ,
      AtlasInChart O' (f (i, y)) j →
      Function.Bijective (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y) := by
    intro i y hyW₀ j hj
    rcases mem_iUnion₂.mp hyW₀ with ⟨a, ha, hyB⟩
    set j₀ := (f (i, a)).1
    set f₀ : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y' => atlasCoord φ' (f (i, y')) j₀
    have hDf₀ : DifferentiableAt ℂ f₀ y :=
      (hBsrc_diff i a ha).differentiableAt ((hBsrc_open i a ha).mem_nhds hyB)
    have hDg₀ : DifferentiableAt ℂ (gloc i a ha) (f₀ y) :=
      (hBtgt_diff i a ha).differentiableAt ((hBtgt_open i a ha).mem_nhds (hBsrc_in i a ha y hyB).2)
    have hev_id : (gloc i a ha ∘ f₀) =ᶠ[𝓝 y] id := by
      filter_upwards [(hBsrc_open i a ha).mem_nhds hyB] with y' hy'
      exact hBsrc_left i a ha y' hy'
    have hcomp_id : (fderiv ℂ (gloc i a ha) (f₀ y)).comp (fderiv ℂ f₀ y) =
        ContinuousLinearMap.id ℂ (Fin 5 → ℂ) := by
      rw [← (hDg₀.hasFDerivAt.comp y hDf₀.hasFDerivAt).fderiv, hev_id.fderiv_eq, fderiv_id]
    have hInj0 : Function.Injective (fderiv ℂ f₀ y) := by
      intro u v huv
      have h1 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L u) hcomp_id
      have h2 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L v) hcomp_id
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, huv]
    have hhol0 : IsAtlasHolAt O' φ' (fun y' => f (i, y')) y j₀ :=
      ⟨by filter_upwards [(hBsrc_open i a ha).mem_nhds hyB] with y' hy'
          exact (hBsrc_in i a ha y' hy').1, hDf₀⟩
    have ⟨_, hev_j⟩ := isAtlasHolAt_of_atlasInChart hA' hhol0 hj
    have hf₀_in : f₀ y ∈ O' j₀ j := by
      have h1 := hA'.2.2.2.2.1 (f (i, y)).1 j₀ (hBsrc_in i a ha y hyB).1
      have h2 : φ' j₀ (f (i, y)).1 (f₀ y) ∈ O' (f (i, y)).1 j := by
        dsimp only [f₀, atlasCoord]
        rw [hA'.2.2.2.2.2.1 (f (i, y)).1 j₀ (f (i, y)).2 (hBsrc_in i a ha y hyB).1]; exact hj
      exact (hA'.2.2.2.2.2.2.1 j₀ (f (i, y)).1 j (f₀ y) h1 h2).1
    have hDφ' : DifferentiableAt ℂ (φ' j₀ j) (f₀ y) :=
      (hA'.2.2.2.1 j₀ j).differentiableAt ((hA'.2.1 j₀ j).1.mem_nhds hf₀_in)
    have hInj : Function.Injective (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y) := by
      intro u v huv
      have hcomp_eq : fderiv ℂ (fun y' => φ' j₀ j (atlasCoord φ' (f (i, y')) j₀)) y =
          (fderiv ℂ (φ' j₀ j) (f₀ y)).comp (fderiv ℂ f₀ y) :=
        (hDφ'.hasFDerivAt.comp y hDf₀.hasFDerivAt).fderiv
      rw [hev_j.fderiv_eq, hcomp_eq] at huv
      simp only [ContinuousLinearMap.comp_apply] at huv
      have hinv := congrArg (fderiv ℂ (φ' j j₀) (φ' j₀ j (f₀ y))) huv
      rw [fderiv_transition_inv hA' hf₀_in, fderiv_transition_inv hA' hf₀_in] at hinv
      exact hInj0 hinv
    exact ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩
  let W_eps : ℝ → ι → Set (Fin 5 → ℂ) :=
    fun ε i => W₀ i ∩ ⋃ k ∈ K i, Metric.ball k ε
  have hWeps_open : ∀ ε i, IsOpen (W_eps ε i) := fun ε i =>
    (hW₀_open i).inter (isOpen_iUnion fun k => isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hWeps_sub : ∀ ε i, W_eps ε i ⊆ W₀ i := fun _ _ _ h => h.1
  have hK_sub_Weps : ∀ {ε : ℝ}, 0 < ε → ∀ i, K i ⊆ W_eps ε i := fun hε i k hk =>
    ⟨hK_sub_W₀ i hk, mem_iUnion₂.mpr ⟨k, hk, Metric.mem_ball_self hε⟩⟩
  have hExists_inj : ∃ ε : ℝ, 0 < ε ∧
      ∀ (i₁ i₂ : ι), ∀ y₁ ∈ W_eps ε i₁, ∀ y₂ ∈ W_eps ε i₂,
        AtlasSame O' φ' (f (i₁, y₁)) (f (i₂, y₂)) → AtlasSame O φ (i₁, y₁) (i₂, y₂) := by
    by_contra hNo
    push Not at hNo
    have hSeq : ∀ n : ℕ, ∃ (i₁ i₂ : ι) (y₁ y₂ : Fin 5 → ℂ),
        y₁ ∈ W_eps (1 / ((n : ℝ) + 1)) i₁ ∧ y₂ ∈ W_eps (1 / ((n : ℝ) + 1)) i₂ ∧
        AtlasSame O' φ' (f (i₁, y₁)) (f (i₂, y₂)) ∧ ¬ AtlasSame O φ (i₁, y₁) (i₂, y₂) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases hNo (1 / ((n : ℝ) + 1)) hpos with ⟨i₁, i₂, y₁, hy₁, y₂, hy₂, hfs, hns⟩
      exact ⟨i₁, i₂, y₁, y₂, hy₁, hy₂, hfs, hns⟩
    choose i₁ i₂ y₁ y₂ hy₁W hy₂W hfsame hnsame using hSeq
    have hInf_pair : ∃ ab : ι × ι, {n : ℕ | (i₁ n, i₂ n) = ab}.Infinite := by
      by_contra hFin
      push Not at hFin
      have hU : (⋃ ab : ι × ι, {n : ℕ | (i₁ n, i₂ n) = ab}).Finite := Set.finite_iUnion hFin
      have hEq : (⋃ ab : ι × ι, {n : ℕ | (i₁ n, i₂ n) = ab}) = Set.univ := by ext n; simp
      rw [hEq] at hU
      exact Set.infinite_univ hU
    obtain ⟨⟨c₁, c₂⟩, hInf⟩ := hInf_pair
    obtain ⟨σ, hσ_mono, hσ_mem⟩ := exists_strictMono_mem hInf
    have hc₁ : ∀ m, i₁ (σ m) = c₁ := fun m => congrArg Prod.fst (hσ_mem m)
    have hc₂ : ∀ m, i₂ (σ m) = c₂ := fun m => congrArg Prod.snd (hσ_mem m)
    have hk₁_ex : ∀ m, ∃ k ∈ K c₁, dist (y₁ (σ m)) k < 1 / ((σ m : ℝ) + 1) := by
      intro m
      have hmem := (hy₁W (σ m)).2
      rw [hc₁ m] at hmem
      rcases mem_iUnion₂.mp hmem with ⟨k, hk, hball⟩
      exact ⟨k, hk, Metric.mem_ball.mp hball⟩
    have hk₂_ex : ∀ m, ∃ k ∈ K c₂, dist (y₂ (σ m)) k < 1 / ((σ m : ℝ) + 1) := by
      intro m
      have hmem := (hy₂W (σ m)).2
      rw [hc₂ m] at hmem
      rcases mem_iUnion₂.mp hmem with ⟨k, hk, hball⟩
      exact ⟨k, hk, Metric.mem_ball.mp hball⟩
    choose k₁ hk₁_mem hk₁_dist using hk₁_ex
    choose k₂ hk₂_mem hk₂_dist using hk₂_ex
    have hcomp : IsCompact (K c₁ ×ˢ K c₂) := (hK c₁).1.prod (hK c₂).1
    obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, τ, hτ_mono, hτ_tend⟩ :=
      hcomp.isSeqCompact (x := fun m => (k₁ m, k₂ m)) (fun m => ⟨hk₁_mem m, hk₂_mem m⟩)
    set u₁ : ℕ → Fin 5 → ℂ := fun m => y₁ (σ (τ m))
    set u₂ : ℕ → Fin 5 → ℂ := fun m => y₂ (σ (τ m))
    have hinv_zero : Tendsto (fun m : ℕ => (1 : ℝ) / ((σ (τ m) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (hσ_mono.tendsto_atTop.comp hτ_mono.tendsto_atTop)
    have hu₁_tend : Tendsto u₁ atTop (𝓝 a₁) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg)
        (fun m => (dist_triangle (u₁ m) (k₁ (τ m)) a₁).trans
          (add_le_add (le_of_lt (hk₁_dist (τ m))) le_rfl)) ?_
      have hk1_t : Tendsto (fun m => dist (k₁ (τ m)) a₁) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp ((continuous_fst.tendsto (a₁, a₂)).comp hτ_tend)
      simpa using hinv_zero.add hk1_t
    have hu₂_tend : Tendsto u₂ atTop (𝓝 a₂) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg)
        (fun m => (dist_triangle (u₂ m) (k₂ (τ m)) a₂).trans
          (add_le_add (le_of_lt (hk₂_dist (τ m))) le_rfl)) ?_
      have hk2_t : Tendsto (fun m => dist (k₂ (τ m)) a₂) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp ((continuous_snd.tendsto (a₁, a₂)).comp hτ_tend)
      simpa using hinv_zero.add hk2_t
    have hfsame_u : ∀ m, AtlasSame O' φ' (f (c₁, u₁ m)) (f (c₂, u₂ m)) := by
      intro m; have h := hfsame (σ (τ m)); rwa [hc₁ (τ m), hc₂ (τ m)] at h
    have hnsame_u : ∀ m, ¬ AtlasSame O φ (c₁, u₁ m) (c₂, u₂ m) := by
      intro m; have h := hnsame (σ (τ m)); rwa [hc₁ (τ m), hc₂ (τ m)] at h
    have hu₁_V : ∀ m, u₁ m ∈ V c₁ := by
      intro m; have h := hW₀_sub (i₁ (σ (τ m))) (hy₁W (σ (τ m))).1; rwa [hc₁ (τ m)] at h
    set j₁ := (f (c₁, a₁)).1
    set j₂ := (f (c₂, a₂)).1
    have hj₁_a : AtlasInChart O' (f (c₁, a₁)) j₁ := by
      change (f (c₁, a₁)).2 ∈ O' j₁ j₁; rw [(hA'.2.2.1 j₁).1]; exact hfU' c₁ a₁ ((hK c₁).2 ha₁)
    have hj₂_a : AtlasInChart O' (f (c₂, a₂)) j₂ := by
      change (f (c₂, a₂)).2 ∈ O' j₂ j₂; rw [(hA'.2.2.1 j₂).1]; exact hfU' c₂ a₂ ((hK c₂).2 ha₂)
    have hhol₁ := (isAtlasHolAt_of_atlasInChart hA' (hfMap.2 (c₁, a₁) ((hK c₁).2 ha₁)).choose_spec hj₁_a).1
    have hhol₂ := (isAtlasHolAt_of_atlasInChart hA' (hfMap.2 (c₂, a₂) ((hK c₂).2 ha₂)).choose_spec hj₂_a).1
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((hu₁_tend.eventually hhol₁.1).and (hu₂_tend.eventually hhol₂.1))
    set s : ℕ → Fin 5 → ℂ := fun m => atlasCoord φ' (f (c₁, u₁ (m + M))) j₁
    have hsO' : ∀ m, s m ∈ O' j₁ j₂ ∧ φ' j₁ j₂ (s m) = atlasCoord φ' (f (c₂, u₂ (m + M))) j₂ := by
      intro m
      have ⟨hin1, hin2⟩ := hM (m + M) (Nat.le_add_left M m)
      have h2 : AtlasSame O' φ' (j₁, s m) (f (c₁, u₁ (m + M))) := atlasSame_symm hA' ⟨hin1, rfl⟩
      have h3 : AtlasSame O' φ' (f (c₂, u₂ (m + M))) (j₂, atlasCoord φ' (f (c₂, u₂ (m + M))) j₂) :=
        ⟨hin2, rfl⟩
      exact atlasSame_trans hA' (atlasSame_trans hA' h2 (hfsame_u (m + M))) h3
    have hs_tend : Tendsto s atTop (𝓝 (f (c₁, a₁)).2) := by
      have h1 : Tendsto (fun m => atlasCoord φ' (f (c₁, u₁ m)) j₁) atTop
          (𝓝 (atlasCoord φ' (f (c₁, a₁)) j₁)) := hhol₁.2.continuousAt.tendsto.comp hu₁_tend
      have hat1 : atlasCoord φ' (f (c₁, a₁)) j₁ = (f (c₁, a₁)).2 :=
        (hA'.2.2.1 j₁).2 (f (c₁, a₁)).2 (hfU' c₁ a₁ ((hK c₁).2 ha₁))
      rw [hat1] at h1
      exact h1.comp (tendsto_add_atTop_nat M)
    have hφs_tend : Tendsto (fun m => φ' j₁ j₂ (s m)) atTop (𝓝 (f (c₂, a₂)).2) := by
      have h1 : Tendsto (fun m => atlasCoord φ' (f (c₂, u₂ m)) j₂) atTop
          (𝓝 (atlasCoord φ' (f (c₂, a₂)) j₂)) := hhol₂.2.continuousAt.tendsto.comp hu₂_tend
      have hat2 : atlasCoord φ' (f (c₂, a₂)) j₂ = (f (c₂, a₂)).2 :=
        (hA'.2.2.1 j₂).2 (f (c₂, a₂)).2 (hfU' c₂ a₂ ((hK c₂).2 ha₂))
      rw [hat2] at h1
      exact (h1.comp (tendsto_add_atTop_nat M)).congr fun m => (hsO' m).2.symm
    have hfa_same : AtlasSame O' φ' (f (c₁, a₁)) (f (c₂, a₂)) :=
      hA'.2.2.2.2.2.2.2 j₁ j₂ (f (c₁, a₁)).2 (hfU' c₁ a₁ ((hK c₁).2 ha₁))
        (f (c₂, a₂)).2 (hfU' c₂ a₂ ((hK c₂).2 ha₂))
        ⟨s, fun m => (hsO' m).1, hs_tend, hφs_tend⟩
    have ha_same : AtlasSame O φ (c₁, a₁) (c₂, a₂) := hfInj c₁ c₂ a₁ ha₁ a₂ ha₂ hfa_same
    have hDφ12 : ContinuousAt (φ c₁ c₂) a₁ :=
      ((hA.2.2.2.1 c₁ c₂).differentiableAt ((hA.2.1 c₁ c₂).1.mem_nhds ha_same.1)).continuousAt
    have hev_O12 : ∀ᶠ m in atTop, u₁ m ∈ O c₁ c₂ :=
      hu₁_tend.eventually ((hA.2.1 c₁ c₂).1.mem_nhds ha_same.1)
    have hev_z1 : ∀ᶠ m in atTop, φ c₁ c₂ (u₁ m) ∈ Bsrc c₂ a₂ ha₂ :=
      hu₁_tend.eventually (hDφ12.preimage_mem_nhds ((hBsrc_open c₂ a₂ ha₂).mem_nhds
        (by rw [ha_same.2]; exact hmem_Bsrc c₂ a₂ ha₂)))
    have hev_u2 : ∀ᶠ m in atTop, u₂ m ∈ Bsrc c₂ a₂ ha₂ :=
      hu₂_tend.eventually ((hBsrc_open c₂ a₂ ha₂).mem_nhds (hmem_Bsrc c₂ a₂ ha₂))
    obtain ⟨m, hmO, hmz1, hmu2⟩ := (hev_O12.and (hev_z1.and hev_u2)).exists
    have hfz1 : AtlasSame O' φ' (f (c₁, u₁ m)) (f (c₂, φ c₁ c₂ (u₁ m))) :=
      hfMap.1 (c₁, u₁ m) (c₂, φ c₁ c₂ (u₁ m)) (hu₁_V m) (hBsrc_sub c₂ a₂ ha₂ hmz1) ⟨hmO, rfl⟩
    have hf_eq : AtlasSame O' φ' (f (c₂, φ c₁ c₂ (u₁ m))) (f (c₂, u₂ m)) :=
      atlasSame_trans hA' (atlasSame_symm hA' hfz1) (hfsame_u m)
    have hcoord_eq : atlasCoord φ' (f (c₂, φ c₁ c₂ (u₁ m))) j₂ =
        atlasCoord φ' (f (c₂, u₂ m)) j₂ :=
      (atlasCoord_eq_of_atlasSame hA' hf_eq (hBsrc_in c₂ a₂ ha₂ _ hmz1).1).2.symm
    have hpt_eq : φ c₁ c₂ (u₁ m) = u₂ m := by
      rw [← hBsrc_left c₂ a₂ ha₂ _ hmz1, hcoord_eq, hBsrc_left c₂ a₂ ha₂ _ hmu2]
    exact hnsame_u m ⟨hmO, hpt_eq⟩
  obtain ⟨ε, hε_pos, hGlobalInj⟩ := hExists_inj
  let W : ι → Set (Fin 5 → ℂ) := W_eps ε
  have hW_open : ∀ i, IsOpen (W i) := hWeps_open ε
  have hW_sub_W₀ : ∀ i, W i ⊆ W₀ i := hWeps_sub ε
  have hW_sub_V : ∀ i, W i ⊆ V i := fun i => (hW_sub_W₀ i).trans (hW₀_sub i)
  have hW_sub_U : ∀ i, W i ⊆ U i := fun i => (hW_sub_V i).trans (fun _ h => (hV i).2 h)
  have hK_sub_W : ∀ i, K i ⊆ W i := hK_sub_Weps hε_pos
  let W' : κ → Set (Fin 5 → ℂ) :=
    fun j => {w | w ∈ U' j ∧ ∃ i : ι, ∃ y ∈ W i, AtlasSame O' φ' (f (i, y)) (j, w)}
  have hW'_sub_U' : ∀ j, W' j ⊆ U' j := fun _ _ h => h.1
  have hW'_open : ∀ j, IsOpen (W' j) := by
    intro j
    rw [isOpen_iff_mem_nhds]
    intro w ⟨_, i, y, hyW, hsame⟩
    have hin : AtlasInChart O' (f (i, y)) j := hsame.1
    obtain ⟨U_src, U_tgt, g_loc, _, hUtgt_open, _, hw_tgt, hUsrc_sub, hUtgt_sub,
      hUsrc_in, _, _, _, hUtgt_right⟩ :=
      local_bihol_of_fderiv_bijective hOsg hA' hfMap (hW_open i) (hW_sub_V i)
        hyW hin (hW₀_bij i y (hW_sub_W₀ i hyW) j hin)
    dsimp only at hw_tgt hUsrc_in hUtgt_right
    have hw_eq : atlasCoord φ' (f (i, y)) j = w := hsame.2
    have hw_mem : w ∈ U_tgt := by rwa [← hw_eq]
    refine Filter.mem_of_superset (hUtgt_open.mem_nhds hw_mem) fun w' hw' => ?_
    have ⟨hg_src, hfg⟩ := hUtgt_right w' hw'
    exact ⟨hUtgt_sub hw', i, g_loc w', hUsrc_sub hg_src, (hUsrc_in _ hg_src).1, hfg⟩
  let d₀ : ι × (Fin 5 → ℂ) := (Classical.arbitrary ι, 0)
  let f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ) := fun q =>
    open Classical in
    if h : ∃ p : ι × (Fin 5 → ℂ), p.2 ∈ W p.1 ∧ AtlasSame O' φ' (f p) q then h.choose else d₀
  have hf'_spec : ∀ q : κ × (Fin 5 → ℂ), q.2 ∈ W' q.1 →
      (f' q).2 ∈ W (f' q).1 ∧ AtlasSame O' φ' (f (f' q)) q := by
    intro q ⟨_, i, y, hyW, hsame⟩
    have hex : ∃ p : ι × (Fin 5 → ℂ), p.2 ∈ W p.1 ∧ AtlasSame O' φ' (f p) q :=
      ⟨(i, y), hyW, hsame⟩
    dsimp only [f']
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  have hNbhdW : IsAtlasNbhd U O φ W {p | p.2 ∈ K p.1} :=
    ⟨fun i => ⟨hW_open i, hW_sub_U i⟩,
      fun p hp => ⟨p, atlasSame_refl_of_mem hA (hW_sub_U p.1 (hK_sub_W p.1 hp)), hK_sub_W p.1 hp⟩⟩
  have hNbhdW' : IsAtlasNbhd U' O' φ' W' (f '' {p | p.2 ∈ K p.1}) := by
    refine ⟨fun j => ⟨hW'_open j, hW'_sub_U' j⟩, ?_⟩
    rintro q ⟨p, hpK, rfl⟩
    have hpW : p.2 ∈ W p.1 := hK_sub_W p.1 hpK
    have hqU' : (f p).2 ∈ U' (f p).1 := hfU' p.1 p.2 (hW_sub_V p.1 hpW)
    have hqW' : (f p).2 ∈ W' (f p).1 :=
      ⟨hqU', p.1, p.2, hpW, atlasSame_refl_of_mem hA' hqU'⟩
    exact ⟨f p, atlasSame_refl_of_mem hA' hqU', hqW'⟩
  have hfMapW : IsAtlasMapOn O φ O' φ' W f :=
    ⟨fun p q hp hq hpq => hfMap.1 p q (hW_sub_V p.1 hp) (hW_sub_V q.1 hq) hpq,
      fun p hp => hfMap.2 p (hW_sub_V p.1 hp)⟩
  have hf'MapW' : IsAtlasMapOn O' φ' O φ W' f' := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq₁ hq₂ hq12
      have ⟨hp₁W, hfp₁⟩ := hf'_spec q₁ hq₁
      have ⟨hp₂W, hfp₂⟩ := hf'_spec q₂ hq₂
      have hff : AtlasSame O' φ' (f (f' q₁)) (f (f' q₂)) :=
        atlasSame_trans hA' (atlasSame_trans hA' hfp₁ hq12) (atlasSame_symm hA' hfp₂)
      exact hGlobalInj (f' q₁).1 (f' q₂).1 (f' q₁).2 hp₁W (f' q₂).2 hp₂W hff
    · rintro ⟨j, w⟩ hw
      have ⟨hp₀W, hfp₀⟩ := hf'_spec (j, w) hw
      set i₀ := (f' (j, w)).1
      set y₀ := (f' (j, w)).2
      have hin : AtlasInChart O' (f (i₀, y₀)) j := hfp₀.1
      obtain ⟨U_src, U_tgt, g_loc, _, hUtgt_open, _, hw_tgt, hUsrc_sub, hUtgt_sub,
        hUsrc_in, _, hgloc_diff, _, hUtgt_right⟩ :=
        local_bihol_of_fderiv_bijective hOsg hA' hfMap (hW_open i₀) (hW_sub_V i₀)
          hp₀W hin (hW₀_bij i₀ y₀ (hW_sub_W₀ i₀ hp₀W) j hin)
      dsimp only at hw_tgt hUsrc_in hUtgt_right
      have hw_eq : atlasCoord φ' (f (i₀, y₀)) j = w := hfp₀.2
      have hw_mem : w ∈ U_tgt := by rwa [← hw_eq]
      have hev : ∀ᶠ w' in 𝓝 w,
          AtlasInChart O (f' (j, w')) i₀ ∧ atlasCoord φ (f' (j, w')) i₀ = g_loc w' := by
        filter_upwards [hUtgt_open.mem_nhds hw_mem] with w' hw'
        have ⟨hg_src, hfg⟩ := hUtgt_right w' hw'
        have hw'_W' : w' ∈ W' j :=
          ⟨hUtgt_sub hw', i₀, g_loc w', hUsrc_sub hg_src, (hUsrc_in _ hg_src).1, hfg⟩
        have ⟨hfw'W, hffw'⟩ := hf'_spec (j, w') hw'_W'
        have hff : AtlasSame O' φ' (f (f' (j, w'))) (f (i₀, g_loc w')) :=
          atlasSame_trans hA' hffw' (atlasSame_symm hA' ⟨(hUsrc_in _ hg_src).1, hfg⟩)
        exact hGlobalInj (f' (j, w')).1 i₀ (f' (j, w')).2 hfw'W (g_loc w') (hUsrc_sub hg_src) hff
      refine ⟨i₀, hev.mono fun _ h => h.1, ?_⟩
      have heq : (fun w' => atlasCoord φ (f' (j, w')) i₀) =ᶠ[𝓝 w] g_loc := hev.mono fun _ h => h.2
      exact (heq.differentiableAt_iff).mpr (hgloc_diff.differentiableAt (hUtgt_open.mem_nhds hw_mem))
  have hFwd : ∀ p q, AtlasMapsTo O φ O' φ' W f p q → AtlasMapsTo O' φ' O φ W' f' q p := by
    rintro p q ⟨p₀, hp0, hp0W, hfp0q⟩
    have hq0U' : (f p₀).2 ∈ U' (f p₀).1 := hfU' p₀.1 p₀.2 (hW_sub_V p₀.1 hp0W)
    have hq0W' : (f p₀).2 ∈ W' (f p₀).1 :=
      ⟨hq0U', p₀.1, p₀.2, hp0W, atlasSame_refl_of_mem hA' hq0U'⟩
    have ⟨hf'W, hff'⟩ := hf'_spec (f p₀) hq0W'
    have hf'p0 : AtlasSame O φ (f' (f p₀)) p₀ :=
      hGlobalInj (f' (f p₀)).1 p₀.1 (f' (f p₀)).2 hf'W p₀.2 hp0W hff'
    exact ⟨f p₀, atlasSame_symm hA' hfp0q, hq0W', atlasSame_trans hA hf'p0 (atlasSame_symm hA hp0)⟩
  have hBwd : ∀ p q, AtlasMapsTo O' φ' O φ W' f' q p → AtlasMapsTo O φ O' φ' W f p q := by
    rintro p q ⟨q₀, hq0, hq0W', hf'q0p⟩
    have ⟨hp0W, hff'⟩ := hf'_spec q₀ hq0W'
    exact ⟨f' q₀, atlasSame_symm hA hf'q0p, hp0W, atlasSame_trans hA' hff' (atlasSame_symm hA' hq0)⟩
  have hIso : AtlasGermIso U O φ U' O' φ' {p | p.2 ∈ K p.1} (f '' {p | p.2 ∈ K p.1}) := by
    refine ⟨W, W', f, f', hNbhdW, hNbhdW', hfMapW, hf'MapW', ?_, ?_, ?_, ?_⟩
    · intro p hpW _
      have hq0U' : (f p).2 ∈ U' (f p).1 := hfU' p.1 p.2 (hW_sub_V p.1 hpW)
      have hq0W' : (f p).2 ∈ W' (f p).1 :=
        ⟨hq0U', p.1, p.2, hpW, atlasSame_refl_of_mem hA' hq0U'⟩
      have ⟨hf'W, hff'⟩ := hf'_spec (f p) hq0W'
      exact ⟨f p, atlasSame_refl_of_mem hA' hq0U', hq0W',
        hGlobalInj (f' (f p)).1 p.1 (f' (f p)).2 hf'W p.2 hpW hff'⟩
    · intro q hqW' _
      have ⟨hpW, hff'⟩ := hf'_spec q hqW'
      exact ⟨f' q, atlasSame_refl_of_mem hA (hW_sub_U (f' q).1 hpW), hpW, hff'⟩
    · intro p hpK
      have hpW : p.2 ∈ W p.1 := hK_sub_W p.1 hpK
      exact ⟨f p, ⟨p, hpK, rfl⟩, p, atlasSame_refl_of_mem hA (hW_sub_U p.1 hpW), hpW,
        atlasSame_refl_of_mem hA' (hfU' p.1 p.2 (hW_sub_V p.1 hpW))⟩
    · rintro q ⟨p, hpK, rfl⟩
      have hpW : p.2 ∈ W p.1 := hK_sub_W p.1 hpK
      have hqU' : (f p).2 ∈ U' (f p).1 := hfU' p.1 p.2 (hW_sub_V p.1 hpW)
      have hqW' : (f p).2 ∈ W' (f p).1 :=
        ⟨hqU', p.1, p.2, hpW, atlasSame_refl_of_mem hA' hqU'⟩
      have ⟨hf'W, hff'⟩ := hf'_spec (f p) hqW'
      exact ⟨p, hpK, f p, atlasSame_refl_of_mem hA' hqU', hqW',
        hGlobalInj (f' (f p)).1 p.1 (f' (f p)).2 hf'W p.2 hpW hff'⟩
  exact ⟨W, W', f', hW_sub_V, hNbhdW, hNbhdW', hfMapW, hf'MapW', hFwd, hBwd, hIso⟩


/-! ### Part 3: Clause (4) — Flat twistor 3-fold and flat ray contact 5-fold atlases -/

private lemma flatTwistor_isHoloAtlas :
    IsHoloAtlas 3 flatTwistorU flatTwistorO flatTwistorPhi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact isOpen_univ
  · intro a b
    unfold flatTwistorO flatTwistorU
    split_ifs
    · exact ⟨isOpen_univ, Subset.rfl⟩
    · exact ⟨isClosed_singleton.isOpen_compl.preimage (continuous_apply 2), subset_univ _⟩
  · intro a
    simp [flatTwistorO, flatTwistorU, flatTwistorPhi]
  · intro a b
    unfold flatTwistorO flatTwistorPhi
    split_ifs
    · exact differentiableOn_id
    · intro y hy
      have h2 : y 2 ≠ 0 := hy
      have h0 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 0) y := (differentiableAt_pi.mp differentiableAt_id) 0
      have h1 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 1) y := (differentiableAt_pi.mp differentiableAt_id) 1
      have h2d : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 2) y := (differentiableAt_pi.mp differentiableAt_id) 2
      have hq0 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 0 / u 2) y := differentiableAt_fun_div h0 h2d h2
      have hq1 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 1 / u 2) y := differentiableAt_fun_div h1 h2d h2
      have hq2 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => (u 2)⁻¹) y := h2d.inv h2
      exact (differentiableAt_vec3 hq0 hq1 hq2).differentiableWithinAt
  · intro a b y hy
    cases a <;> cases b <;> simp [flatTwistorO, flatTwistorPhi] at hy ⊢
    · exact hy
    · exact hy
  · intro a b y hy
    cases a <;> cases b <;> simp only [flatTwistorO, flatTwistorPhi, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false] at hy ⊢
    · ext k; fin_cases k <;> simp [div_inv_eq_mul, div_mul_cancel₀ _ hy]
    · ext k; fin_cases k <;> simp [div_inv_eq_mul, div_mul_cancel₀ _ hy]
  · intro a b l y hy hyl
    cases a <;> cases b <;> cases l <;>
      simp only [flatTwistorO, flatTwistorPhi, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, Set.mem_univ, Set.mem_ofPred_eq] at hy hyl ⊢
    · exact ⟨trivial, trivial⟩
    · exact ⟨hyl, trivial⟩
    · exact ⟨trivial, by ext k; fin_cases k <;> simp [div_inv_eq_mul, div_mul_cancel₀ _ hy]⟩
    · exact ⟨hy, trivial⟩
    · exact ⟨hy, trivial⟩
    · exact ⟨trivial, by ext k; fin_cases k <;> simp [div_inv_eq_mul, div_mul_cancel₀ _ hy]⟩
    · exact ⟨hyl, trivial⟩
    · exact ⟨trivial, trivial⟩
  · intro a b x _ y _ ⟨s, hsO, hs_x, hφs_y⟩
    by_cases hab : a = b
    · subst hab
      simp only [flatTwistorO, flatTwistorPhi, ↓reduceIte, Set.mem_univ, true_and] at hφs_y ⊢
      exact tendsto_nhds_unique hs_x hφs_y
    · simp only [flatTwistorO, flatTwistorPhi, hab, ↓reduceIte, Set.mem_ofPred_eq] at hsO hφs_y ⊢
      have hx2 : x 2 ≠ 0 := by
        have h1 : Tendsto (fun m => s m 2) atTop (𝓝 (x 2)) :=
          (continuous_apply 2).continuousAt.tendsto.comp hs_x
        have h2 : Tendsto (fun m => (s m 2)⁻¹) atTop (𝓝 (y 2)) :=
          ((continuous_apply 2).continuousAt.tendsto.comp hφs_y).congr fun _ => rfl
        have hprod : Tendsto (fun m => s m 2 * (s m 2)⁻¹) atTop (𝓝 (x 2 * y 2)) := h1.mul h2
        have hone : (fun m => s m 2 * (s m 2)⁻¹) = fun _ => (1 : ℂ) := by
          funext m; exact mul_inv_cancel₀ (hsO m)
        rw [hone] at hprod
        have heq : x 2 * y 2 = 1 := tendsto_nhds_unique hprod tendsto_const_nhds
        exact left_ne_zero_of_mul (by rw [heq]; exact one_ne_zero)
      refine ⟨hx2, ?_⟩
      have h0 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 0) x := (differentiableAt_pi.mp differentiableAt_id) 0
      have h1 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 1) x := (differentiableAt_pi.mp differentiableAt_id) 1
      have h2d : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 2) x := (differentiableAt_pi.mp differentiableAt_id) 2
      have hq0 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 0 / u 2) x := differentiableAt_fun_div h0 h2d hx2
      have hq1 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => u 1 / u 2) x := differentiableAt_fun_div h1 h2d hx2
      have hq2 : DifferentiableAt ℂ (fun u : Fin 3 → ℂ => (u 2)⁻¹) x := h2d.inv hx2
      have hcont := (differentiableAt_vec3 hq0 hq1 hq2).continuousAt
      exact tendsto_nhds_unique (hcont.tendsto.comp hs_x) hφs_y

private def k5OptK (b : Bool) (x : P9Pt) : P9Pt := if b then k5FlipKappa x else x
private def k5OptP (b : Bool) (x : P9Pt) : P9Pt := if b then k5FlipPi x else x

private lemma k5Transition_eq_opt (c c' : K5Chart) (x : P9Pt) :
    k5Transition c c' x = k5OptP (c.1 != c'.1) (k5OptK (c.2 != c'.2) x) := by
  rcases c with ⟨p1, k1⟩; rcases c' with ⟨p2, k2⟩
  cases p1 <;> cases p2 <;> cases k1 <;> cases k2 <;> rfl

private lemma k5FlipKappa_inv {x : P9Pt} (h2 : x 2 ≠ 0) : k5FlipKappa (k5FlipKappa x) = x := by
  ext i; fin_cases i <;> simp [k5FlipKappa, div_inv_eq_mul, div_mul_cancel₀ _ h2]

private lemma k5FlipPi_inv {x : P9Pt} (h4 : x 4 ≠ 0) : k5FlipPi (k5FlipPi x) = x := by
  ext i
  fin_cases i
  · simp [k5FlipPi, div_inv_eq_mul, div_mul_cancel₀ _ h4]
  · simp [k5FlipPi, div_inv_eq_mul, div_mul_cancel₀ _ h4]
  · simp [k5FlipPi]
  · change -((x 0 / x 4 + x 2 * (x 1 / x 4)) + (x 4)⁻¹ * -(x 0 + x 2 * x 1 + x 4 * x 3)) = x 3
    field_simp [h4]; ring
  · simp [k5FlipPi]

private lemma k5FlipPi_comm_k5FlipKappa {x : P9Pt} (h2 : x 2 ≠ 0) :
    k5FlipPi (k5FlipKappa x) = k5FlipKappa (k5FlipPi x) := by
  ext i
  fin_cases i
  · simp [k5FlipPi, k5FlipKappa]
  · simp [k5FlipPi, k5FlipKappa]
  · simp [k5FlipPi, k5FlipKappa]
  · change -(x 1 + (x 2)⁻¹ * x 0 + x 4 * (x 3 / x 2)) = -(x 0 + x 2 * x 1 + x 4 * x 3) / x 2
    field_simp [h2]; ring
  · simp [k5FlipPi, k5FlipKappa]

private lemma k5OptK_coord4 (b : Bool) (x : P9Pt) : (k5OptK b x) 4 = x 4 := by
  cases b <;> simp [k5OptK, k5FlipKappa]

private lemma k5OptP_coord2 (b : Bool) (x : P9Pt) : (k5OptP b x) 2 = x 2 := by
  cases b <;> simp [k5OptP, k5FlipPi]

private lemma k5OptK_coord2 (b : Bool) (x : P9Pt) : (k5OptK b x) 2 = if b then (x 2)⁻¹ else x 2 := by
  cases b <;> simp [k5OptK, k5FlipKappa]

private lemma k5OptP_coord4 (b : Bool) (x : P9Pt) : (k5OptP b x) 4 = if b then (x 4)⁻¹ else x 4 := by
  cases b <;> simp [k5OptP, k5FlipPi]

private lemma k5OptP_comm_k5OptK (bp bk : Bool) {x : P9Pt} (h2 : bk = true → x 2 ≠ 0) :
    k5OptP bp (k5OptK bk x) = k5OptK bk (k5OptP bp x) := by
  cases bp <;> cases bk
  · rfl
  · rfl
  · rfl
  · exact k5FlipPi_comm_k5FlipKappa (h2 rfl)

private lemma k5OptK_comp (b₁ b₂ : Bool) {x : P9Pt} (h2 : b₁ = true → x 2 ≠ 0) :
    k5OptK b₂ (k5OptK b₁ x) = k5OptK (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂
  · rfl
  · rfl
  · rfl
  · exact k5FlipKappa_inv (h2 rfl)

private lemma k5OptP_comp (b₁ b₂ : Bool) {x : P9Pt} (h4 : b₁ = true → x 4 ≠ 0) :
    k5OptP b₂ (k5OptP b₁ x) = k5OptP (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂
  · rfl
  · rfl
  · rfl
  · exact k5FlipPi_inv (h4 rfl)

private lemma bool_xor_bne (a b c : Bool) : xor (a != b) (b != c) = (a != c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma k5FlipKappa_diffAt {x : P9Pt} (h2 : x 2 ≠ 0) :
    DifferentiableAt ℂ k5FlipKappa x := by
  have h0 : DifferentiableAt ℂ (fun u : P9Pt => u 0) x := (differentiableAt_pi.mp differentiableAt_id) 0
  have h1 : DifferentiableAt ℂ (fun u : P9Pt => u 1) x := (differentiableAt_pi.mp differentiableAt_id) 1
  have h2d : DifferentiableAt ℂ (fun u : P9Pt => u 2) x := (differentiableAt_pi.mp differentiableAt_id) 2
  have h3 : DifferentiableAt ℂ (fun u : P9Pt => u 3) x := (differentiableAt_pi.mp differentiableAt_id) 3
  have h4 : DifferentiableAt ℂ (fun u : P9Pt => u 4) x := (differentiableAt_pi.mp differentiableAt_id) 4
  have h2i : DifferentiableAt ℂ (fun u : P9Pt => (u 2)⁻¹) x := h2d.inv h2
  have h3d : DifferentiableAt ℂ (fun u : P9Pt => u 3 / u 2) x := differentiableAt_fun_div h3 h2d h2
  exact differentiableAt_vec5 h1 h0 h2i h3d h4

private lemma k5FlipPi_diffAt {x : P9Pt} (h4 : x 4 ≠ 0) :
    DifferentiableAt ℂ k5FlipPi x := by
  have h0 : DifferentiableAt ℂ (fun u : P9Pt => u 0) x := (differentiableAt_pi.mp differentiableAt_id) 0
  have h1 : DifferentiableAt ℂ (fun u : P9Pt => u 1) x := (differentiableAt_pi.mp differentiableAt_id) 1
  have h2 : DifferentiableAt ℂ (fun u : P9Pt => u 2) x := (differentiableAt_pi.mp differentiableAt_id) 2
  have h3 : DifferentiableAt ℂ (fun u : P9Pt => u 3) x := (differentiableAt_pi.mp differentiableAt_id) 3
  have h4d : DifferentiableAt ℂ (fun u : P9Pt => u 4) x := (differentiableAt_pi.mp differentiableAt_id) 4
  have h0q : DifferentiableAt ℂ (fun u : P9Pt => u 0 / u 4) x := differentiableAt_fun_div h0 h4d h4
  have h1q : DifferentiableAt ℂ (fun u : P9Pt => u 1 / u 4) x := differentiableAt_fun_div h1 h4d h4
  have h4i : DifferentiableAt ℂ (fun u : P9Pt => (u 4)⁻¹) x := h4d.inv h4
  exact differentiableAt_vec5 h0q h1q h2
    (((h0.add (h2.mul h1)).add (h4d.mul h3)).neg) h4i

private lemma flatRay_isHoloAtlas :
    IsHoloAtlas 5 flatRayU k5Overlap k5Transition := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact isOpen_univ
  · intro c c'
    refine ⟨?_, subset_univ _⟩
    have h1 : IsOpen {x : P9Pt | c.1 ≠ c'.1 → x 4 ≠ 0} := by
      by_cases h : c.1 ≠ c'.1
      · have heq : {x : P9Pt | c.1 ≠ c'.1 → x 4 ≠ 0} = (fun x : P9Pt => x 4) ⁻¹' ({0}ᶜ : Set ℂ) := by
          ext x; simp [h]
        rw [heq]
        exact isClosed_singleton.isOpen_compl.preimage (continuous_apply 4)
      · have heq : {x : P9Pt | c.1 ≠ c'.1 → x 4 ≠ 0} = Set.univ := by ext x; simp [h]
        rw [heq]; exact isOpen_univ
    have h2 : IsOpen {x : P9Pt | c.2 ≠ c'.2 → x 2 ≠ 0} := by
      by_cases h : c.2 ≠ c'.2
      · have heq : {x : P9Pt | c.2 ≠ c'.2 → x 2 ≠ 0} = (fun x : P9Pt => x 2) ⁻¹' ({0}ᶜ : Set ℂ) := by
          ext x; simp [h]
        rw [heq]
        exact isClosed_singleton.isOpen_compl.preimage (continuous_apply 2)
      · have heq : {x : P9Pt | c.2 ≠ c'.2 → x 2 ≠ 0} = Set.univ := by ext x; simp [h]
        rw [heq]; exact isOpen_univ
    exact h1.inter h2
  · intro c
    refine ⟨by ext x; simp [k5Overlap, flatRayU], fun x _ => ?_⟩
    simp [k5Transition]
  · intro c c' x hx
    have hk : DifferentiableAt ℂ (k5OptK (c.2 != c'.2)) x := by
      unfold k5OptK
      split_ifs with h
      · exact k5FlipKappa_diffAt (hx.2 (by simpa using h))
      · exact differentiableAt_id
    have hp : DifferentiableAt ℂ (k5OptP (c.1 != c'.1)) (k5OptK (c.2 != c'.2) x) := by
      unfold k5OptP
      split_ifs with h
      · refine k5FlipPi_diffAt ?_
        rw [k5OptK_coord4]
        exact hx.1 (by simpa using h)
      · exact differentiableAt_id
    have hcomp : DifferentiableAt ℂ (fun u => k5OptP (c.1 != c'.1) (k5OptK (c.2 != c'.2) u)) x :=
      (hp.hasFDerivAt.comp x hk.hasFDerivAt).differentiableAt
    have heq : k5Transition c c' = fun u => k5OptP (c.1 != c'.1) (k5OptK (c.2 != c'.2) u) :=
      funext (k5Transition_eq_opt c c')
    rw [heq]
    exact hcomp.differentiableWithinAt
  · intro c c' x hx
    rw [k5Transition_eq_opt]
    refine ⟨fun hp => ?_, fun hk => ?_⟩
    · have hp' : c.1 ≠ c'.1 := Ne.symm hp
      rw [k5OptP_coord4, k5OptK_coord4]
      simp [hp', inv_ne_zero (hx.1 hp')]
    · have hk' : c.2 ≠ c'.2 := Ne.symm hk
      rw [k5OptP_coord2, k5OptK_coord2]
      simp [hk', inv_ne_zero (hx.2 hk')]
  · intro c c' x hx
    rw [k5Transition_eq_opt, k5Transition_eq_opt]
    have h2 : (c.2 != c'.2) = true → x 2 ≠ 0 := fun h => hx.2 (by simpa using h)
    have h4 : (c.1 != c'.1) = true → x 4 ≠ 0 := fun h => hx.1 (by simpa using h)
    have h2' : (c'.2 != c.2) = true → (k5OptK (c.2 != c'.2) x) 2 ≠ 0 := by
      intro h; rw [k5OptK_coord2]
      have hne : c.2 ≠ c'.2 := Ne.symm (by simpa using h)
      simp [hne, inv_ne_zero (hx.2 hne)]
    rw [← k5OptP_comm_k5OptK (c.1 != c'.1) (c'.2 != c.2) h2',
      k5OptK_comp (c.2 != c'.2) (c'.2 != c.2) h2,
      k5OptP_comp (c.1 != c'.1) (c'.1 != c.1) (by rw [k5OptK_coord4]; exact h4),
      bool_xor_bne, bool_xor_bne]
    simp [k5OptK, k5OptP]
  · intro c₁ c₂ c₃ x hx12 hx23
    rw [k5Transition_eq_opt] at hx23 ⊢
    have h4_12 : (c₁.1 != c₂.1) = true → x 4 ≠ 0 := fun h => hx12.1 (by simpa using h)
    have h2_12 : (c₁.2 != c₂.2) = true → x 2 ≠ 0 := fun h => hx12.2 (by simpa using h)
    have h4_23 : c₂.1 ≠ c₃.1 → x 4 ≠ 0 := by
      intro hne
      have h := hx23.1 hne
      rw [k5OptP_coord4, k5OptK_coord4] at h
      split_ifs at h with h12
      · intro h0; exact h (by rw [h0, inv_zero])
      · exact h
    have h2_23 : c₂.2 ≠ c₃.2 → x 2 ≠ 0 := by
      intro hne
      have h := hx23.2 hne
      rw [k5OptP_coord2, k5OptK_coord2] at h
      split_ifs at h with h12
      · intro h0; exact h (by rw [h0, inv_zero])
      · exact h
    have h13 : x ∈ k5Overlap c₁ c₃ := by
      refine ⟨fun hp => ?_, fun hk => ?_⟩
      · by_cases h12 : c₁.1 = c₂.1
        · exact h4_23 (by rwa [← h12])
        · exact hx12.1 h12
      · by_cases h12 : c₁.2 = c₂.2
        · exact h2_23 (by rwa [← h12])
        · exact hx12.2 h12
    refine ⟨h13, ?_⟩
    rw [k5Transition_eq_opt, k5Transition_eq_opt]
    have h2_comm : (c₂.2 != c₃.2) = true → (k5OptK (c₁.2 != c₂.2) x) 2 ≠ 0 := by
      intro h
      have hne : c₂.2 ≠ c₃.2 := by simpa using h
      rw [k5OptK_coord2]
      split_ifs with h12
      · exact inv_ne_zero (h2_23 hne)
      · exact h2_23 hne
    rw [← k5OptP_comm_k5OptK (c₁.1 != c₂.1) (c₂.2 != c₃.2) h2_comm,
      k5OptK_comp (c₁.2 != c₂.2) (c₂.2 != c₃.2) h2_12,
      k5OptP_comp (c₁.1 != c₂.1) (c₂.1 != c₃.1) (by rw [k5OptK_coord4]; exact h4_12),
      bool_xor_bne, bool_xor_bne]
  · intro c c' x _ y _ ⟨s, hsO, hs_x, hφs_y⟩
    have hxO : x ∈ k5Overlap c c' := by
      refine ⟨fun hp => ?_, fun hk => ?_⟩
      · have h1 : Tendsto (fun m => s m 4) atTop (𝓝 (x 4)) :=
          (continuous_apply 4).continuousAt.tendsto.comp hs_x
        have h2 : Tendsto (fun m => (s m 4)⁻¹) atTop (𝓝 (y 4)) :=
          ((continuous_apply 4).continuousAt.tendsto.comp hφs_y).congr fun m => by
            rw [Function.comp_apply, k5Transition_eq_opt, k5OptP_coord4, k5OptK_coord4]; simp [hp]
        have hprod := h1.mul h2
        have hone : (fun m => s m 4 * (s m 4)⁻¹) = fun _ => (1 : ℂ) :=
          funext fun m => mul_inv_cancel₀ ((hsO m).1 hp)
        rw [hone] at hprod
        exact left_ne_zero_of_mul (by rw [tendsto_nhds_unique hprod tendsto_const_nhds]; exact one_ne_zero)
      · have h1 : Tendsto (fun m => s m 2) atTop (𝓝 (x 2)) :=
          (continuous_apply 2).continuousAt.tendsto.comp hs_x
        have h2 : Tendsto (fun m => (s m 2)⁻¹) atTop (𝓝 (y 2)) :=
          ((continuous_apply 2).continuousAt.tendsto.comp hφs_y).congr fun m => by
            rw [Function.comp_apply, k5Transition_eq_opt, k5OptP_coord2, k5OptK_coord2]; simp [hk]
        have hprod := h1.mul h2
        have hone : (fun m => s m 2 * (s m 2)⁻¹) = fun _ => (1 : ℂ) :=
          funext fun m => mul_inv_cancel₀ ((hsO m).2 hk)
        rw [hone] at hprod
        exact left_ne_zero_of_mul (by rw [tendsto_nhds_unique hprod tendsto_const_nhds]; exact one_ne_zero)
    refine ⟨hxO, ?_⟩
    have hcont : ContinuousAt (k5Transition c c') x := by
      have hk : ContinuousAt (k5OptK (c.2 != c'.2)) x := by
        unfold k5OptK; split_ifs with h
        · exact (k5FlipKappa_diffAt (hxO.2 (by simpa using h))).continuousAt
        · exact continuousAt_id
      have hp : ContinuousAt (k5OptP (c.1 != c'.1)) (k5OptK (c.2 != c'.2) x) := by
        unfold k5OptP; split_ifs with h
        · refine (k5FlipPi_diffAt ?_).continuousAt
          rw [k5OptK_coord4]; exact hxO.1 (by simpa using h)
        · exact continuousAt_id
      have heq : k5Transition c c' = fun u => k5OptP (c.1 != c'.1) (k5OptK (c.2 != c'.2) u) :=
        funext (k5Transition_eq_opt c c')
      rw [heq]; exact hp.comp hk
    exact tendsto_nhds_unique (hcont.tendsto.comp hs_x) hφs_y

private lemma k5AlphaCLM_hasFDerivAt (x : P9Pt) :
    HasFDerivAt k5AlphaCLM
      ((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).smulRight (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
        (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).smulRight (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ))
      x := by
  set p0 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  set p1 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  set p2 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj 2
  set p3 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj 3
  set p4 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj 4
  have hp2 : HasFDerivAt (fun u : P9Pt => u 2) p2 x := p2.hasFDerivAt
  have hp3 : HasFDerivAt (fun u : P9Pt => u 3) p3 x := p3.hasFDerivAt
  have h1 := ((hasFDerivAt_const p0 x).add (hp2.smul_const p1)).add (hp3.smul_const p4)
  change HasFDerivAt k5AlphaCLM (p2.smulRight p1 + p3.smulRight p4) x
  convert h1 using 1
  · funext u; ext v; simp [k5AlphaCLM, p0, p1, p4]
  · simp

private lemma k5AlphaCLM_apply (x v : P9Pt) :
    k5AlphaCLM x v = v 0 + x 2 * v 1 + x 3 * v 4 := by
  simp [k5AlphaCLM]

private lemma k5FlipKappa_alpha {x : P9Pt} (h2 : x 2 ≠ 0) (v : P9Pt) :
    k5AlphaCLM (k5FlipKappa x) (fderiv ℂ k5FlipKappa x v) = (x 2)⁻¹ * k5AlphaCLM x v := by
  have hd := k5FlipKappa_diffAt h2
  have hc : ∀ b : Fin 5, fderiv ℂ (fun u => k5FlipKappa u b) x v = fderiv ℂ k5FlipKappa x v b :=
    fun b => by
      have h1 := (ContinuousLinearMap.proj b : P9Pt →L[ℂ] ℂ).hasFDerivAt.comp x hd.hasFDerivAt
      change fderiv ℂ ((ContinuousLinearMap.proj b : P9Pt →L[ℂ] ℂ) ∘ k5FlipKappa) x v = _
      rw [h1.fderiv]; rfl
  have h0 : fderiv ℂ k5FlipKappa x v 0 = v 1 := by
    rw [← hc 0]
    have heq : (fun u : P9Pt => k5FlipKappa u 0) = (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) := rfl
    rw [heq, (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ).hasFDerivAt.fderiv]; rfl
  have h1 : fderiv ℂ k5FlipKappa x v 1 = v 0 := by
    rw [← hc 1]
    have heq : (fun u : P9Pt => k5FlipKappa u 1) = (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) := rfl
    rw [heq, (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ).hasFDerivAt.fderiv]; rfl
  have h4 : fderiv ℂ k5FlipKappa x v 4 = v 4 := by
    rw [← hc 4]
    have heq : (fun u : P9Pt => k5FlipKappa u 4) = (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ) := rfl
    rw [heq, (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ).hasFDerivAt.fderiv]; rfl
  rw [k5AlphaCLM_apply, k5AlphaCLM_apply, h0, h1, h4]
  change v 1 + (x 2)⁻¹ * v 0 + (x 3 / x 2) * v 4 = (x 2)⁻¹ * (v 0 + x 2 * v 1 + x 3 * v 4)
  field_simp [h2]; ring

private lemma k5FlipPi_alpha {x : P9Pt} (h4 : x 4 ≠ 0) (v : P9Pt) :
    k5AlphaCLM (k5FlipPi x) (fderiv ℂ k5FlipPi x v) = (x 4)⁻¹ * k5AlphaCLM x v := by
  have hd := k5FlipPi_diffAt h4
  have hc : ∀ b : Fin 5, fderiv ℂ (fun u => k5FlipPi u b) x v = fderiv ℂ k5FlipPi x v b :=
    fun b => by
      have h1 := (ContinuousLinearMap.proj b : P9Pt →L[ℂ] ℂ).hasFDerivAt.comp x hd.hasFDerivAt
      change fderiv ℂ ((ContinuousLinearMap.proj b : P9Pt →L[ℂ] ℂ) ∘ k5FlipPi) x v = _
      rw [h1.fderiv]; rfl
  have hp0 : HasFDerivAt (fun u : P9Pt => u 0) (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) x :=
    (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ).hasFDerivAt
  have hp1 : HasFDerivAt (fun u : P9Pt => u 1) (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) x :=
    (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ).hasFDerivAt
  have hp4 : HasFDerivAt (fun u : P9Pt => u 4) (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ) x :=
    (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ).hasFDerivAt
  have h0 : fderiv ℂ k5FlipPi x v 0 = (v 0 * x 4 - x 0 * v 4) / (x 4) ^ 2 := by
    rw [← hc 0]
    have heq : (fun u : P9Pt => k5FlipPi u 0) = fun u => u 0 / u 4 := by funext u; rfl
    rw [heq]
    exact fderiv_fun_div_apply hp0 hp4 h4 v
  have h1 : fderiv ℂ k5FlipPi x v 1 = (v 1 * x 4 - x 1 * v 4) / (x 4) ^ 2 := by
    rw [← hc 1]
    have heq : (fun u : P9Pt => k5FlipPi u 1) = fun u => u 1 / u 4 := by funext u; rfl
    rw [heq]
    exact fderiv_fun_div_apply hp1 hp4 h4 v
  have h4' : fderiv ℂ k5FlipPi x v 4 = -(v 4) / (x 4) ^ 2 := by
    rw [← hc 4]
    have heq : (fun u : P9Pt => k5FlipPi u 4) = fun u => (u 4)⁻¹ := by funext u; rfl
    rw [heq]
    exact fderiv_fun_inv_apply hp4 h4 v
  rw [k5AlphaCLM_apply, k5AlphaCLM_apply, h0, h1, h4']
  change (v 0 * x 4 - x 0 * v 4) / x 4 ^ 2 + x 2 * ((v 1 * x 4 - x 1 * v 4) / x 4 ^ 2) +
      (-(x 0 + x 2 * x 1 + x 4 * x 3)) * (-(v 4) / x 4 ^ 2) =
    (x 4)⁻¹ * (v 0 + x 2 * v 1 + x 3 * v 4)
  field_simp [h4]; ring

private lemma flatRay_isHoloContact :
    IsHoloContact flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM) k5Multiplier := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro c c' x hx
    unfold k5Multiplier
    have h1 : DifferentiableAt ℂ (fun u : P9Pt => if c.1 = c'.1 then (1 : ℂ) else (u 4)⁻¹) x := by
      split_ifs with h
      · exact differentiableAt_const 1
      · exact ((differentiableAt_pi.mp differentiableAt_id) 4).inv (hx.1 h)
    have h2 : DifferentiableAt ℂ (fun u : P9Pt => if c.2 = c'.2 then (1 : ℂ) else (u 2)⁻¹) x := by
      split_ifs with h
      · exact differentiableAt_const 1
      · exact ((differentiableAt_pi.mp differentiableAt_id) 2).inv (hx.2 h)
    exact (h1.mul h2).differentiableWithinAt
  · intro c x _; simp [k5Multiplier]
  · intro c₁ c₂ c₃ x hx12 hx23
    rw [k5Transition_eq_opt] at hx23 ⊢
    simp only [k5Multiplier, k5OptP_coord4, k5OptK_coord4, k5OptP_coord2, k5OptK_coord2]
    rcases c₁ with ⟨p1, k1⟩; rcases c₂ with ⟨p2, k2⟩; rcases c₃ with ⟨p3, k3⟩
    have hP : (if p2 = p3 then (1 : ℂ) else (if (p1 != p2) = true then (x 4)⁻¹ else x 4)⁻¹) *
        (if p1 = p2 then 1 else (x 4)⁻¹) = if p1 = p3 then 1 else (x 4)⁻¹ := by
      cases p1 <;> cases p2 <;> cases p3 <;> simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
        Bool.true_eq_false, Bool.false_bne, Bool.true_bne, Bool.not_false, mul_one, one_mul, inv_inv]
      · exact mul_inv_cancel₀ (hx12.1 (by simp))
      · exact mul_inv_cancel₀ (hx12.1 (by simp))
    have hK : (if k2 = k3 then (1 : ℂ) else (if (k1 != k2) = true then (x 2)⁻¹ else x 2)⁻¹) *
        (if k1 = k2 then 1 else (x 2)⁻¹) = if k1 = k3 then 1 else (x 2)⁻¹ := by
      cases k1 <;> cases k2 <;> cases k3 <;> simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
        Bool.true_eq_false, Bool.false_bne, Bool.true_bne, Bool.not_false, mul_one, one_mul, inv_inv]
      · exact mul_inv_cancel₀ (hx12.2 (by simp))
      · exact mul_inv_cancel₀ (hx12.2 (by simp))
    calc
      ((if p2 = p3 then 1 else (if (p1 != p2) = true then (x 4)⁻¹ else x 4)⁻¹) *
          (if k2 = k3 then 1 else (if (k1 != k2) = true then (x 2)⁻¹ else x 2)⁻¹)) *
        ((if p1 = p2 then 1 else (x 4)⁻¹) * (if k1 = k2 then 1 else (x 2)⁻¹))
          = ((if p2 = p3 then 1 else (if (p1 != p2) = true then (x 4)⁻¹ else x 4)⁻¹) *
              (if p1 = p2 then 1 else (x 4)⁻¹)) *
            ((if k2 = k3 then 1 else (if (k1 != k2) = true then (x 2)⁻¹ else x 2)⁻¹) *
              (if k1 = k2 then 1 else (x 2)⁻¹)) := by ring
      _ = (if p1 = p3 then 1 else (x 4)⁻¹) * (if k1 = k3 then 1 else (x 2)⁻¹) := by rw [hP, hK]
  · intro c x _; exact (k5AlphaCLM_hasFDerivAt x).differentiableAt.differentiableWithinAt
  · intro c x _ h0
    have h := congrArg (fun L : P9Pt →L[ℂ] ℂ => L ![1, 0, 0, 0, 0]) h0
    simp [k5AlphaCLM_apply] at h
  · intro c x _ v hv hker
    have hfd : ∀ w, formDeriv k5AlphaCLM x v w = (v 2 * w 1 - w 2 * v 1) + (v 3 * w 4 - w 3 * v 4) := by
      intro w
      unfold formDeriv
      rw [(k5AlphaCLM_hasFDerivAt x).fderiv]
      simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, _root_.smul_apply, smul_eq_mul]
      ring
    have hv1 : v 1 = 0 := by
      have h := hker ![0, 0, 1, 0, 0] (by simp [k5AlphaCLM_apply])
      rw [hfd] at h; simpa using h
    have hv4 : v 4 = 0 := by
      have h := hker ![0, 0, 0, 1, 0] (by simp [k5AlphaCLM_apply])
      rw [hfd] at h; simpa using h
    have hv2 : v 2 = 0 := by
      have h := hker ![-x 2, 1, 0, 0, 0] (by simp [k5AlphaCLM_apply])
      rw [hfd] at h; simpa using h
    have hv3 : v 3 = 0 := by
      have h := hker ![-x 3, 0, 0, 0, 1] (by simp [k5AlphaCLM_apply])
      rw [hfd] at h; simpa using h
    have hv0 : v 0 = 0 := by
      rw [k5AlphaCLM_apply, hv1, hv4] at hv; simpa using hv
    ext i; fin_cases i <;> assumption
  · intro c c' x hx v
    have heq : k5Transition c c' = k5OptP (c.1 != c'.1) ∘ k5OptK (c.2 != c'.2) :=
      funext (k5Transition_eq_opt c c')
    have hk_diff : DifferentiableAt ℂ (k5OptK (c.2 != c'.2)) x := by
      unfold k5OptK; split_ifs with h
      · exact k5FlipKappa_diffAt (hx.2 (by simpa using h))
      · exact differentiableAt_id
    have hp_diff : DifferentiableAt ℂ (k5OptP (c.1 != c'.1)) (k5OptK (c.2 != c'.2) x) := by
      unfold k5OptP; split_ifs with h
      · refine k5FlipPi_diffAt ?_; rw [k5OptK_coord4]; exact hx.1 (by simpa using h)
      · exact differentiableAt_id
    rw [heq, (hp_diff.hasFDerivAt.comp x hk_diff.hasFDerivAt).fderiv]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, k5Multiplier]
    have hP : k5AlphaCLM (k5OptP (c.1 != c'.1) (k5OptK (c.2 != c'.2) x))
        (fderiv ℂ (k5OptP (c.1 != c'.1)) (k5OptK (c.2 != c'.2) x)
          (fderiv ℂ (k5OptK (c.2 != c'.2)) x v)) =
        (if c.1 = c'.1 then 1 else (x 4)⁻¹) *
          k5AlphaCLM (k5OptK (c.2 != c'.2) x) (fderiv ℂ (k5OptK (c.2 != c'.2)) x v) := by
      by_cases h : c.1 = c'.1
      · have hid : k5OptP (c.1 != c'.1) = id := by ext u; simp [h, k5OptP]
        rw [hid, fderiv_id]; simp [h]
      · have hflip : k5OptP (c.1 != c'.1) = k5FlipPi := by ext u; simp [h, k5OptP]
        rw [hflip]
        simp only [h, ↓reduceIte]
        rw [k5FlipPi_alpha (by rw [k5OptK_coord4]; exact hx.1 h), k5OptK_coord4]
    have hK : k5AlphaCLM (k5OptK (c.2 != c'.2) x) (fderiv ℂ (k5OptK (c.2 != c'.2)) x v) =
        (if c.2 = c'.2 then 1 else (x 2)⁻¹) * k5AlphaCLM x v := by
      by_cases h : c.2 = c'.2
      · have hid : k5OptK (c.2 != c'.2) = id := by ext u; simp [h, k5OptK]
        rw [hid, fderiv_id]; simp [h]
      · have hflip : k5OptK (c.2 != c'.2) = k5FlipKappa := by ext u; simp [h, k5OptK]
        rw [hflip]
        simp only [h, ↓reduceIte]
        exact k5FlipKappa_alpha (hx.2 h) v
    rw [hP, hK, mul_assoc]

/-! ### Part 4: Alpha-submersions `ρ₊`, `ρ₋`, covector transport on `Z₀`, and flat chiral comparisons -/

private lemma isAlphaSubmersion_of_own_chart {ι κ : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)}
    (hA3 : IsHoloAtlas 3 U3 O3 φ3)
    (hV : ∀ i, IsOpen (V i) ∧ V i ⊆ U i)
    (hρU3 : ∀ i, ∀ y ∈ V i, (ρ (i, y)).2 ∈ U3 (ρ (i, y)).1)
    (hρMap : IsAtlasMapOn O φ O3 φ3 V ρ)
    (hSurj0 : ∀ i, ∀ y ∈ V i,
      Function.Surjective (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) (ρ (i, y)).1) y))
    (hKer0 : ∀ i, ∀ y ∈ V i,
      ∀ v, fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) (ρ (i, y)).1) y v = 0 → α i y v = 0) :
    IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ := by
  refine ⟨hV, hρU3, hρMap, ?_, ?_⟩
  · intro i y j hy hj
    set j₀ := (ρ (i, y)).1
    have hj₀ : AtlasInChart O3 (ρ (i, y)) j₀ := by
      change (ρ (i, y)).2 ∈ O3 j₀ j₀; rw [(hA3.2.2.1 j₀).1]; exact hρU3 i y hy
    have hhol₀ := (isAtlasHolAt_of_atlasInChart hA3 (hρMap.2 (i, y) hy).choose_spec hj₀).1
    have ⟨_, hev⟩ := isAtlasHolAt_of_atlasInChart hA3 hhol₀ hj
    have hy3 : atlasCoord φ3 (ρ (i, y)) j₀ ∈ O3 j₀ j := by
      change φ3 j₀ j₀ (ρ (i, y)).2 ∈ O3 j₀ j
      rw [(hA3.2.2.1 j₀).2 (ρ (i, y)).2 (hρU3 i y hy)]; exact hj
    have hDφ := (hA3.2.2.2.1 j₀ j).differentiableAt ((hA3.2.1 j₀ j).1.mem_nhds hy3)
    have hcomp : fderiv ℂ (fun y' => φ3 j₀ j (atlasCoord φ3 (ρ (i, y')) j₀)) y =
        (fderiv ℂ (φ3 j₀ j) (atlasCoord φ3 (ρ (i, y)) j₀)).comp
          (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₀) y) :=
      (hDφ.hasFDerivAt.comp y hhol₀.2.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, hcomp]
    intro w
    have ⟨v, hv⟩ := hSurj0 i y hy (fderiv ℂ (φ3 j j₀) (φ3 j₀ j (atlasCoord φ3 (ρ (i, y)) j₀)) w)
    refine ⟨v, ?_⟩
    rw [ContinuousLinearMap.comp_apply]
    change fderiv ℂ (φ3 j₀ j) (atlasCoord φ3 (ρ (i, y)) j₀)
      (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) (ρ (i, y)).1) y v) = w
    rw [hv]
    have hmaps := hA3.2.2.2.2.1 j₀ j hy3
    have hinv := fderiv_transition_inv hA3 hmaps w
    rwa [hA3.2.2.2.2.2.1 j₀ j _ hy3] at hinv
  · intro i y j hy hj v hv
    set j₀ := (ρ (i, y)).1
    have hj₀ : AtlasInChart O3 (ρ (i, y)) j₀ := by
      change (ρ (i, y)).2 ∈ O3 j₀ j₀; rw [(hA3.2.2.1 j₀).1]; exact hρU3 i y hy
    have hhol₀ := (isAtlasHolAt_of_atlasInChart hA3 (hρMap.2 (i, y) hy).choose_spec hj₀).1
    have ⟨_, hev⟩ := isAtlasHolAt_of_atlasInChart hA3 hhol₀ hj
    have hy3 : atlasCoord φ3 (ρ (i, y)) j₀ ∈ O3 j₀ j := by
      change φ3 j₀ j₀ (ρ (i, y)).2 ∈ O3 j₀ j
      rw [(hA3.2.2.1 j₀).2 (ρ (i, y)).2 (hρU3 i y hy)]; exact hj
    have hDφ := (hA3.2.2.2.1 j₀ j).differentiableAt ((hA3.2.1 j₀ j).1.mem_nhds hy3)
    have hcomp : fderiv ℂ (fun y' => φ3 j₀ j (atlasCoord φ3 (ρ (i, y')) j₀)) y =
        (fderiv ℂ (φ3 j₀ j) (atlasCoord φ3 (ρ (i, y)) j₀)).comp
          (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₀) y) :=
      (hDφ.hasFDerivAt.comp y hhol₀.2.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, hcomp] at hv
    simp only [ContinuousLinearMap.comp_apply] at hv
    have hv0 : fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j₀) y v = 0 := by
      have h1 := congrArg (fderiv ℂ (φ3 j j₀) (φ3 j₀ j (atlasCoord φ3 (ρ (i, y)) j₀))) hv
      rw [fderiv_transition_inv hA3 hy3, map_zero] at h1
      exact h1
    exact hKer0 i y hy v hv0

private lemma flatAlphaSubmersionPlus_fderiv (c : K5Chart) (x v : P9Pt) :
    fderiv ℂ (fun y' => atlasCoord flatTwistorPhi (flatAlphaSubmersionPlus (c, y')) c.1) x v =
      match c.2 with | false => ![v 0, v 1, v 4] | true => ![v 1, v 0, v 4] := by
  have heq : (fun y' => atlasCoord flatTwistorPhi (flatAlphaSubmersionPlus (c, y')) c.1) =
      match c.2 with
      | false => (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
          ContinuousLinearMap.proj 4] : P9Pt →L[ℂ] (Fin 3 → ℂ))
      | true  => (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0,
          ContinuousLinearMap.proj 4] : P9Pt →L[ℂ] (Fin 3 → ℂ)) := by
    rcases c with ⟨b, k⟩; cases k <;> funext y' <;> ext a <;>
      fin_cases a <;> simp [atlasCoord, flatAlphaSubmersionPlus, flatTwistorPhi]
  rcases c with ⟨b, k⟩
  cases k <;> simp only [heq, ContinuousLinearMap.fderiv] <;> ext a <;> fin_cases a <;> rfl

private lemma flatAlphaSubmersionPlus_isSubmersion :
    IsAlphaSubmersion flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM)
      flatTwistorU flatTwistorO flatTwistorPhi flatRayU flatAlphaSubmersionPlus := by
  refine isAlphaSubmersion_of_own_chart flatTwistor_isHoloAtlas (fun _ => ⟨isOpen_univ, Subset.rfl⟩)
    (fun _ _ _ => trivial) ⟨?_, ?_⟩ ?_ ?_
  · rintro ⟨⟨p1, k1⟩, x1⟩ ⟨⟨p2, k2⟩, x2⟩ _ _ ⟨hxO, htr⟩
    dsimp only at hxO htr
    rw [← htr]
    by_cases hp : p1 = p2 <;> by_cases hk : k1 = k2
    · subst hp; subst hk
      cases p1 <;> cases k1 <;>
        simp [AtlasSame, flatAlphaSubmersionPlus, flatTwistorO, flatTwistorPhi, k5Transition]
    · subst hp
      cases p1 <;> cases k1 <;> cases k2 <;>
        first
        | exact absurd rfl hk
        | simp [AtlasSame, flatAlphaSubmersionPlus, flatTwistorO, flatTwistorPhi, k5Transition, k5FlipKappa]
    · subst hk
      have h4 := hxO.1 hp
      cases p1 <;> cases p2 <;> cases k1 <;>
        first
        | exact absurd rfl hp
        | simp [AtlasSame, flatAlphaSubmersionPlus, flatTwistorO, flatTwistorPhi, k5Transition, k5FlipPi, h4]
    · have h4 := hxO.1 hp
      cases p1 <;> cases p2 <;> cases k1 <;> cases k2 <;>
        first
        | exact absurd rfl hp
        | exact absurd rfl hk
        | simp [AtlasSame, flatAlphaSubmersionPlus, flatTwistorO, flatTwistorPhi, k5Transition,
            k5FlipKappa, k5FlipPi, h4]
  · rintro ⟨⟨b, k⟩, x⟩ _
    refine ⟨b, Eventually.of_forall fun _ => by cases k <;> simp [AtlasInChart, flatAlphaSubmersionPlus, flatTwistorO], ?_⟩
    have heq : (fun y' => atlasCoord flatTwistorPhi (flatAlphaSubmersionPlus ((b, k), y')) b) =
        match k with
        | false => (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
            ContinuousLinearMap.proj 4] : P9Pt →L[ℂ] (Fin 3 → ℂ))
        | true  => (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0,
            ContinuousLinearMap.proj 4] : P9Pt →L[ℂ] (Fin 3 → ℂ)) := by
      cases k <;> funext y' <;> ext a <;>
        fin_cases a <;> simp [atlasCoord, flatAlphaSubmersionPlus, flatTwistorPhi]
    cases k <;> simp only [heq] <;> exact ContinuousLinearMap.differentiableAt _
  · rintro ⟨b, k⟩ x _ u
    have hch : (flatAlphaSubmersionPlus ((b, k), x)).1 = b := by cases k <;> rfl
    rw [hch]
    cases k
    · refine ⟨![u 0, u 1, 0, 0, u 2], ?_⟩
      rw [flatAlphaSubmersionPlus_fderiv]; ext a; fin_cases a <;> rfl
    · refine ⟨![u 1, u 0, 0, 0, u 2], ?_⟩
      rw [flatAlphaSubmersionPlus_fderiv]; ext a; fin_cases a <;> rfl
  · rintro ⟨b, k⟩ x _ v hv
    have hch : (flatAlphaSubmersionPlus ((b, k), x)).1 = b := by cases k <;> rfl
    rw [hch, flatAlphaSubmersionPlus_fderiv] at hv
    cases k
    · have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
      simp at h0 h1 h2; simp [k5AlphaCLM_apply, h0, h1, h2]
    · have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
      simp at h0 h1 h2; simp [k5AlphaCLM_apply, h0, h1, h2]

private def flatNegE (x : P9Pt) : ℂ := -(x 0 + x 2 * x 1 + x 4 * x 3)

private lemma flatNegE_hasFDerivAt (x : P9Pt) :
    HasFDerivAt flatNegE
      (-( (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) +
          x 2 • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
          x 1 • (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) +
          x 4 • (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ) +
          x 3 • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ) )) x := by
  have hp : ∀ k : Fin 5, HasFDerivAt (fun u : P9Pt => u k) (ContinuousLinearMap.proj k : P9Pt →L[ℂ] ℂ) x :=
    fun k => (ContinuousLinearMap.proj k : P9Pt →L[ℂ] ℂ).hasFDerivAt
  have h1 := ((hp 0).add ((hp 2).mul (hp 1))).add ((hp 4).mul (hp 3))
  have h2 := h1.neg
  have hfun : -((fun u : P9Pt => u 0) + (fun u : P9Pt => u 2) * (fun u : P9Pt => u 1) +
      (fun u : P9Pt => u 4) * (fun u : P9Pt => u 3)) = flatNegE := by
    funext u; simp [flatNegE]
  rw [hfun] at h2
  convert h2 using 1
  ext v
  simp only [_root_.neg_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private lemma flatAlphaSubmersionMinus_fderiv (c : K5Chart) (x v : P9Pt) :
    fderiv ℂ (fun y' => atlasCoord flatTwistorPhi (flatAlphaSubmersionMinus (c, y')) c.2) x v =
      let de := -(v 0 + x 2 * v 1 + x 1 * v 2 + x 4 * v 3 + x 3 * v 4)
      match c.1 with | false => ![de, v 3, v 2] | true => ![v 3, de, v 2] := by
  set Le : P9Pt →L[ℂ] ℂ :=
    -( (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) +
        x 2 • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
        x 1 • (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) +
        x 4 • (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ) +
        x 3 • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ) )
  have he : HasFDerivAt (fun u : P9Pt => -(u 0 + u 2 * u 1 + u 4 * u 3)) Le x :=
    flatNegE_hasFDerivAt x
  have h3 : HasFDerivAt (fun u : P9Pt => u 3) (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ) x :=
    (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).hasFDerivAt
  have h2 : HasFDerivAt (fun u : P9Pt => u 2) (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) x :=
    (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).hasFDerivAt
  rcases c with ⟨p, a⟩
  cases p
  · have hF : HasFDerivAt (fun y' => atlasCoord flatTwistorPhi (flatAlphaSubmersionMinus ((false, a), y')) a)
        (ContinuousLinearMap.pi ![Le, ContinuousLinearMap.proj 3, ContinuousLinearMap.proj 2]) x := by
      rw [hasFDerivAt_pi]
      intro m
      fin_cases m
      · simpa [atlasCoord, flatAlphaSubmersionMinus, flatTwistorPhi] using he
      · simpa [atlasCoord, flatAlphaSubmersionMinus, flatTwistorPhi] using h3
      · simpa [atlasCoord, flatAlphaSubmersionMinus, flatTwistorPhi] using h2
    rw [hF.fderiv]
    ext m; fin_cases m <;> simp [Le]
  · have hF : HasFDerivAt (fun y' => atlasCoord flatTwistorPhi (flatAlphaSubmersionMinus ((true, a), y')) a)
        (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 3, Le, ContinuousLinearMap.proj 2]) x := by
      rw [hasFDerivAt_pi]
      intro m
      fin_cases m
      · simpa [atlasCoord, flatAlphaSubmersionMinus, flatTwistorPhi] using h3
      · simpa [atlasCoord, flatAlphaSubmersionMinus, flatTwistorPhi] using he
      · simpa [atlasCoord, flatAlphaSubmersionMinus, flatTwistorPhi] using h2
    rw [hF.fderiv]
    ext m; fin_cases m <;> simp [Le]

private lemma flatAlphaSubmersionMinus_isSubmersion :
    IsAlphaSubmersion flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM)
      flatTwistorU flatTwistorO flatTwistorPhi flatRayU flatAlphaSubmersionMinus := by
  refine isAlphaSubmersion_of_own_chart flatTwistor_isHoloAtlas (fun _ => ⟨isOpen_univ, Subset.rfl⟩)
    (fun _ _ _ => trivial) ⟨?_, ?_⟩ ?_ ?_
  · rintro ⟨⟨p1, k1⟩, x1⟩ ⟨⟨p2, k2⟩, x2⟩ _ _ ⟨hxO, htr⟩
    dsimp only at hxO htr
    rw [← htr]
    by_cases hp : p1 = p2 <;> by_cases hk : k1 = k2
    · subst hp; subst hk
      cases p1 <;> cases k1 <;>
        simp [AtlasSame, flatAlphaSubmersionMinus, flatTwistorO, flatTwistorPhi, k5Transition]
    · subst hp
      have h2 := hxO.2 hk
      cases p1 <;> cases k1 <;> cases k2 <;>
        try exact absurd rfl hk
      all_goals
        simp [AtlasSame, flatAlphaSubmersionMinus, flatTwistorO, flatTwistorPhi, k5Transition, k5FlipKappa, h2]
        field_simp [h2]; ring
    · subst hk
      have h4 := hxO.1 hp
      cases p1 <;> cases p2 <;> cases k1 <;>
        try exact absurd rfl hp
      all_goals
        simp [AtlasSame, flatAlphaSubmersionMinus, flatTwistorO, flatTwistorPhi, k5Transition, k5FlipPi]
        field_simp [h4]; ring
    · have h4 := hxO.1 hp
      have h2 := hxO.2 hk
      cases p1 <;> cases p2 <;> cases k1 <;> cases k2 <;>
        try exact absurd rfl hp
      all_goals try exact absurd rfl hk
      all_goals
        simp [AtlasSame, flatAlphaSubmersionMinus, flatTwistorO, flatTwistorPhi, k5Transition,
          k5FlipKappa, k5FlipPi, h2]
        constructor <;> (field_simp [h2, h4]; ring)
  · rintro ⟨⟨p, a⟩, x⟩ _
    refine ⟨a, Eventually.of_forall fun _ => by cases p <;> simp [AtlasInChart, flatAlphaSubmersionMinus, flatTwistorO], ?_⟩
    have he := (flatNegE_hasFDerivAt x).differentiableAt
    have h3 : DifferentiableAt ℂ (fun u : P9Pt => u 3) x := (differentiableAt_pi.mp differentiableAt_id) 3
    have h2 : DifferentiableAt ℂ (fun u : P9Pt => u 2) x := (differentiableAt_pi.mp differentiableAt_id) 2
    cases p
    · have heq : (fun y' => atlasCoord flatTwistorPhi (flatAlphaSubmersionMinus ((false, a), y')) a) =
          fun u => ![flatNegE u, u 3, u 2] := by
        funext u; ext m; fin_cases m <;> simp [atlasCoord, flatAlphaSubmersionMinus, flatTwistorPhi, flatNegE]
      rw [heq]; exact differentiableAt_vec3 he h3 h2
    · have heq : (fun y' => atlasCoord flatTwistorPhi (flatAlphaSubmersionMinus ((true, a), y')) a) =
          fun u => ![u 3, flatNegE u, u 2] := by
        funext u; ext m; fin_cases m <;> simp [atlasCoord, flatAlphaSubmersionMinus, flatTwistorPhi, flatNegE]
      rw [heq]; exact differentiableAt_vec3 h3 he h2
  · rintro ⟨p, a⟩ x _ u
    have hch : (flatAlphaSubmersionMinus ((p, a), x)).1 = a := by cases p <;> rfl
    rw [hch]
    cases p
    · refine ⟨![-(u 0 + x 1 * u 2 + x 4 * u 1), 0, u 2, u 1, 0], ?_⟩
      rw [flatAlphaSubmersionMinus_fderiv]; ext m; (fin_cases m <;> simp); ring
    · refine ⟨![-(u 1 + x 1 * u 2 + x 4 * u 0), 0, u 2, u 0, 0], ?_⟩
      rw [flatAlphaSubmersionMinus_fderiv]; ext m; (fin_cases m <;> simp); ring
  · rintro ⟨p, a⟩ x _ v hv
    have hch : (flatAlphaSubmersionMinus ((p, a), x)).1 = a := by cases p <;> rfl
    rw [hch, flatAlphaSubmersionMinus_fderiv] at hv
    cases p
    · have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
      simp at h0 h1 h2
      rw [h1, h2] at h0
      rw [k5AlphaCLM_apply]
      have h0' : -(v 0 + x 2 * v 1 + x 3 * v 4) = 0 := by
        simpa [mul_zero, add_zero] using h0
      exact neg_eq_zero.mp h0'
    · have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
      simp at h0 h1 h2
      rw [h0, h2] at h1
      rw [k5AlphaCLM_apply]
      have h1' : -(v 0 + x 2 * v 1 + x 3 * v 4) = 0 := by
        simpa [mul_zero, add_zero] using h1
      exact neg_eq_zero.mp h1'

private lemma cotTransform_flatTwistor_ne {a b : Bool} (hab : a ≠ b) {y : Fin 3 → ℂ} (hy : y 2 ≠ 0)
    (ξ : Fin 3 → ℂ) :
    cotTransform flatTwistorPhi a b y ξ =
      ![ξ 0 * y 2, ξ 1 * y 2, -y 2 * (ξ 0 * y 0 + ξ 1 * y 1 + ξ 2 * y 2)] := by
  have hba : b ≠ a := Ne.symm hab
  set u := flatTwistorPhi a b y
  have hu : u = ![y 0 / y 2, y 1 / y 2, (y 2)⁻¹] := by simp [u, flatTwistorPhi, hab]
  have hu2 : u 2 ≠ 0 := by rw [hu]; exact inv_ne_zero hy
  have hp0 : HasFDerivAt (fun w : Fin 3 → ℂ => w 0) (ContinuousLinearMap.proj 0 : (Fin 3 → ℂ) →L[ℂ] ℂ) u :=
    (ContinuousLinearMap.proj 0 : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : Fin 3 → ℂ => w 1) (ContinuousLinearMap.proj 1 : (Fin 3 → ℂ) →L[ℂ] ℂ) u :=
    (ContinuousLinearMap.proj 1 : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt
  have hp2 : HasFDerivAt (fun w : Fin 3 → ℂ => w 2) (ContinuousLinearMap.proj 2 : (Fin 3 → ℂ) →L[ℂ] ℂ) u :=
    (ContinuousLinearMap.proj 2 : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt
  have hd0 : ∀ k : Fin 3, fderiv ℂ (fun w => flatTwistorPhi b a w 0) u (Pi.single k 1) =
      ((Pi.single k 1 : Fin 3 → ℂ) 0 * u 2 - u 0 * (Pi.single k 1 : Fin 3 → ℂ) 2) / (u 2) ^ 2 := by
    intro k
    have heq : (fun w => flatTwistorPhi b a w 0) = fun w => w 0 / w 2 := by
      funext w; simp [flatTwistorPhi, hba]
    rw [heq]
    exact fderiv_fun_div_apply hp0 hp2 hu2 (Pi.single k 1)
  have hd1 : ∀ k : Fin 3, fderiv ℂ (fun w => flatTwistorPhi b a w 1) u (Pi.single k 1) =
      ((Pi.single k 1 : Fin 3 → ℂ) 1 * u 2 - u 1 * (Pi.single k 1 : Fin 3 → ℂ) 2) / (u 2) ^ 2 := by
    intro k
    have heq : (fun w => flatTwistorPhi b a w 1) = fun w => w 1 / w 2 := by
      funext w; simp [flatTwistorPhi, hba]
    rw [heq]
    exact fderiv_fun_div_apply hp1 hp2 hu2 (Pi.single k 1)
  have hd2 : ∀ k : Fin 3, fderiv ℂ (fun w => flatTwistorPhi b a w 2) u (Pi.single k 1) =
      -((Pi.single k 1 : Fin 3 → ℂ) 2) / (u 2) ^ 2 := by
    intro k
    have heq : (fun w => flatTwistorPhi b a w 2) = fun w => (w 2)⁻¹ := by
      funext w; simp [flatTwistorPhi, hba]
    rw [heq]
    exact fderiv_fun_inv_apply hp2 hu2 (Pi.single k 1)
  ext k
  change ∑ j : Fin 3, ξ j * fderiv ℂ (fun w => flatTwistorPhi b a w j) u (Pi.single k 1) = _
  rw [Fin.sum_univ_three, hd0, hd1, hd2, hu]
  fin_cases k
  · simp [-mul_eq_mul_left_iff]; field_simp [hy]
  · simp [-mul_eq_mul_left_iff]; field_simp [hy]
  · simp [-mul_eq_mul_left_iff]; field_simp [hy]; ring

private lemma cotTransform_flatTwistor_self (a : Bool) (y ξ : Fin 3 → ℂ) :
    cotTransform flatTwistorPhi a a y ξ = ξ := by
  ext k
  have h1 : ∀ b : Fin 3, fderiv ℂ (fun w => flatTwistorPhi a a w b) (flatTwistorPhi a a y) (Pi.single k 1) =
      (Pi.single k 1 : Fin 3 → ℂ) b := by
    intro b
    have heq : (fun w : Fin 3 → ℂ => flatTwistorPhi a a w b) =
        (ContinuousLinearMap.proj b : (Fin 3 → ℂ) →L[ℂ] ℂ) := by
      funext w; simp [flatTwistorPhi]
    rw [heq, (ContinuousLinearMap.proj b : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.fderiv]
    rfl
  simp [cotTransform, h1, Pi.single_apply]

private lemma flatConormal_isConormalToCurve (x : MPt) (a b : Bool) (z : ℂ × ℂ) :
    IsConormalToCurve flatTwistorPhi (fun ζ => flatTwistorLinePlus x b ζ) z.2
      (flatConormalSkyPlus x a b z) ∧
    IsConormalToCurve flatTwistorPhi (fun ϱ => flatTwistorLineMinus x a ϱ) z.1
      (flatConormalSkyMinus x a b z) := by
  constructor
  · cases a <;> cases b <;>
      refine ⟨by ext m; fin_cases m <;> simp [flatConormalSkyPlus, flatTwistorLinePlus,
        cotBase, cotJoin, atlasCoord, flatTwistorPhi], ?_⟩ <;>
      simp [flatConormalSkyPlus, flatTwistorLinePlus, cotCovector, cotSlope, cotJoin,
        atlasCoord, flatTwistorPhi, Fin.sum_univ_three]
  · cases a <;> cases b <;>
      refine ⟨by ext m; fin_cases m <;> simp [flatConormalSkyMinus, flatTwistorLineMinus,
        cotBase, cotJoin, atlasCoord, flatTwistorPhi], ?_⟩ <;>
      simp [flatConormalSkyMinus, flatTwistorLineMinus, cotCovector, cotSlope, cotJoin,
        atlasCoord, flatTwistorPhi, Fin.sum_univ_three] <;>
      ring


private def flatInvPlus (q : (Bool × Fin 3) × (Fin 5 → ℂ)) : K5Chart × P9Pt :=
  if q.1.2 = 0 then ((q.1.1, false), ![q.2 0, q.2 1, q.2 3, q.2 4, q.2 2])
  else ((q.1.1, true), ![q.2 1, q.2 0, q.2 3, q.2 4, q.2 2])

private def flatInvMinus (q : (Bool × Fin 3) × (Fin 5 → ℂ)) : K5Chart × P9Pt :=
  if q.1.2 = 0 then ((false, q.1.1), ![-(q.2 0 + q.2 2 * q.2 4 + q.2 3 * q.2 1), q.2 4, q.2 2, q.2 1, q.2 3])
  else ((true, q.1.1), ![-(q.2 1 + q.2 2 * q.2 4 + q.2 3 * q.2 0), q.2 4, q.2 2, q.2 0, q.2 3])

private def flatCotNbhd : (Bool × Fin 3) → Set (Fin 5 → ℂ) :=
  fun jl => if jl.2 = 2 then ∅ else Set.univ

private lemma flat_chiral_comparisons (hAnn : T_8_2_proj_cotangent_annihilator_v1) :
    (∃ (V : K5Chart → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → K5Chart × (Fin 5 → ℂ))
      (μ : K5Chart → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
      IsContactSkyComparison
        flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM) k5Multiplier flatRaySky
        (projCotU flatTwistorU) (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        projCotAlpha (projCotC flatTwistorPhi) flatConormalSkyPlus
        id V V' (annihilatorMap (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionPlus) f' μ) ∧
    (∃ (V : K5Chart → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → K5Chart × (Fin 5 → ℂ))
      (μ : K5Chart → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
      IsContactSkyComparison
        flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM) k5Multiplier flatRaySky
        (projCotU flatTwistorU) (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        projCotAlpha (projCotC flatTwistorPhi) flatConormalSkyMinus
        id V V' (annihilatorMap (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionMinus) f' μ) := by
  have hA3 := flatTwistor_isHoloAtlas
  have hA5 := flatRay_isHoloAtlas
  have hC5 := flatRay_isHoloContact
  have ⟨hA5_cot, _⟩ := hAnn.1 Bool flatTwistorU flatTwistorO flatTwistorPhi hA3
  have hSubP := flatAlphaSubmersionPlus_isSubmersion
  have hSubM := flatAlphaSubmersionMinus_isSubmersion
  have hAnnP := hAnn.2 K5Chart Bool flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM) k5Multiplier
    flatTwistorU flatTwistorO flatTwistorPhi flatRayU flatAlphaSubmersionPlus hA5 hC5 hA3 hSubP
  have hAnnM := hAnn.2 K5Chart Bool flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM) k5Multiplier
    flatTwistorU flatTwistorO flatTwistorPhi flatRayU flatAlphaSubmersionMinus hA5 hC5 hA3 hSubM
  dsimp only at hAnnP hAnnM
  have hξP : ∀ (b : Bool) (k : Bool) (x : P9Pt),
      annihilatorCovector (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionPlus (b, k) x b =
        match k with | false => ![1, x 2, x 3] | true => ![x 2, 1, x 3] := by
    intro b k x
    have hin : AtlasInChart flatTwistorO (flatAlphaSubmersionPlus ((b, k), x)) b := by
      cases k <;> simp [AtlasInChart, flatAlphaSubmersionPlus, flatTwistorO]
    have huniq := (hAnnP.1 (b, k) x b trivial hin).2.2
    symm
    refine huniq _ fun v => ?_
    rw [flatAlphaSubmersionPlus_fderiv]
    (cases k <;> simp [k5AlphaCLM_apply, Fin.sum_univ_three]); ring
  have hξM : ∀ (p : Bool) (a : Bool) (x : P9Pt),
      annihilatorCovector (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionMinus (p, a) x a =
        match p with | false => ![-1, -x 4, -x 1] | true => ![-x 4, -1, -x 1] := by
    intro p a x
    have hin : AtlasInChart flatTwistorO (flatAlphaSubmersionMinus ((p, a), x)) a := by
      cases p <;> simp [AtlasInChart, flatAlphaSubmersionMinus, flatTwistorO]
    have huniq := (hAnnM.1 (p, a) x a trivial hin).2.2
    symm
    refine huniq _ fun v => ?_
    rw [flatAlphaSubmersionMinus_fderiv]
    cases p <;> simp [k5AlphaCLM_apply, Fin.sum_univ_three] <;> ring
  set Cplus := annihilatorMap (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionPlus
  set Cminus := annihilatorMap (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionMinus
  have hCplus_same : ∀ (b k : Bool) (x : P9Pt),
      AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cplus ((b, k), x))
        (match k with
          | false => ((b, 0), ![x 0, x 1, x 4, x 2, x 3])
          | true  => ((b, 1), ![x 1, x 0, x 4, x 2, x 3])) := by
    intro b k x
    cases k
    · have hval : Cplus ((b, false), x) = ((b, 0), ![x 0, x 1, x 4, x 2, x 3]) := by
        simp only [Cplus, annihilatorMap, flatAlphaSubmersionPlus, hξP]
        have hfn : firstNonzeroFin3 ![1, x 2, x 3] = 0 := by simp [firstNonzeroFin3]
        rw [hfn]
        apply Prod.ext
        · rfl
        · ext m; fin_cases m <;> simp [cotJoin, cotIdx1, cotIdx2]
      rw [hval]
      exact atlasSame_refl_of_mem hA5_cot (by simp [projCotU, flatTwistorU])
    · by_cases hx2 : x 2 = 0
      · have hval : Cplus ((b, true), x) = ((b, 1), ![x 1, x 0, x 4, x 2, x 3]) := by
          simp only [Cplus, annihilatorMap, flatAlphaSubmersionPlus, hξP, hx2]
          have hfn : firstNonzeroFin3 ![0, 1, x 3] = 1 := by simp [firstNonzeroFin3]
          rw [hfn]
          apply Prod.ext
          · rfl
          · ext m; fin_cases m <;> simp [cotJoin, cotIdx1, cotIdx2]
        rw [hval]
        exact atlasSame_refl_of_mem hA5_cot (by simp [projCotU, flatTwistorU])
      · have hval : Cplus ((b, true), x) = ((b, 0), ![x 1, x 0, x 4, (x 2)⁻¹, x 3 / x 2]) := by
          simp only [Cplus, annihilatorMap, flatAlphaSubmersionPlus, hξP]
          have hfn : firstNonzeroFin3 ![x 2, 1, x 3] = 0 := by simp [firstNonzeroFin3, hx2]
          rw [hfn]
          apply Prod.ext
          · rfl
          · ext m; fin_cases m <;> simp [cotJoin, cotIdx1, cotIdx2]
        rw [hval]
        refine ⟨⟨by simp [flatTwistorO], ?_⟩, ?_⟩
        · rw [cotTransform_flatTwistor_self]; simp [cotCovector, cotSlope, hx2]
        · simp only [projCotPhi, cotTransform_flatTwistor_self, flatTwistorPhi, ↓reduceIte]
          ext m; (fin_cases m <;> simp [cotJoin, cotBase, cotSlope, cotCovector, cotIdx1, cotIdx2]);
            field_simp [hx2]
  have hCminus_same : ∀ (p a : Bool) (x : P9Pt),
      AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cminus ((p, a), x))
        (let e := -(x 0 + x 2 * x 1 + x 4 * x 3)
          match p with
          | false => ((a, 0), ![e, x 3, x 2, x 4, x 1])
          | true  => ((a, 1), ![x 3, e, x 2, x 4, x 1])) := by
    intro p a x
    cases p
    · have hval : Cminus ((false, a), x) = ((a, 0), ![-(x 0 + x 2 * x 1 + x 4 * x 3), x 3, x 2, x 4, x 1]) := by
        simp only [Cminus, annihilatorMap, flatAlphaSubmersionMinus, hξM]
        have hfn : firstNonzeroFin3 ![-1, -x 4, -x 1] = 0 := by simp [firstNonzeroFin3]
        rw [hfn]
        apply Prod.ext
        · rfl
        · ext m; fin_cases m <;> simp [cotJoin, cotIdx1, cotIdx2]
      rw [hval]
      exact atlasSame_refl_of_mem hA5_cot (by simp [projCotU, flatTwistorU])
    · by_cases hx4 : x 4 = 0
      · have hval : Cminus ((true, a), x) = ((a, 1), ![x 3, -(x 0 + x 2 * x 1 + x 4 * x 3), x 2, x 4, x 1]) := by
          simp only [Cminus, annihilatorMap, flatAlphaSubmersionMinus, hξM, hx4]
          have hfn : firstNonzeroFin3 ![-0, -1, -x 1] = 1 := by simp [firstNonzeroFin3]
          rw [hfn]
          apply Prod.ext
          · rfl
          · ext m; fin_cases m <;> simp [cotJoin, cotIdx1, cotIdx2]
        rw [hval]
        exact atlasSame_refl_of_mem hA5_cot (by simp [projCotU, flatTwistorU])
      · have hval : Cminus ((true, a), x) =
            ((a, 0), ![x 3, -(x 0 + x 2 * x 1 + x 4 * x 3), x 2, (x 4)⁻¹, x 1 / x 4]) := by
          simp only [Cminus, annihilatorMap, flatAlphaSubmersionMinus, hξM]
          have hfn : firstNonzeroFin3 ![-x 4, -1, -x 1] = 0 := by simp [firstNonzeroFin3, hx4]
          rw [hfn]
          apply Prod.ext
          · rfl
          · ext m; fin_cases m <;> simp [cotJoin, cotIdx1, cotIdx2]
        rw [hval]
        refine ⟨⟨by simp [flatTwistorO], ?_⟩, ?_⟩
        · rw [cotTransform_flatTwistor_self]; simp [cotCovector, cotSlope, hx4]
        · simp only [projCotPhi, cotTransform_flatTwistor_self, flatTwistorPhi, ↓reduceIte]
          ext m; (fin_cases m <;> simp [cotJoin, cotBase, cotSlope, cotCovector, cotIdx1, cotIdx2]);
            field_simp [hx4]
  have hCplus_inj : ∀ p₁ p₂ : K5Chart × P9Pt,
      AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi) (Cplus p₁) (Cplus p₂) →
      AtlasSame k5Overlap k5Transition p₁ p₂ := by
    rintro ⟨⟨b1, k1⟩, x1⟩ ⟨⟨b2, k2⟩, x2⟩ hsame
    have hs1 := hCplus_same b1 k1 x1
    have hs2 := hCplus_same b2 k2 x2
    have hq := atlasSame_trans hA5_cot (atlasSame_trans hA5_cot (atlasSame_symm hA5_cot hs1) hsame) hs2
    have hxO : x1 ∈ k5Overlap (b1, k1) (b2, k2) := by
      refine ⟨fun hb => ?_, fun hk => ?_⟩
      · cases k1 <;> cases k2 <;>
          simpa [flatTwistorO, hb, cotBase] using hq.1.1
      · have h2 := hq.1.2
        by_cases hb : b1 = b2
        · subst hb
          cases k1 <;> cases k2
          · exact absurd rfl hk
          · rw [cotTransform_flatTwistor_self] at h2; simpa [cotCovector, cotSlope] using h2
          · rw [cotTransform_flatTwistor_self] at h2; simpa [cotCovector, cotSlope] using h2
          · exact absurd rfl hk
        · have hx4 : x1 4 ≠ 0 := by
            cases k1 <;> cases k2 <;>
              simpa [flatTwistorO, hb, cotBase] using hq.1.1
          cases k1 <;> cases k2
          · exact absurd rfl hk
          · rw [cotTransform_flatTwistor_ne hb (by simpa [cotBase] using hx4)] at h2
            intro h0; exact h2 (by simp [cotCovector, cotSlope, cotBase, h0])
          · rw [cotTransform_flatTwistor_ne hb (by simpa [cotBase] using hx4)] at h2
            intro h0; exact h2 (by simp [cotCovector, cotSlope, cotBase, h0])
          · exact absurd rfl hk
    refine ⟨hxO, ?_⟩
    set x1' := k5Transition (b1, k1) (b2, k2) x1
    have htr_same : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cplus ((b1, k1), x1)) (Cplus ((b2, k2), x1')) :=
      hAnnP.2.1.1 ((b1, k1), x1) ((b2, k2), x1') trivial trivial ⟨hxO, rfl⟩
    have hq' := atlasSame_trans hA5_cot
      (atlasSame_trans hA5_cot (atlasSame_symm hA5_cot (hCplus_same b2 k2 x1'))
        (atlasSame_trans hA5_cot (atlasSame_symm hA5_cot htr_same) hsame)) hs2
    have hEq_vec : (match k2 with
        | false => ![x1' 0, x1' 1, x1' 4, x1' 2, x1' 3]
        | true  => ![x1' 1, x1' 0, x1' 4, x1' 2, x1' 3]) =
        (match k2 with
        | false => ![x2 0, x2 1, x2 4, x2 2, x2 3]
        | true  => ![x2 1, x2 0, x2 4, x2 2, x2 3]) := by
      cases k2 <;>
        simpa only [(hA5_cot.2.2.1 _).2 _ (by simp [projCotU, flatTwistorU])] using hq'.2
    cases k2
    · ext m; fin_cases m
      · simpa using congrFun hEq_vec 0
      · simpa using congrFun hEq_vec 1
      · simpa using congrFun hEq_vec 3
      · simpa using congrFun hEq_vec 4
      · simpa using congrFun hEq_vec 2
    · ext m; fin_cases m
      · simpa using congrFun hEq_vec 1
      · simpa using congrFun hEq_vec 0
      · simpa using congrFun hEq_vec 3
      · simpa using congrFun hEq_vec 4
      · simpa using congrFun hEq_vec 2
  have hCminus_inj : ∀ p₁ p₂ : K5Chart × P9Pt,
      AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi) (Cminus p₁) (Cminus p₂) →
      AtlasSame k5Overlap k5Transition p₁ p₂ := by
    rintro ⟨⟨p1, a1⟩, x1⟩ ⟨⟨p2, a2⟩, x2⟩ hsame
    have hs1 := hCminus_same p1 a1 x1
    have hs2 := hCminus_same p2 a2 x2
    have hq := atlasSame_trans hA5_cot (atlasSame_trans hA5_cot (atlasSame_symm hA5_cot hs1) hsame) hs2
    have hxO : x1 ∈ k5Overlap (p1, a1) (p2, a2) := by
      refine ⟨fun hp => ?_, fun ha => ?_⟩
      · have h2 := hq.1.2
        by_cases ha : a1 = a2
        · subst ha
          cases p1 <;> cases p2
          · exact absurd rfl hp
          · rw [cotTransform_flatTwistor_self] at h2; simpa [cotCovector, cotSlope] using h2
          · rw [cotTransform_flatTwistor_self] at h2; simpa [cotCovector, cotSlope] using h2
          · exact absurd rfl hp
        · have hx2 : x1 2 ≠ 0 := by
            cases p1 <;> cases p2 <;>
              simpa [flatTwistorO, ha, cotBase] using hq.1.1
          cases p1 <;> cases p2
          · exact absurd rfl hp
          · rw [cotTransform_flatTwistor_ne ha (by simpa [cotBase] using hx2)] at h2
            intro h0; exact h2 (by simp [cotCovector, cotSlope, cotBase, h0])
          · rw [cotTransform_flatTwistor_ne ha (by simpa [cotBase] using hx2)] at h2
            intro h0; exact h2 (by simp [cotCovector, cotSlope, cotBase, h0])
          · exact absurd rfl hp
      · cases p1 <;> cases p2 <;>
          simpa [flatTwistorO, ha, cotBase] using hq.1.1
    refine ⟨hxO, ?_⟩
    set x1' := k5Transition (p1, a1) (p2, a2) x1
    have htr_same : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cminus ((p1, a1), x1)) (Cminus ((p2, a2), x1')) :=
      hAnnM.2.1.1 ((p1, a1), x1) ((p2, a2), x1') trivial trivial ⟨hxO, rfl⟩
    have hq' := atlasSame_trans hA5_cot
      (atlasSame_trans hA5_cot (atlasSame_symm hA5_cot (hCminus_same p2 a2 x1'))
        (atlasSame_trans hA5_cot (atlasSame_symm hA5_cot htr_same) hsame)) hs2
    have hEq_vec : (match p2 with
        | false => ![-(x1' 0 + x1' 2 * x1' 1 + x1' 4 * x1' 3), x1' 3, x1' 2, x1' 4, x1' 1]
        | true  => ![x1' 3, -(x1' 0 + x1' 2 * x1' 1 + x1' 4 * x1' 3), x1' 2, x1' 4, x1' 1]) =
        (match p2 with
        | false => ![-(x2 0 + x2 2 * x2 1 + x2 4 * x2 3), x2 3, x2 2, x2 4, x2 1]
        | true  => ![x2 3, -(x2 0 + x2 2 * x2 1 + x2 4 * x2 3), x2 2, x2 4, x2 1]) := by
      cases p2 <;>
        simpa only [(hA5_cot.2.2.1 _).2 _ (by simp [projCotU, flatTwistorU])] using hq'.2
    cases p2
    · have h0 : -(x1' 0 + x1' 2 * x1' 1 + x1' 4 * x1' 3) = -(x2 0 + x2 2 * x2 1 + x2 4 * x2 3) := by
        simpa using congrFun hEq_vec 0
      have h1 : x1' 3 = x2 3 := by simpa using congrFun hEq_vec 1
      have h2 : x1' 2 = x2 2 := by simpa using congrFun hEq_vec 2
      have h3 : x1' 4 = x2 4 := by simpa using congrFun hEq_vec 3
      have h4 : x1' 1 = x2 1 := by simpa using congrFun hEq_vec 4
      ext m; fin_cases m
      · rw [h1, h2, h3, h4] at h0
        have h0' := neg_inj.mp h0
        have hsum : x1' 0 + (x2 2 * x2 1 + x2 4 * x2 3) = x2 0 + (x2 2 * x2 1 + x2 4 * x2 3) := by
          calc
            x1' 0 + (x2 2 * x2 1 + x2 4 * x2 3) = x1' 0 + x2 2 * x2 1 + x2 4 * x2 3 := by ring
            _ = x2 0 + x2 2 * x2 1 + x2 4 * x2 3 := h0'
            _ = x2 0 + (x2 2 * x2 1 + x2 4 * x2 3) := by ring
        exact add_right_cancel hsum
      · exact h4
      · exact h2
      · exact h1
      · exact h3
    · have h0 : x1' 3 = x2 3 := by simpa using congrFun hEq_vec 0
      have h1 : -(x1' 0 + x1' 2 * x1' 1 + x1' 4 * x1' 3) = -(x2 0 + x2 2 * x2 1 + x2 4 * x2 3) := by
        simpa using congrFun hEq_vec 1
      have h2 : x1' 2 = x2 2 := by simpa using congrFun hEq_vec 2
      have h3 : x1' 4 = x2 4 := by simpa using congrFun hEq_vec 3
      have h4 : x1' 1 = x2 1 := by simpa using congrFun hEq_vec 4
      ext m; fin_cases m
      · rw [h0, h2, h3, h4] at h1
        have h1' := neg_inj.mp h1
        have hsum : x1' 0 + (x2 2 * x2 1 + x2 4 * x2 3) = x2 0 + (x2 2 * x2 1 + x2 4 * x2 3) := by
          calc
            x1' 0 + (x2 2 * x2 1 + x2 4 * x2 3) = x1' 0 + x2 2 * x2 1 + x2 4 * x2 3 := by ring
            _ = x2 0 + x2 2 * x2 1 + x2 4 * x2 3 := h1'
            _ = x2 0 + (x2 2 * x2 1 + x2 4 * x2 3) := by ring
        exact add_right_cancel hsum
      · exact h4
      · exact h2
      · exact h0
      · exact h3
  have hRightP : ∀ q : (Bool × Fin 3) × (Fin 5 → ℂ), q.2 ∈ flatCotNbhd q.1 →
      AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cplus (flatInvPlus q)) q := by
    rintro ⟨⟨b, l⟩, z⟩ hz
    fin_cases l
    · change AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cplus (flatInvPlus ((b, 0), z))) ((b, 0), z)
      have hinv : flatInvPlus ((b, 0), z) = ((b, false), ![z 0, z 1, z 3, z 4, z 2]) := by
        simp [flatInvPlus]
      rw [hinv]
      set x0 : P9Pt := ![z 0, z 1, z 3, z 4, z 2]
      have h := hCplus_same b false x0
      have heq : (![x0 0, x0 1, x0 4, x0 2, x0 3] : Fin 5 → ℂ) = z := by
        ext m; fin_cases m <;> simp [x0]
      dsimp only at h
      rwa [heq] at h
    · change AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cplus (flatInvPlus ((b, 1), z))) ((b, 1), z)
      have hinv : flatInvPlus ((b, 1), z) = ((b, true), ![z 1, z 0, z 3, z 4, z 2]) := by
        simp [flatInvPlus]
      rw [hinv]
      set x0 : P9Pt := ![z 1, z 0, z 3, z 4, z 2]
      have h := hCplus_same b true x0
      have heq : (![x0 1, x0 0, x0 4, x0 2, x0 3] : Fin 5 → ℂ) = z := by
        ext m; fin_cases m <;> simp [x0]
      dsimp only at h
      rwa [heq] at h
    · simp [flatCotNbhd] at hz
  have hRightM : ∀ q : (Bool × Fin 3) × (Fin 5 → ℂ), q.2 ∈ flatCotNbhd q.1 →
      AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cminus (flatInvMinus q)) q := by
    rintro ⟨⟨a, l⟩, z⟩ hz
    fin_cases l
    · change AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cminus (flatInvMinus ((a, 0), z))) ((a, 0), z)
      have hinv : flatInvMinus ((a, 0), z) =
          ((false, a), ![-(z 0 + z 2 * z 4 + z 3 * z 1), z 4, z 2, z 1, z 3]) := by
        simp [flatInvMinus]
      rw [hinv]
      set x0 : P9Pt := ![-(z 0 + z 2 * z 4 + z 3 * z 1), z 4, z 2, z 1, z 3]
      have h := hCminus_same false a x0
      have heq : (![-(x0 0 + x0 2 * x0 1 + x0 4 * x0 3), x0 3, x0 2, x0 4, x0 1] : Fin 5 → ℂ) = z := by
        ext m; (fin_cases m <;> simp [x0]); ring
      dsimp only at h
      rwa [heq] at h
    · change AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        (Cminus (flatInvMinus ((a, 1), z))) ((a, 1), z)
      have hinv : flatInvMinus ((a, 1), z) =
          ((true, a), ![-(z 1 + z 2 * z 4 + z 3 * z 0), z 4, z 2, z 0, z 3]) := by
        simp [flatInvMinus]
      rw [hinv]
      set x0 : P9Pt := ![-(z 1 + z 2 * z 4 + z 3 * z 0), z 4, z 2, z 0, z 3]
      have h := hCminus_same true a x0
      have heq : (![x0 3, -(x0 0 + x0 2 * x0 1 + x0 4 * x0 3), x0 2, x0 4, x0 1] : Fin 5 → ℂ) = z := by
        ext m; (fin_cases m <;> simp [x0]); ring
      dsimp only at h
      rwa [heq] at h
    · simp [flatCotNbhd] at hz
  constructor
  · refine ⟨flatRayU, flatCotNbhd, flatInvPlus,
      fun c jl x => (annihilatorCovector (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionPlus c x jl.1 jl.2)⁻¹,
      analyticAt_id, rfl, hasFDerivAt_id 0, ?_, ?_, hAnnP.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => ⟨isOpen_univ, Subset.rfl⟩, fun p _ => ⟨p, atlasSame_refl_of_mem hA5 trivial, trivial⟩⟩
    · refine ⟨fun jl => ⟨by unfold flatCotNbhd; split_ifs <;> [exact isOpen_empty; exact isOpen_univ],
        fun _ _ => by simp [projCotU, flatTwistorU]⟩, ?_⟩
      rintro q ⟨a, b, z, rfl⟩
      cases a <;> cases b <;>
        exact ⟨_, atlasSame_refl_of_mem hA5_cot (by simp [projCotU, flatTwistorU]),
          by simp [flatConormalSkyPlus, flatCotNbhd]⟩
    · refine ⟨fun q₁ q₂ hq1 hq2 hq12 => hCplus_inj _ _
        (atlasSame_trans hA5_cot (atlasSame_trans hA5_cot (hRightP q₁ hq1) hq12) (atlasSame_symm hA5_cot (hRightP q₂ hq2))), ?_⟩
      rintro ⟨⟨b, l⟩, z⟩ hz
      have hdiff_id : ∀ k : Fin 5, DifferentiableAt ℂ (fun u : Fin 5 → ℂ => u k) z :=
        fun k => (differentiableAt_pi.mp differentiableAt_id) k
      fin_cases l
      · refine ⟨(b, false), Eventually.of_forall fun _ => by simp [AtlasInChart, flatInvPlus, k5Overlap], ?_⟩
        change DifferentiableAt ℂ (fun u => atlasCoord k5Transition (flatInvPlus ((b, 0), u)) (b, false)) z
        have heq : (fun u => atlasCoord k5Transition (flatInvPlus ((b, 0), u)) (b, false)) =
            fun u => ![u 0, u 1, u 3, u 4, u 2] := by
          funext u; simp [atlasCoord, flatInvPlus, k5Transition]
        rw [heq]; exact differentiableAt_vec5 (hdiff_id 0) (hdiff_id 1) (hdiff_id 3) (hdiff_id 4) (hdiff_id 2)
      · refine ⟨(b, true), Eventually.of_forall fun _ => by simp [AtlasInChart, flatInvPlus, k5Overlap], ?_⟩
        change DifferentiableAt ℂ (fun u => atlasCoord k5Transition (flatInvPlus ((b, 1), u)) (b, true)) z
        have heq : (fun u => atlasCoord k5Transition (flatInvPlus ((b, 1), u)) (b, true)) =
            fun u => ![u 1, u 0, u 3, u 4, u 2] := by
          funext u; simp [atlasCoord, flatInvPlus, k5Transition]
        rw [heq]; exact differentiableAt_vec5 (hdiff_id 1) (hdiff_id 0) (hdiff_id 3) (hdiff_id 4) (hdiff_id 2)
      · simp [flatCotNbhd] at hz
    · rintro p q ⟨⟨⟨b, k⟩, x⟩, hp, _, hfpq⟩
      cases k
      · set q₀ : (Bool × Fin 3) × (Fin 5 → ℂ) := ((b, 0), ![x 0, x 1, x 4, x 2, x 3])
        have hq₀_in : q₀.2 ∈ flatCotNbhd q₀.1 := by simp [q₀, flatCotNbhd]
        have hq₀_same : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
            (Cplus ((b, false), x)) q₀ := hCplus_same b false x
        have hinv_eq : flatInvPlus q₀ = ((b, false), x) := by
          apply Prod.ext
          · simp [q₀, flatInvPlus]
          · ext m; fin_cases m <;> simp [q₀, flatInvPlus]
        exact ⟨q₀, atlasSame_trans hA5_cot (atlasSame_symm hA5_cot hfpq) hq₀_same, hq₀_in,
          by rw [hinv_eq]; exact atlasSame_symm hA5 hp⟩
      · set q₀ : (Bool × Fin 3) × (Fin 5 → ℂ) := ((b, 1), ![x 1, x 0, x 4, x 2, x 3])
        have hq₀_in : q₀.2 ∈ flatCotNbhd q₀.1 := by simp [q₀, flatCotNbhd]
        have hq₀_same : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
            (Cplus ((b, true), x)) q₀ := hCplus_same b true x
        have hinv_eq : flatInvPlus q₀ = ((b, true), x) := by
          apply Prod.ext
          · simp [q₀, flatInvPlus]
          · ext m; fin_cases m <;> simp [q₀, flatInvPlus]
        exact ⟨q₀, atlasSame_trans hA5_cot (atlasSame_symm hA5_cot hfpq) hq₀_same, hq₀_in,
          by rw [hinv_eq]; exact atlasSame_symm hA5 hp⟩
    · rintro p q ⟨q₀, hqq₀, hq₀W', hf'p⟩
      exact ⟨flatInvPlus q₀, atlasSame_symm hA5 hf'p, trivial,
        atlasSame_trans hA5_cot (hRightP q₀ hq₀W') (atlasSame_symm hA5_cot hqq₀)⟩
    · intro c x jl _ hin
      have h := hAnnP.2.2.2.1 c x jl trivial hin
      exact ⟨inv_ne_zero h.1, h.2⟩
    · intro c₁ c₂ jl₁ jl₂ x₁ x₂ _ _ hsame hin₁ hin₂
      exact hAnnP.2.2.2.2.1 c₁ c₂ jl₁ jl₂ x₁ x₂ trivial trivial hsame hin₁ hin₂
    · refine Eventually.of_forall fun x => ⟨fun a w => (a, w), fun b w => (b, w), fun a b z => ?_⟩
      refine ⟨flatRaySky x a b z, atlasSame_refl_of_mem hA5 trivial, trivial, ?_⟩
      cases a <;> cases b
      · have h := hCplus_same false false (flatRaySky x false false z).2
        have hp : ((false, false), (flatRaySky x false false z).2) = flatRaySky x false false z := rfl
        have hq : (((false, 0), ![(flatRaySky x false false z).2 0, (flatRaySky x false false z).2 1,
            (flatRaySky x false false z).2 4, (flatRaySky x false false z).2 2,
            (flatRaySky x false false z).2 3]) : (Bool × Fin 3) × (Fin 5 → ℂ)) =
            flatConormalSkyPlus (id x) false false (z.1, z.2) := by
          apply Prod.ext
          · rfl
          · ext m; fin_cases m <;> simp [flatRaySky, flatConormalSkyPlus, flatTwistorLinePlus, cotJoin]
        dsimp only at h
        rwa [hp, hq] at h
      · have h := hCplus_same true false (flatRaySky x false true z).2
        have hp : ((true, false), (flatRaySky x false true z).2) = flatRaySky x false true z := rfl
        have hq : (((true, 0), ![(flatRaySky x false true z).2 0, (flatRaySky x false true z).2 1,
            (flatRaySky x false true z).2 4, (flatRaySky x false true z).2 2,
            (flatRaySky x false true z).2 3]) : (Bool × Fin 3) × (Fin 5 → ℂ)) =
            flatConormalSkyPlus (id x) false true (z.1, z.2) := by
          apply Prod.ext
          · rfl
          · ext m; fin_cases m <;> simp [flatRaySky, flatConormalSkyPlus, flatTwistorLinePlus, cotJoin]
        dsimp only at h
        rwa [hp, hq] at h
      · have h := hCplus_same false true (flatRaySky x true false z).2
        have hp : ((false, true), (flatRaySky x true false z).2) = flatRaySky x true false z := rfl
        have hq : (((false, 1), ![(flatRaySky x true false z).2 1, (flatRaySky x true false z).2 0,
            (flatRaySky x true false z).2 4, (flatRaySky x true false z).2 2,
            (flatRaySky x true false z).2 3]) : (Bool × Fin 3) × (Fin 5 → ℂ)) =
            flatConormalSkyPlus (id x) true false (z.1, z.2) := by
          apply Prod.ext
          · rfl
          · ext m; fin_cases m <;> simp [flatRaySky, flatConormalSkyPlus, flatTwistorLinePlus, cotJoin]
        dsimp only at h
        rwa [hp, hq] at h
      · have h := hCplus_same true true (flatRaySky x true true z).2
        have hp : ((true, true), (flatRaySky x true true z).2) = flatRaySky x true true z := rfl
        have hq : (((true, 1), ![(flatRaySky x true true z).2 1, (flatRaySky x true true z).2 0,
            (flatRaySky x true true z).2 4, (flatRaySky x true true z).2 2,
            (flatRaySky x true true z).2 3]) : (Bool × Fin 3) × (Fin 5 → ℂ)) =
            flatConormalSkyPlus (id x) true true (z.1, z.2) := by
          apply Prod.ext
          · rfl
          · ext m; fin_cases m <;> simp [flatRaySky, flatConormalSkyPlus, flatTwistorLinePlus, cotJoin]
        dsimp only at h
        rwa [hp, hq] at h
  · refine ⟨flatRayU, flatCotNbhd, flatInvMinus,
      fun c jl x => (annihilatorCovector (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionMinus c x jl.1 jl.2)⁻¹,
      analyticAt_id, rfl, hasFDerivAt_id 0, ?_, ?_, hAnnM.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => ⟨isOpen_univ, Subset.rfl⟩, fun p _ => ⟨p, atlasSame_refl_of_mem hA5 trivial, trivial⟩⟩
    · refine ⟨fun jl => ⟨by unfold flatCotNbhd; split_ifs <;> [exact isOpen_empty; exact isOpen_univ],
        fun _ _ => by simp [projCotU, flatTwistorU]⟩, ?_⟩
      rintro q ⟨a, b, z, rfl⟩
      cases a <;> cases b <;>
        exact ⟨_, atlasSame_refl_of_mem hA5_cot (by simp [projCotU, flatTwistorU]),
          by simp [flatConormalSkyMinus, flatCotNbhd]⟩
    · refine ⟨fun q₁ q₂ hq1 hq2 hq12 => hCminus_inj _ _
        (atlasSame_trans hA5_cot (atlasSame_trans hA5_cot (hRightM q₁ hq1) hq12) (atlasSame_symm hA5_cot (hRightM q₂ hq2))), ?_⟩
      rintro ⟨⟨a, l⟩, z⟩ hz
      have hdiff_id : ∀ k : Fin 5, DifferentiableAt ℂ (fun u : Fin 5 → ℂ => u k) z :=
        fun k => (differentiableAt_pi.mp differentiableAt_id) k
      fin_cases l
      · refine ⟨(false, a), Eventually.of_forall fun _ => by simp [AtlasInChart, flatInvMinus, k5Overlap], ?_⟩
        change DifferentiableAt ℂ (fun u => atlasCoord k5Transition (flatInvMinus ((a, 0), u)) (false, a)) z
        have heq : (fun u => atlasCoord k5Transition (flatInvMinus ((a, 0), u)) (false, a)) =
            fun u => ![-(u 0 + u 2 * u 4 + u 3 * u 1), u 4, u 2, u 1, u 3] := by
          funext u; simp [atlasCoord, flatInvMinus, k5Transition]
        rw [heq]
        exact differentiableAt_vec5
          ((((hdiff_id 0).add ((hdiff_id 2).mul (hdiff_id 4))).add ((hdiff_id 3).mul (hdiff_id 1))).neg)
          (hdiff_id 4) (hdiff_id 2) (hdiff_id 1) (hdiff_id 3)
      · refine ⟨(true, a), Eventually.of_forall fun _ => by simp [AtlasInChart, flatInvMinus, k5Overlap], ?_⟩
        change DifferentiableAt ℂ (fun u => atlasCoord k5Transition (flatInvMinus ((a, 1), u)) (true, a)) z
        have heq : (fun u => atlasCoord k5Transition (flatInvMinus ((a, 1), u)) (true, a)) =
            fun u => ![-(u 1 + u 2 * u 4 + u 3 * u 0), u 4, u 2, u 0, u 3] := by
          funext u; simp [atlasCoord, flatInvMinus, k5Transition]
        rw [heq]
        exact differentiableAt_vec5
          ((((hdiff_id 1).add ((hdiff_id 2).mul (hdiff_id 4))).add ((hdiff_id 3).mul (hdiff_id 0))).neg)
          (hdiff_id 4) (hdiff_id 2) (hdiff_id 0) (hdiff_id 3)
      · simp [flatCotNbhd] at hz
    · rintro p q ⟨⟨⟨p0, a⟩, x⟩, hp, _, hfpq⟩
      set e := -(x 0 + x 2 * x 1 + x 4 * x 3)
      cases p0
      · set q₀ : (Bool × Fin 3) × (Fin 5 → ℂ) := ((a, 0), ![e, x 3, x 2, x 4, x 1])
        have hq₀_in : q₀.2 ∈ flatCotNbhd q₀.1 := by simp [q₀, flatCotNbhd]
        have hq₀_same : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
            (Cminus ((false, a), x)) q₀ := hCminus_same false a x
        have hinv_eq : flatInvMinus q₀ = ((false, a), x) := by
          apply Prod.ext
          · simp [q₀, flatInvMinus]
          · ext m; (fin_cases m <;> simp [q₀, flatInvMinus, e]); ring
        exact ⟨q₀, atlasSame_trans hA5_cot (atlasSame_symm hA5_cot hfpq) hq₀_same, hq₀_in,
          by rw [hinv_eq]; exact atlasSame_symm hA5 hp⟩
      · set q₀ : (Bool × Fin 3) × (Fin 5 → ℂ) := ((a, 1), ![x 3, e, x 2, x 4, x 1])
        have hq₀_in : q₀.2 ∈ flatCotNbhd q₀.1 := by simp [q₀, flatCotNbhd]
        have hq₀_same : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
            (Cminus ((true, a), x)) q₀ := hCminus_same true a x
        have hinv_eq : flatInvMinus q₀ = ((true, a), x) := by
          apply Prod.ext
          · simp [q₀, flatInvMinus]
          · ext m; (fin_cases m <;> simp [q₀, flatInvMinus, e]); ring
        exact ⟨q₀, atlasSame_trans hA5_cot (atlasSame_symm hA5_cot hfpq) hq₀_same, hq₀_in,
          by rw [hinv_eq]; exact atlasSame_symm hA5 hp⟩
    · rintro p q ⟨q₀, hqq₀, hq₀W', hf'p⟩
      exact ⟨flatInvMinus q₀, atlasSame_symm hA5 hf'p, trivial,
        atlasSame_trans hA5_cot (hRightM q₀ hq₀W') (atlasSame_symm hA5_cot hqq₀)⟩
    · intro c x jl _ hin
      have h := hAnnM.2.2.2.1 c x jl trivial hin
      exact ⟨inv_ne_zero h.1, h.2⟩
    · intro c₁ c₂ jl₁ jl₂ x₁ x₂ _ _ hsame hin₁ hin₂
      exact hAnnM.2.2.2.2.1 c₁ c₂ jl₁ jl₂ x₁ x₂ trivial trivial hsame hin₁ hin₂
    · refine Eventually.of_forall fun x => ⟨fun a w => (a, w), fun b w => (b, w), fun a b z => ?_⟩
      refine ⟨flatRaySky x a b z, atlasSame_refl_of_mem hA5 trivial, trivial, ?_⟩
      cases a <;> cases b
      · set u := (flatRaySky x false false z).2
        have h : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
            (Cminus ((false, false), u))
            ((false, 0), ![-(u 0 + u 2 * u 1 + u 4 * u 3), u 3, u 2, u 4, u 1]) :=
          hCminus_same false false u
        have hp : ((false, false), u) = flatRaySky x false false z := rfl
        have hq : (((false, 0), ![-(u 0 + u 2 * u 1 + u 4 * u 3), u 3, u 2, u 4, u 1]) :
            (Bool × Fin 3) × (Fin 5 → ℂ)) =
            flatConormalSkyMinus (id x) false false (z.1, z.2) := by
          apply Prod.ext
          · rfl
          · ext m
            (fin_cases m <;> simp [u, flatRaySky, flatConormalSkyMinus, flatTwistorLineMinus, cotJoin])
            ring
        rwa [hp, hq] at h
      · set u := (flatRaySky x false true z).2
        have h : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
            (Cminus ((true, false), u))
            ((false, 1), ![u 3, -(u 0 + u 2 * u 1 + u 4 * u 3), u 2, u 4, u 1]) :=
          hCminus_same true false u
        have hp : ((true, false), u) = flatRaySky x false true z := rfl
        have hq : (((false, 1), ![u 3, -(u 0 + u 2 * u 1 + u 4 * u 3), u 2, u 4, u 1]) :
            (Bool × Fin 3) × (Fin 5 → ℂ)) =
            flatConormalSkyMinus (id x) false true (z.1, z.2) := by
          apply Prod.ext
          · rfl
          · ext m
            (fin_cases m <;> simp [u, flatRaySky, flatConormalSkyMinus, flatTwistorLineMinus, cotJoin])
            ring
        rwa [hp, hq] at h
      · set u := (flatRaySky x true false z).2
        have h : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
            (Cminus ((false, true), u))
            ((true, 0), ![-(u 0 + u 2 * u 1 + u 4 * u 3), u 3, u 2, u 4, u 1]) :=
          hCminus_same false true u
        have hp : ((false, true), u) = flatRaySky x true false z := rfl
        have hq : (((true, 0), ![-(u 0 + u 2 * u 1 + u 4 * u 3), u 3, u 2, u 4, u 1]) :
            (Bool × Fin 3) × (Fin 5 → ℂ)) =
            flatConormalSkyMinus (id x) true false (z.1, z.2) := by
          apply Prod.ext
          · rfl
          · ext m
            (fin_cases m <;> simp [u, flatRaySky, flatConormalSkyMinus, flatTwistorLineMinus, cotJoin])
            ring
        rwa [hp, hq] at h
      · set u := (flatRaySky x true true z).2
        have h : AtlasSame (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
            (Cminus ((true, true), u))
            ((true, 1), ![u 3, -(u 0 + u 2 * u 1 + u 4 * u 3), u 2, u 4, u 1]) :=
          hCminus_same true true u
        have hp : ((true, true), u) = flatRaySky x true true z := rfl
        have hq : (((true, 1), ![u 3, -(u 0 + u 2 * u 1 + u 4 * u 3), u 2, u 4, u 1]) :
            (Bool × Fin 3) × (Fin 5 → ℂ)) =
            flatConormalSkyMinus (id x) true true (z.1, z.2) := by
          apply Prod.ext
          · rfl
          · ext m
            (fin_cases m <;> simp [u, flatRaySky, flatConormalSkyMinus, flatTwistorLineMinus, cotJoin])
            ring
        rwa [hp, hq] at h

/-! ### Part 5: Main theorem `S_8_2_cotangent_contact_comparison_v1_v1` -/

theorem S_8_2_cotangent_contact_comparison_v1_v1
    (hAnn : T_8_2_proj_cotangent_annihilator_v1)
    (hOsg : T_holo_osgood) :
    T_8_2_cotangent_contact_comparison_v1 := by
  refine ⟨hAnn.1, hAnn.2, ?_, ?_⟩
  · intro ι κ _ _ _ U O φ U' O' φ' V K f hA hA' hV hK hfU' hfMap hfBij hfInj
    exact compact_germ_bihol_extension hOsg hA hA' hV hK hfU' hfMap hfBij hfInj
  · refine ⟨flatTwistor_isHoloAtlas, flatRay_isHoloAtlas, flatRay_isHoloContact,
      flatAlphaSubmersionPlus_isSubmersion, flatAlphaSubmersionMinus_isSubmersion,
      flatConormal_isConormalToCurve, ?_⟩
    exact flat_chiral_comparisons hAnn

end ProjectiveTwistorEinsteinGerms.Cards

end
