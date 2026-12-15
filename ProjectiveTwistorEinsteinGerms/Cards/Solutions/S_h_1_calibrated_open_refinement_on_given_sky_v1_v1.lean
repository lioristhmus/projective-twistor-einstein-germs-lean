module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_calibrated_open_refinement_on_given_sky_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h4c1_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩


private lemma h4c1_atlas_inChart_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') a := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c1_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).1


private lemma h4c1_atlasCoord_diffAt {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi (f y') a) y := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c1_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  have hcomp : DifferentiableAt ℂ (fun y' => phi j a (atlasCoord phi (f y') j)) y :=
    ((hAt.2.2.2.1 j a).differentiableAt ((hAt.2.1 j a).1.mem_nhds hj_ja)).comp y hj_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).2.symm


private lemma h4c1_atlas_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩


private lemma h4c1_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

/-- Retain the same supplied open window throughout the open refinement construction. -/
theorem S_h_1_calibrated_open_refinement_on_given_sky_v1_v1 : T_h_1_calibrated_open_refinement_on_given_sky_v1 := by
  intro Lam ι κ _ C ref U' W_cov hC hOU' hSubU' hW_cov_nhds hW_cov_open hQ_hol hSky hW_cov
  have hCov0 := hW_cov 0 (mem_of_mem_nhds hW_cov_nhds)
  have hAt : IsHoloAtlas 5 C.U C.O C.phi := hC.1.1
  have hCon : IsHoloContact C.U C.O C.phi C.alpha C.c := hC.1.2.1
  have hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a := hC.2.2.2.1
  have hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau := hC.2.2.2.2.1
  let a_def : κ := Classical.arbitrary κ
  let O' : κ → κ → Set P9Pt := fun a b =>
    {y ∈ C.O (ref a) (ref b) | y ∈ U' a ∧ C.phi (ref a) (ref b) y ∈ U' b}
  let Q' : MPt → Bool → Bool → ℂ × ℂ → κ × P9Pt := fun x ab1 ab2 z =>
    if h : ∃ a : κ, AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a then
      (h.choose, atlasCoord C.phi (C.Q x ab1 ab2 z) (ref h.choose))
    else (a_def, 0)
  let C' : CalibratedAffineTuple κ :=
    { U := U'
      O := O'
      phi := fun a b => C.phi (ref a) (ref b)
      alpha := fun a => C.alpha (ref a)
      c := fun a b => C.c (ref a) (ref b)
      Q := Q'
      a := fun a b => C.a (ref a) (ref b)
      tau := fun x ab1 ab2 z a => C.tau x ab1 ab2 z (ref a)
      e0 := C.e0
      beta0 := C.beta0 }
  -- Step 1: C' is a holomorphic atlas & contact structure & torsor
  have hAt' : IsHoloAtlas 5 C'.U C'.O C'.phi := by
    refine ⟨hOU', fun a b => ?_, fun a => ?_, fun a b => ?_, fun a b => ?_,
      fun a b y hy => hAt.2.2.2.2.2.1 (ref a) (ref b) y hy.1,
      fun a b c y hy hbc => ?_, fun a b x hx y hy ⟨s, hs, hsx, hsy⟩ => ?_⟩
    · refine ⟨?_, fun y hy => hy.2.1⟩
      have h1 : IsOpen (C.O (ref a) (ref b) ∩ U' a) := (hAt.2.1 _ _).1.inter (hOU' a)
      have h2 : ContinuousOn (C.phi (ref a) (ref b)) (C.O (ref a) (ref b) ∩ U' a) :=
        (hAt.2.2.2.1 _ _).continuousOn.mono Set.inter_subset_left
      have heq : C'.O a b = (C.O (ref a) (ref b) ∩ U' a) ∩ C.phi (ref a) (ref b) ⁻¹' U' b := by
        ext z; dsimp only [C', O']; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
      rw [heq]; exact h2.isOpen_inter_preimage h1 (hOU' b)
    · refine ⟨?_, fun y hy => (hAt.2.2.1 (ref a)).2 y (hSubU' a hy)⟩
      ext y; dsimp only [C', O']; simp only [Set.mem_ofPred_eq, (hAt.2.2.1 (ref a)).1]
      exact ⟨fun h => h.2.1, fun h => ⟨hSubU' a h, h, by rwa [(hAt.2.2.1 (ref a)).2 y (hSubU' a h)]⟩⟩
    · exact (hAt.2.2.2.1 (ref a) (ref b)).mono fun _ hy => hy.1
    · intro y hy
      exact ⟨hAt.2.2.2.2.1 _ _ hy.1, hy.2.2, by rw [hAt.2.2.2.2.2.1 _ _ y hy.1]; exact hy.2.1⟩
    · have hc := hAt.2.2.2.2.2.2.1 (ref a) (ref b) (ref c) y hy.1 hbc.1
      exact ⟨⟨hc.1, hy.2.1, by rw [← hc.2]; exact hbc.2.2⟩, hc.2⟩
    · have hcl := hAt.2.2.2.2.2.2.2 (ref a) (ref b) x (hSubU' a hx) y (hSubU' b hy)
        ⟨s, fun m => (hs m).1, hsx, hsy⟩
      exact ⟨⟨hcl.1, hx, by rw [hcl.2]; exact hy⟩, hcl.2⟩
  have hCon' : IsHoloContact C'.U C'.O C'.phi C'.alpha C'.c :=
    ⟨⟨fun a b => (hCon.1.1 (ref a) (ref b)).mono fun _ hy => hy.1,
      fun a y hy => hCon.1.2.1 (ref a) y (hSubU' a hy),
      fun a b c y hy hbc => hCon.1.2.2 (ref a) (ref b) (ref c) y hy.1 hbc.1⟩,
     fun a => (hCon.2.1 (ref a)).mono (hSubU' a),
     fun a y hy => hCon.2.2.1 (ref a) y (hSubU' a hy),
     fun a y hy => hCon.2.2.2.1 (ref a) y (hSubU' a hy),
     fun a b y hy => hCon.2.2.2.2 (ref a) (ref b) y hy.1⟩
  have hTor' : IsCalibratedAffineTorsor C'.U C'.O C'.phi C'.c C'.a :=
    ⟨fun a b => (hTor.1 (ref a) (ref b)).mono fun _ hy => hy.1,
     fun a y hy => hTor.2.1 (ref a) y (hSubU' a hy),
     fun a b c y hy hbc => hTor.2.2 (ref a) (ref b) (ref c) y hy.1 hbc.1⟩
  -- Step 2: Pointwise characterization of C'.Q whenever covered by U'
  have hQ'_pt : ∀ (x : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
        atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a) →
      (∃ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ∧
        AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
        AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
          atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a) ∧
      (∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z)) := by
    intro x ab1 ab2 z hEx
    let a0 : κ := hEx.choose
    have ha0 : AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a0) ∧
        atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a0) ∈ U' a0 := hEx.choose_spec
    have hQeq : C'.Q x ab1 ab2 z = (a0, atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a0)) := by
      simp only [C', Q', dite_eq_left hEx]; rfl
    have hIff : ∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
        AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
          atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) ∈ U' a := by
      intro a
      rw [hQeq]
      constructor
      · intro hIn
        have hc := hAt.2.2.2.2.2.2.1 (C.Q x ab1 ab2 z).1 (ref a0) (ref a) (C.Q x ab1 ab2 z).2 ha0.1 hIn.1
        exact ⟨hc.1, by dsimp only [atlasCoord]; rw [← hc.2]; exact hIn.2.2⟩
      · rintro ⟨hIn, hMem⟩
        have hov := h4c1_atlas_in_overlap hAt ha0.1 hIn
        exact ⟨hov.1, ha0.2, by rw [hov.2]; exact hMem⟩
    have hSame : ∀ a : κ, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasSame C.O C.phi (ref a, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) (C.Q x ab1 ab2 z) := by
      intro a hIn
      have hC_in := (hIff a).mp hIn
      have hCoord : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) := by
        rw [hQeq]; dsimp only [atlasCoord, C']
        exact (h4c1_atlas_in_overlap hAt ha0.1 hC_in.1).2
      rw [hCoord]
      exact ⟨hAt.2.2.2.2.1 _ _ hC_in.1, hAt.2.2.2.2.2.1 _ _ _ hC_in.1⟩
    have ha0_in : AtlasInChart C'.O (C'.Q x ab1 ab2 z) a0 := (hIff a0).mpr ha0
    exact ⟨⟨a0, ha0_in, hSame a0 ha0_in⟩, hIff, hSame⟩
  -- Step 4: Coordinate agreement of C'.Q and C.Q on W_cov
  have hQ'_coord_eq : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord C.phi (C.Q x ab1 ab2 z) (ref a) := by
    intro x hx ab1 ab2 z a hIn
    have hpt := hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)
    have hS := hpt.2.2 a hIn
    exact ⟨(hpt.2.1 a).mp hIn |>.1, by
      have hi := hAt.2.2.2.2.2.1 (ref a) (C.Q x ab1 ab2 z).1 _ hS.1
      rw [hS.2] at hi; exact hi.symm⟩
  have hQ'_hol : ∀ ab1 ab2, IsAtlasHolOn C'.O C'.phi (W_cov ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C'.Q y.1 ab1 ab2 y.2) := by
    intro ab1 ab2 ⟨x, z⟩ ⟨hx, _⟩
    obtain ⟨a, haIn, haMem⟩ := hW_cov x hx ab1 ab2 z
    have hIn_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) ⟨hx, trivial⟩ haIn
    have hDiff := h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hx, trivial⟩ haIn
    have hMem_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z),
        atlasCoord C.phi (C.Q p.1 ab1 ab2 p.2) (ref a) ∈ U' a :=
      hDiff.continuousAt.preimage_mem_nhds ((hOU' a).mem_nhds haMem)
    have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_cov :=
      continuous_fst.continuousAt.eventually (hW_cov_open.mem_nhds hx)
    refine ⟨a, ?_, ?_⟩
    · filter_upwards [hW_ev, hIn_ev, hMem_ev] with p hpW hpIn hpMem
      exact ((hQ'_pt p.1 ab1 ab2 p.2 (hW_cov p.1 hpW ab1 ab2 p.2)).2.1 a).mpr ⟨hpIn, hpMem⟩
    · refine hDiff.congr_of_eventuallyEq ?_
      filter_upwards [hW_ev, hIn_ev, hMem_ev] with p hpW hpIn hpMem
      have hIn' := ((hQ'_pt p.1 ab1 ab2 p.2 (hW_cov p.1 hpW ab1 ab2 p.2)).2.1 a).mpr ⟨hpIn, hpMem⟩
      exact (hQ'_coord_eq p.1 hpW ab1 ab2 p.2 a hIn').2
  have hQ'_coord_ev : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) =ᶠ[𝓝 (x, z)]
        (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (ref a)) := by
    intro x hx ab1 ab2 z a hIn
    have hIn_ev := h4c1_atlas_inChart_open hAt' (hQ'_hol ab1 ab2) (y := (x, z)) ⟨hx, trivial⟩ hIn
    have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_cov :=
      continuous_fst.continuousAt.eventually (hW_cov_open.mem_nhds hx)
    filter_upwards [hW_ev, hIn_ev] with p hpW hpIn
    exact (hQ'_coord_eq p.1 hpW ab1 ab2 p.2 a hpIn).2
  have hSkyKod_eq : ∀ x ∈ W_cov, ∀ v (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      skyKod C'.phi C'.alpha C'.Q x v ab1 ab2 z a =
        skyKod C.phi C.alpha C.Q x v ab1 ab2 z (ref a) := by
    intro x hx v ab1 ab2 z a hIn
    have hEq_x : (fun x' => atlasCoord C'.phi (C'.Q x' ab1 ab2 z) a) =ᶠ[𝓝 x]
        (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a)) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hQ'_coord_ev x hx ab1 ab2 z a hIn)
    dsimp only [skyKod, C']
    rw [(hQ'_coord_eq x hx ab1 ab2 z a hIn).2, hEq_x.fderiv_eq]
  -- Step 5: IsSkyIncidence for C'
  have hSkyAt' : ∀ x ∈ W_cov, IsSkyAt C'.O C'.phi C'.alpha C'.c C'.Q x := by
    intro x hx
    have hSx : IsSkyAt C.O C.phi C.alpha C.c C.Q x := hSky x hx
    have hSame'_iff : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ),
        AtlasSame C'.O C'.phi (C'.Q x ab1 ab2 z) (C'.Q x ab1' ab2' z') ↔
          AtlasSame C.O C.phi (C.Q x ab1 ab2 z) (C.Q x ab1' ab2' z') := by
      intro ab1 ab2 z ab1' ab2' z'
      have h1 := hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)
      have h2 := hQ'_pt x ab1' ab2' z' (hW_cov x hx ab1' ab2' z')
      let a1 := (C'.Q x ab1 ab2 z).1
      let a2 := (C'.Q x ab1' ab2' z').1
      have h1_in : AtlasInChart C'.O (C'.Q x ab1 ab2 z) a1 := by
        change (C'.Q x ab1 ab2 z).2 ∈ C'.O a1 a1
        rw [(hAt'.2.2.1 a1).1]
        dsimp only [a1, C', Q']; rw [dite_eq_left (hW_cov x hx ab1 ab2 z)]
        exact (hW_cov x hx ab1 ab2 z).choose_spec.2
      have h2_in : AtlasInChart C'.O (C'.Q x ab1' ab2' z') a2 := by
        change (C'.Q x ab1' ab2' z').2 ∈ C'.O a2 a2
        rw [(hAt'.2.2.1 a2).1]
        dsimp only [a2, C', Q']; rw [dite_eq_left (hW_cov x hx ab1' ab2' z')]
        exact (hW_cov x hx ab1' ab2' z').choose_spec.2
      have hS1 := h1.2.2 a1 h1_in
      have hS2 := h2.2.2 a2 h2_in
      have hC1 : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a1 = (C'.Q x ab1 ab2 z).2 :=
        (hAt'.2.2.1 a1).2 _ (by rwa [← (hAt'.2.2.1 a1).1])
      have hC2 : atlasCoord C'.phi (C'.Q x ab1' ab2' z') a2 = (C'.Q x ab1' ab2' z').2 :=
        (hAt'.2.2.1 a2).2 _ (by rwa [← (hAt'.2.2.1 a2).1])
      rw [hC1] at hS1; rw [hC2] at hS2
      have h1U : (C'.Q x ab1 ab2 z).2 ∈ U' a1 := by
        change (C'.Q x ab1 ab2 z).2 ∈ C'.U a1; rwa [← (hAt'.2.2.1 a1).1]
      have h2U : (C'.Q x ab1' ab2' z').2 ∈ U' a2 := by
        change (C'.Q x ab1' ab2' z').2 ∈ C'.U a2; rwa [← (hAt'.2.2.1 a2).1]
      constructor
      · intro hS'
        have hS12 : AtlasSame C.O C.phi (ref a1, (C'.Q x ab1 ab2 z).2) (ref a2, (C'.Q x ab1' ab2' z').2) :=
          ⟨hS'.1.1, hS'.2⟩
        exact h4c1_atlas_same_trans hAt (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hS1) hS12) hS2
      · intro hS
        have hres := h4c1_atlas_same_trans hAt (h4c1_atlas_same_trans hAt hS1 hS) (h4c1_atlas_same_symm hAt hS2)
        exact ⟨⟨hres.1, h1U, by rw [hres.2]; exact h2U⟩, hres.2⟩
    refine ⟨fun a b z a' b' z' hp => (hSame'_iff a b z a' b' z').mpr (hSx.1 a b z a' b' z' hp),
      ⟨fun a b z a' b' z' hs => hSx.2.1.1 a b z a' b' z' ((hSame'_iff a b z a' b' z').mp hs),
       fun a b z j hIn => ?_⟩,
      fun a b z j hIn w => ?_, ?_, ?_, ?_, fun a b z j hIn => ?_⟩
    · have hEq_z : (fun z' => atlasCoord C'.phi (C'.Q x a b z') j) =ᶠ[𝓝 z]
          (fun z' => atlasCoord C.phi (C.Q x a b z') (ref j)) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (hQ'_coord_ev x hx a b z j hIn)
      rw [hEq_z.fderiv_eq]; exact hSx.2.1.2 a b z (ref j) (hQ'_coord_eq x hx a b z j hIn).1
    · have hEq_z : (fun z' => atlasCoord C'.phi (C'.Q x a b z') j) =ᶠ[𝓝 z]
          (fun z' => atlasCoord C.phi (C.Q x a b z') (ref j)) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (hQ'_coord_ev x hx a b z j hIn)
      dsimp only [C']; rw [(hQ'_coord_eq x hx a b z j hIn).2, hEq_z.fderiv_eq]
      exact hSx.2.2.1 a b z (ref j) (hQ'_coord_eq x hx a b z j hIn).1 w
    · obtain ⟨s, hs, hsnz⟩ := hSx.2.2.2.1
      refine ⟨fun a b z j => s a b z (ref j), ⟨?_, ?_, ?_, ?_⟩, fun a b z j hIn =>
        hsnz a b z (ref j) (hQ'_coord_eq x hx a b z j hIn).1⟩
      · intro a b j
        exact (hs.1 a b (ref j)).mono fun z hz => (hQ'_coord_eq x hx a b z j hz).1
      · intro a b z i j hi hj
        dsimp only [C']; rw [(hQ'_coord_eq x hx a b z i hi).2]
        exact hs.2.1 a b z (ref i) (ref j) (hQ'_coord_eq x hx a b z i hi).1 (hQ'_coord_eq x hx a b z j hj).1
      · intro b z j hz h1 h2
        exact hs.2.2.1 b z (ref j) hz (hQ'_coord_eq x hx false b z j h1).1 (hQ'_coord_eq x hx true b _ j h2).1
      · intro a z j hz h1 h2
        exact hs.2.2.2 a z (ref j) hz (hQ'_coord_eq x hx a false z j h1).1 (hQ'_coord_eq x hx a true _ j h2).1
    · intro v hv
      apply hSx.2.2.2.2.1 v; intro a b z j hIn
      obtain ⟨a0, ha0In, _⟩ := (hQ'_pt x a b z (hW_cov x hx a b z)).1
      have hEq0 := hv a b z a0 ha0In
      rw [hSkyKod_eq x hx v a b z a0 ha0In] at hEq0
      have hIn0 := (hQ'_coord_eq x hx a b z a0 ha0In).1
      have h0j := (h4c1_atlas_in_overlap hAt hIn0 hIn).1
      have hCoordEq : (fun x' => atlasCoord C.phi (C.Q x' a b z) j) =ᶠ[𝓝 x]
          (fun x' => C.phi (ref a0) j (atlasCoord C.phi (C.Q x' a b z) (ref a0))) := by
        have hIn0_ev := h4c1_atlas_inChart_open hAt (hQ_hol a b) (y := (x, z)) ⟨hx, trivial⟩ hIn0
        have hDiff0 := h4c1_atlasCoord_diffAt hAt (hQ_hol a b) (y := (x, z)) ⟨hx, trivial⟩ hIn0
        have hIn0_x := (continuous_id.prodMk continuous_const).continuousAt.eventually hIn0_ev
        have hMem_x := ((continuous_id.prodMk continuous_const).continuousAt.eventually
          (hDiff0.continuousAt.preimage_mem_nhds ((hAt.2.1 (ref a0) j).1.mem_nhds h0j)))
        filter_upwards [hIn0_x, hMem_x] with x' hx1 hx2
        exact (hAt.2.2.2.2.2.2.1 (C.Q x' a b z).1 (ref a0) j (C.Q x' a b z).2 hx1 hx2).2.symm
      have hDiff0_x : DifferentiableAt ℂ (fun x' => atlasCoord C.phi (C.Q x' a b z) (ref a0)) x :=
        (h4c1_atlasCoord_diffAt hAt (hQ_hol a b) ⟨hx, trivial⟩ hIn0).comp x
          (differentiableAt_id.prodMk (differentiableAt_const z))
      have hPhi_diff : DifferentiableAt ℂ (C.phi (ref a0) j) (atlasCoord C.phi (C.Q x a b z) (ref a0)) :=
        (hAt.2.2.2.1 (ref a0) j).differentiableAt ((hAt.2.1 (ref a0) j).1.mem_nhds h0j)
      have hCoordJ : atlasCoord C.phi (C.Q x a b z) j = C.phi (ref a0) j (atlasCoord C.phi (C.Q x a b z) (ref a0)) :=
        hCoordEq.self_of_nhds
      dsimp only [skyKod] at hEq0 ⊢
      have hfcomp : fderiv ℂ (fun x' => C.phi (ref a0) j (atlasCoord C.phi (C.Q x' a b z) (ref a0))) x =
          (fderiv ℂ (C.phi (ref a0) j) (atlasCoord C.phi (C.Q x a b z) (ref a0))).comp
            (fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' a b z) (ref a0)) x) :=
        fderiv_comp x hPhi_diff hDiff0_x
      rw [hCoordEq.fderiv_eq, hfcomp, ContinuousLinearMap.comp_apply,
        hCoordJ, hCon.2.2.2.2 (ref a0) j _ h0j, hEq0, mul_zero]
    · intro s hs
      -- Extend sky section s on C' to a sky section s_C on C using c transitions
      let sC : Bool → Bool → ℂ × ℂ → ι → ℂ := fun a b z j =>
        let a0 := (hW_cov x hx a b z).choose
        C.c (ref a0) j (atlasCoord C.phi (C.Q x a b z) (ref a0)) * s a b z a0
      have hsC_eq : ∀ a b z j (i : κ), AtlasInChart C.O (C.Q x a b z) j →
          AtlasInChart C'.O (C'.Q x a b z) i →
          sC a b z j = C.c (ref i) j (atlasCoord C.phi (C.Q x a b z) (ref i)) * s a b z i := by
        intro a b z j i hInj hIni
        let a0 := (hW_cov x hx a b z).choose
        have ha0 := (hW_cov x hx a b z).choose_spec
        have ha0_in : AtlasInChart C'.O (C'.Q x a b z) a0 :=
          ((hQ'_pt x a b z (hW_cov x hx a b z)).2.1 a0).mpr ha0
        have hs_tr := hs.2.1 a b z i a0 hIni ha0_in
        rw [(hQ'_coord_eq x hx a b z i hIni).2] at hs_tr
        have hi_in := (hQ'_coord_eq x hx a b z i hIni).1
        have hov_i0 := h4c1_atlas_in_overlap hAt hi_in ha0.1
        have h0j := (h4c1_atlas_in_overlap hAt ha0.1 hInj).1
        dsimp only [sC]
        rw [hs_tr, ← mul_assoc]
        have hcoc := hCon.1.2.2 (ref i) (ref a0) j (atlasCoord C.phi (C.Q x a b z) (ref i)) hov_i0.1
          (by rwa [hov_i0.2])
        rw [hov_i0.2] at hcoc; rw [hcoc]
      have hsC : IsSkyLineSection C.O C.phi C.c (C.Q x) 0 0 sC := by
        refine ⟨fun a b j => fun z hz => ?_, fun a b z i j hi hj => ?_,
          fun b z j hz h1 h2 => ?_, fun a z j hz h1 h2 => ?_⟩
        · obtain ⟨i, hiIn, hiMem⟩ := hW_cov x hx a b z
          have hiIn' : AtlasInChart C'.O (C'.Q x a b z) i := ((hQ'_pt x a b z (hW_cov x hx a b z)).2.1 i).mpr ⟨hiIn, hiMem⟩
          have hIn_i_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
            (h4c1_atlas_inChart_open hAt' (hQ'_hol a b) ⟨hx, trivial⟩ hiIn')
          have hIn_j_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
            (h4c1_atlas_inChart_open hAt (hQ_hol a b) ⟨hx, trivial⟩ hz)
          have hDiff_i : DifferentiableAt ℂ (fun z' => atlasCoord C.phi (C.Q x a b z') (ref i)) z :=
            (h4c1_atlasCoord_diffAt hAt (hQ_hol a b) ⟨hx, trivial⟩ hiIn).comp z
              ((differentiableAt_const x).prodMk differentiableAt_id)
          have hij : atlasCoord C.phi (C.Q x a b z) (ref i) ∈ C.O (ref i) j :=
            (h4c1_atlas_in_overlap hAt hiIn hz).1
          have hc_diff : DifferentiableAt ℂ (fun z' => C.c (ref i) j (atlasCoord C.phi (C.Q x a b z') (ref i))) z :=
            ((hCon.1.1 (ref i) j).differentiableAt ((hAt.2.1 (ref i) j).1.mem_nhds hij)).comp z hDiff_i
          have hs_diff : DifferentiableAt ℂ (fun z' => s a b z' i) z :=
            (hs.1 a b i).differentiableAt (Filter.mem_of_superset hIn_i_ev fun _ h => h)
          have hprod := hc_diff.mul hs_diff
          refine (hprod.congr_of_eventuallyEq ?_).differentiableWithinAt
          filter_upwards [hIn_i_ev, hIn_j_ev] with z' hz'i hz'j
          exact hsC_eq a b z' j i hz'j hz'i
        · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x a b z (hW_cov x hx a b z)).1
          rw [hsC_eq a b z j k hj hkIn, hsC_eq a b z i k hi hkIn, ← mul_assoc]
          have hov_ki := h4c1_atlas_in_overlap hAt (hQ'_coord_eq x hx a b z k hkIn).1 hi
          have hij := (h4c1_atlas_in_overlap hAt hi hj).1
          have hcoc := hCon.1.2.2 (ref k) i j _ hov_ki.1 (by rwa [hov_ki.2])
          rw [hov_ki.2] at hcoc; rw [hcoc]
        · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x false b z (hW_cov x hx false b z)).1
          have hS := hSx.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          have hkIn2 : AtlasInChart C'.O (C'.Q x true b (z.1⁻¹, z.2)) k := by
            have hS' := (hSame'_iff false b z true b (z.1⁻¹, z.2)).mpr hS
            have hS'i := h4c1_atlas_same_symm hAt' hS'
            exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
          rw [hsC_eq false b z j k h1 hkIn, hsC_eq true b (z.1⁻¹, z.2) j k h2 hkIn2]
          have hCoordEq : atlasCoord C.phi (C.Q x false b z) (ref k) =
              atlasCoord C.phi (C.Q x true b (z.1⁻¹, z.2)) (ref k) := by
            have hc := (hAt.2.2.2.2.2.2.1 _ _ (ref k) _ hS.1 (by rw [hS.2]; exact (hQ'_coord_eq x hx true b _ k hkIn2).1)).2
            rw [hS.2] at hc; exact hc.symm
          rw [hCoordEq, hs.2.2.1 b z k hz hkIn hkIn2]; simp
        · obtain ⟨k, hkIn, _⟩ := (hQ'_pt x a false z (hW_cov x hx a false z)).1
          have hS := hSx.1 a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩
          have hkIn2 : AtlasInChart C'.O (C'.Q x a true (z.1, z.2⁻¹)) k := by
            have hS' := (hSame'_iff a false z a true (z.1, z.2⁻¹)).mpr hS
            have hS'i := h4c1_atlas_same_symm hAt' hS'
            exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
          rw [hsC_eq a false z j k h1 hkIn, hsC_eq a true (z.1, z.2⁻¹) j k h2 hkIn2]
          have hCoordEq : atlasCoord C.phi (C.Q x a false z) (ref k) =
              atlasCoord C.phi (C.Q x a true (z.1, z.2⁻¹)) (ref k) := by
            have hc := (hAt.2.2.2.2.2.2.1 _ _ (ref k) _ hS.1 (by rw [hS.2]; exact (hQ'_coord_eq x hx a true _ k hkIn2).1)).2
            rw [hS.2] at hc; exact hc.symm
          rw [hCoordEq, hs.2.2.2 a z k hz hkIn hkIn2]; simp
      obtain ⟨v, hv⟩ := hSx.2.2.2.2.2.1 sC hsC
      refine ⟨v, fun a b z i hIn => ?_⟩
      have hC_in := (hQ'_coord_eq x hx a b z i hIn).1
      have h1 := hv a b z (ref i) hC_in
      rw [hsC_eq a b z (ref i) i hC_in hIn] at h1
      have hci1 : C.c (ref i) (ref i) (atlasCoord C.phi (C.Q x a b z) (ref i)) = 1 :=
        hCon.1.2.1 (ref i) _ ((hAt.2.1 (ref i) _).2 (hAt.2.2.2.2.1 _ _ hC_in))
      rw [hci1, one_mul] at h1
      rw [h1, hSkyKod_eq x hx v a b z i hIn]
    · rw [(hQ'_coord_ev x hx a b z j hIn).fderiv_eq]
      exact hSx.2.2.2.2.2.2 a b z (ref j) (hQ'_coord_eq x hx a b z j hIn).1
  have hInc' : IsSkyIncidence C'.U C'.O C'.phi C'.alpha C'.c C'.Q :=
    ⟨hAt', hCon', ⟨W_cov, hW_cov_nhds, hQ'_hol⟩, Filter.mem_of_superset hW_cov_nhds hSkyAt'⟩
  -- Step 6: Remaining clauses of IsCalibratedAffineObject Lam C'
  have hLift' : IsCalibratedAffineSkyLift C'.O C'.phi C'.c C'.Q C'.a C'.tau := by
    filter_upwards [hLift, hW_cov_nhds] with x hLx hx
    refine ⟨fun a b z i hIn => hLx.1 a b z (ref i) (hQ'_coord_eq x hx a b z i hIn).1,
      fun b z i hz h1 h2 => hLx.2.1 b z (ref i) hz (hQ'_coord_eq x hx false b z i h1).1 (hQ'_coord_eq x hx true b _ i h2).1,
      fun a z i hz h1 h2 => hLx.2.2.1 a z (ref i) hz (hQ'_coord_eq x hx a false z i h1).1 (hQ'_coord_eq x hx a true _ i h2).1,
      fun a b z i j hi hj => ?_, fun a b z i hi v w hKer hne => ?_⟩
    · dsimp only [C']; rw [(hQ'_coord_eq x hx a b z i hi).2]
      exact hLx.2.2.2.1 a b z (ref i) (ref j) (hQ'_coord_eq x hx a b z i hi).1 (hQ'_coord_eq x hx a b z j hj).1
    · rw [(hQ'_coord_ev x hx a b z i hi).fderiv_eq] at hKer
      exact hLx.2.2.2.2 a b z (ref i) (hQ'_coord_eq x hx a b z i hi).1 v w hKer hne
  have hProj' : IsCalibratedAffineProjectiveExt C' := by
    obtain ⟨W_p, hWp_nhds, hWp⟩ := hC.2.2.2.2.2.2.2.2.2.1
    refine ⟨W_p ∩ W_cov, Filter.inter_mem hWp_nhds hW_cov_nhds, ?_⟩
    intro a zc ab1 ab2 gamma z e f D Sgr hTG
    dsimp only
    intro u0 hu0 hgu0
    let D' : Set ℂ := D ∩ gamma ⁻¹' W_cov
    have hOD' : IsOpen D' := hTG.2.2.2.1.continuousOn.isOpen_inter_preimage hTG.2.2.1 hW_cov_open
    have hu0' : u0 ∈ D' := ⟨hu0, hgu0.2⟩
    have hTG_C : IsTangentSkyGraph C.O C.phi C.alpha C.Q (ref a) zc ab1 ab2 gamma z e f D' Sgr := by
      refine ⟨hTG.1, hTG.2.1, hOD', hTG.2.2.2.1.mono Set.inter_subset_left,
        hTG.2.2.2.2.1.mono Set.inter_subset_left, hTG.2.2.2.2.2.1.mono Set.inter_subset_left, ?_⟩
      intro u hu
      have hgu := hTG.2.2.2.2.2.2 u hu.1
      have hCe := hQ'_coord_eq (gamma u) hu.2 ab1 ab2 (z u) a hgu.1
      have hEq_w : (fun w' => atlasCoord C'.phi (C'.Q (gamma u) ab1 ab2 w') a) =ᶠ[𝓝 (z u)]
          (fun w' => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 w') (ref a)) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (hQ'_coord_ev (gamma u) hu.2 ab1 ab2 (z u) a hgu.1)
      refine ⟨hCe.1, by rw [← hCe.2, hgu.2.1], hgu.2.2.1, hgu.2.2.2.1, ?_, ?_⟩
      · intro k; obtain ⟨t, ht⟩ := hgu.2.2.2.2.1 k
        exact ⟨t, by rw [← hEq_w.fderiv_eq]; exact ht⟩
      · intro t; obtain ⟨c, hc⟩ := hgu.2.2.2.2.2 t
        exact ⟨c, by rw [← hEq_w.fderiv_eq]; exact hc⟩
    have hRes := hWp (ref a) zc ab1 ab2 gamma z e f D' Sgr hTG_C u0 hu0' hgu0.1
    refine ⟨hRes.1, hRes.2.1, hRes.2.2.1, ?_⟩
    intro y1 y2 hy1 hy2 hy1_ne hWronsk
    exact hRes.2.2.2 y1 y2
      ⟨hOD', hy1.2.1.mono Set.inter_subset_left, fun u hu => hy1.2.2 u hu.1⟩
      ⟨hOD', hy2.2.1.mono Set.inter_subset_left, fun u hu => hy2.2.2 u hu.1⟩
      hy1_ne hWronsk
  have h0_W_cov : (0 : MPt) ∈ W_cov := mem_of_mem_nhds hW_cov_nhds
  have hC' : IsCalibratedAffineObject Lam C' := by
    refine ⟨hInc', ?_, ?_, hTor', hLift', hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1,
      hC.2.2.2.2.2.2.2.1, ?_, hProj', ?_⟩
    · intro b z2
      obtain ⟨pi, hpi, hR⟩ := hC.2.1 b z2
      refine ⟨pi, hpi, fun ab1 z1 a hIn => ?_⟩
      obtain ⟨lam, hlam⟩ := hR ab1 z1 (ref a) (hQ'_coord_eq 0 h0_W_cov ab1 b (z1, z2) a hIn).1
      exact ⟨lam, fun v => by rw [hSkyKod_eq 0 h0_W_cov v ab1 b (z1, z2) a hIn]; exact hlam v⟩
    · intro ab1 z1
      obtain ⟨lam, hlam, hR⟩ := hC.2.2.1 ab1 z1
      refine ⟨lam, hlam, fun b z2 a hIn => ?_⟩
      obtain ⟨pi, hpi⟩ := hR b z2 (ref a) (hQ'_coord_eq 0 h0_W_cov ab1 b (z1, z2) a hIn).1
      exact ⟨pi, fun v => by rw [hSkyKod_eq 0 h0_W_cov v ab1 b (z1, z2) a hIn]; exact hpi v⟩
    · intro ab1 ab2 z a hIn v w hKer u
      have hEq := hQ'_coord_ev 0 h0_W_cov ab1 ab2 z a hIn
      rw [hEq.fderiv_eq] at hKer
      dsimp only [affineVerticalPairing]
      rw [hSkyKod_eq 0 h0_W_cov u ab1 ab2 z a hIn]
      exact hC.2.2.2.2.2.2.2.2.1 ab1 ab2 z (ref a) (hQ'_coord_eq 0 h0_W_cov ab1 ab2 z a hIn).1 v w hKer u
    · intro g hRec'
      apply hC.2.2.2.2.2.2.2.2.2.2 g
      refine ⟨hRec'.1, ?_⟩
      filter_upwards [hRec'.2, eventually_eventually_nhds.mpr hLift, hW_cov_nhds] with x hRx hLx_ev hx
      have hLx := hLx_ev.self_of_nhds
      refine ⟨hRx.1, hRx.2.1, ?_⟩
      intro ab1 ab2 z i hIn v w hKer u
      obtain ⟨a, haIn', _⟩ := (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).1
      have haIn : AtlasInChart C.O (C.Q x ab1 ab2 z) (ref a) :=
        (hQ'_coord_eq x hx ab1 ab2 z a haIn').1
      let Fa : MPt × (ℂ × ℂ) → P9Pt := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (ref a)
      let Fi : MPt × (ℂ × ℂ) → P9Pt := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
      have hDiff_a : DifferentiableAt ℂ Fa (x, z) :=
        h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hx, trivial⟩ haIn
      have hDiff_i : DifferentiableAt ℂ Fi (x, z) :=
        h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨hx, trivial⟩ hIn
      have hov_ai := h4c1_atlas_in_overlap hAt haIn hIn
      have hov_ia := h4c1_atlas_in_overlap hAt hIn haIn
      have hIn_a_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨hx, trivial⟩ haIn
      have hIn_i_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨hx, trivial⟩ hIn
      have hFa_eq : Fa =ᶠ[𝓝 (x, z)] (fun y => C.phi i (ref a) (Fi y)) := by
        have hMem := hDiff_i.continuousAt.preimage_mem_nhds ((hAt.2.1 i (ref a)).1.mem_nhds hov_ia.1)
        filter_upwards [hIn_i_ev, hMem] with y hyi hym
        exact (hAt.2.2.2.2.2.2.1 (C.Q y.1 ab1 ab2 y.2).1 i (ref a) (C.Q y.1 ab1 ab2 y.2).2 hyi hym).2.symm
      have hPhi_ia_diff : DifferentiableAt ℂ (C.phi i (ref a)) (Fi (x, z)) :=
        (hAt.2.2.2.1 i (ref a)).differentiableAt ((hAt.2.1 i (ref a)).1.mem_nhds hov_ia.1)
      have hKer_a : fderiv ℂ Fa (x, z) (v, w) = 0 := by
        have hfc : fderiv ℂ (fun y => C.phi i (ref a) (Fi y)) (x, z) =
            (fderiv ℂ (C.phi i (ref a)) (Fi (x, z))).comp (fderiv ℂ Fi (x, z)) :=
          fderiv_comp (x, z) hPhi_ia_diff hDiff_i
        rw [hFa_eq.fderiv_eq, hfc, ContinuousLinearMap.comp_apply, hKer, map_zero]
      have hKer_a' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) (x, z) (v, w) = 0 := by
        rw [(hQ'_coord_ev x hx ab1 ab2 z a haIn').fderiv_eq]; exact hKer_a
      have hRec_a := hRx.2.2 ab1 ab2 z a haIn' v w hKer_a' u
      -- Compare skyKod in charts (ref a) and i
      have hFi_x_eq : (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) i) =ᶠ[𝓝 x]
          (fun x' => C.phi (ref a) i (atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a))) := by
        have hMem := (hDiff_a.continuousAt.preimage_mem_nhds ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1))
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hIn_a_ev,
          (continuous_id.prodMk continuous_const).continuousAt.eventually hMem] with x' hx1 hx2
        exact (hAt.2.2.2.2.2.2.1 (C.Q x' ab1 ab2 z).1 (ref a) i (C.Q x' ab1 ab2 z).2 hx1 hx2).2.symm
      have hDiff_ax : DifferentiableAt ℂ (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a)) x := by
        change DifferentiableAt ℂ (Fa ∘ fun x' => (x', z)) x
        exact hDiff_a.comp x (differentiableAt_id.prodMk (differentiableAt_const z))
      have hPhi_ai_diff : DifferentiableAt ℂ (C.phi (ref a) i) (Fa (x, z)) :=
        (hAt.2.2.2.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)
      have hSky_rel : skyKod C.phi C.alpha C.Q x u ab1 ab2 z i =
          C.c (ref a) i (Fa (x, z)) * skyKod C.phi C.alpha C.Q x u ab1 ab2 z (ref a) := by
        dsimp only [skyKod]
        have hfc : fderiv ℂ (fun x' => C.phi (ref a) i (atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a))) x =
            (fderiv ℂ (C.phi (ref a) i) (Fa (x, z))).comp
              (fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (ref a)) x) :=
          fderiv_comp x hPhi_ai_diff hDiff_ax
        rw [hFi_x_eq.fderiv_eq, hfc, ContinuousLinearMap.comp_apply,
          ← hov_ai.2, hCon.2.2.2.2 (ref a) i (Fa (x, z)) hov_ai.1]
      -- Compare fderiv of tau along (v, w) ∈ ker dFa
      have hc_ne : C.c (ref a) i (Fa (x, z)) ≠ 0 := by
        intro h0
        have h1 := hCon.1.2.2 (ref a) i (ref a) (Fa (x, z)) hov_ai.1 (by rw [hov_ai.2]; exact hov_ia.1)
        rw [h0, mul_zero, hCon.1.2.1 (ref a) (Fa (x, z)) ((hAt.2.1 (ref a) i).2 hov_ai.1)] at h1
        exact one_ne_zero h1.symm
      have hLift_ev : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) =ᶠ[𝓝 (x, z)]
          (fun y : MPt × (ℂ × ℂ) =>
            (C.c (ref a) i (Fa y))⁻¹ * C.tau y.1 ab1 ab2 y.2 (ref a) + C.a (ref a) i (Fa y)) := by
        have hLx_prod := (continuous_fst.continuousAt (x := (x, z))).eventually hLx_ev
        filter_upwards [hLx_prod, hIn_a_ev, hIn_i_ev] with y hyL hya hyi
        exact hyL.2.2.2.1 ab1 ab2 y.2 (ref a) i hya hyi
      have hc_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) (x, z) :=
        (((hCon.1.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).comp
          (x, z) hDiff_a).inv hc_ne
      have ha_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.a (ref a) i (Fa y)) (x, z) :=
        ((hTor.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).comp
          (x, z) hDiff_a
      have htau_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) :=
        hLx.1 ab1 ab2 z (ref a) haIn
      have hdc_zero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) (x, z) (v, w) = 0 := by
        have h1 : DifferentiableAt ℂ (fun y : P9Pt => (C.c (ref a) i y)⁻¹) (Fa (x, z)) :=
          ((hCon.1.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)).inv hc_ne
        have h2 := fderiv_comp (x, z) h1 hDiff_a
        change fderiv ℂ ((fun y : P9Pt => (C.c (ref a) i y)⁻¹) ∘ Fa) (x, z) (v, w) = 0
        rw [h2, ContinuousLinearMap.comp_apply, hKer_a, map_zero]
      have hda_zero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.a (ref a) i (Fa y)) (x, z) (v, w) = 0 := by
        have h1 : DifferentiableAt ℂ (C.a (ref a) i) (Fa (x, z)) :=
          (hTor.1 (ref a) i).differentiableAt ((hAt.2.1 (ref a) i).1.mem_nhds hov_ai.1)
        have h2 := fderiv_comp (x, z) h1 hDiff_a
        change fderiv ℂ (C.a (ref a) i ∘ Fa) (x, z) (v, w) = 0
        rw [h2, ContinuousLinearMap.comp_apply, hKer_a, map_zero]
      have hTau_rel : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) =
          (C.c (ref a) i (Fa (x, z)))⁻¹ *
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) (v, w) := by
        have hfd := ((hc_diff.hasFDerivAt.mul htau_diff.hasFDerivAt).add ha_diff.hasFDerivAt).fderiv
        rw [hLift_ev.fderiv_eq]
        change (fderiv ℂ (((fun y : MPt × (ℂ × ℂ) => (C.c (ref a) i (Fa y))⁻¹) *
            fun y => C.tau y.1 ab1 ab2 y.2 (ref a)) + fun y => C.a (ref a) i (Fa y)) (x, z)) (v, w) = _
        rw [hfd]
        simp only [add_apply, smul_apply, smul_eq_mul, hdc_zero, hda_zero]
        ring
      rw [hRec_a]
      dsimp only [affineVerticalPairing]
      rw [hTau_rel, hSky_rel, hSkyKod_eq x hx u ab1 ab2 z a haIn']
      have hMul : (C.c (ref a) i (Fa (x, z)))⁻¹ *
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) (v, w) *
          (C.c (ref a) i (Fa (x, z)) * skyKod C.phi C.alpha C.Q x u ab1 ab2 z (ref a)) =
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (ref a)) (x, z) (v, w) *
          skyKod C.phi C.alpha C.Q x u ab1 ab2 z (ref a) := by
        field_simp [hc_ne]
      exact hMul.symm
  -- Step 7: Build mutually inverse CalibratedAffineHoms h_to : C → C' and h_from : C' → C
  let Vsrc_to : ι → Set P9Pt := fun i =>
    {y ∈ C.U i | ∃ a : κ, y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a}
  let f_to : ι × P9Pt → κ × P9Pt := fun p =>
    if h : ∃ a : κ, p.2 ∈ C.O p.1 (ref a) ∧ C.phi p.1 (ref a) p.2 ∈ U' a then
      (h.choose, C.phi p.1 (ref h.choose) p.2)
    else (a_def, 0)
  let h_to : CalibratedAffineHom ι κ :=
    { base := id
      Vsrc := Vsrc_to
      Vtgt := U'
      f := f_to
      fInv := fun p => (ref p.1, p.2)
      unit := fun i a y => C.c i (ref a) y
      shift := fun i a y => C.a i (ref a) y }
  let h_from : CalibratedAffineHom κ ι :=
    { base := id
      Vsrc := U'
      Vtgt := Vsrc_to
      f := fun p => (ref p.1, p.2)
      fInv := f_to
      unit := fun a i y => C.c (ref a) i y
      shift := fun a i y => C.a (ref a) i y }
  have hOVsrc : ∀ i, IsOpen (Vsrc_to i) := by
    intro i
    have heq : Vsrc_to i = ⋃ a : κ, {y ∈ C.O i (ref a) | C.phi i (ref a) y ∈ U' a} := by
      ext y; simp only [Vsrc_to, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨_, a, ha1, ha2⟩ => ⟨a, ha1, ha2⟩, fun ⟨a, ha1, ha2⟩ => ⟨(hAt.2.1 i (ref a)).2 ha1, a, ha1, ha2⟩⟩
    rw [heq]
    exact isOpen_iUnion fun a =>
      (hAt.2.2.2.1 i (ref a)).continuousOn.isOpen_inter_preimage (hAt.2.1 i (ref a)).1 (hOU' a)
  have hNbhd_C : IsAtlasNbhd C.U C.O C.phi Vsrc_to {p | ∃ ab1 ab2 z, p = C.Q 0 ab1 ab2 z} := by
    refine ⟨fun i => ⟨hOVsrc i, fun _ hy => hy.1⟩, ?_⟩
    rintro p ⟨ab1, ab2, z, rfl⟩
    obtain ⟨a, haIn, haMem⟩ := hCov0 ab1 ab2 z
    refine ⟨(ref a, atlasCoord C.phi (C.Q 0 ab1 ab2 z) (ref a)), ⟨haIn, rfl⟩,
      hSubU' a haMem, a, by rw [(hAt.2.2.1 (ref a)).1]; exact hSubU' a haMem,
      by rw [(hAt.2.2.1 (ref a)).2 _ (hSubU' a haMem)]; exact haMem⟩
  have hNbhd_C' : IsAtlasNbhd C'.U C'.O C'.phi U' {q | ∃ ab1 ab2 z, q = C'.Q 0 ab1 ab2 z} := by
    refine ⟨fun a => ⟨hOU' a, Subset.rfl⟩, ?_⟩
    rintro q ⟨ab1, ab2, z, rfl⟩
    obtain ⟨a, haIn, _⟩ := (hQ'_pt 0 ab1 ab2 z (hW_cov 0 h0_W_cov ab1 ab2 z)).1
    exact ⟨(a, atlasCoord C'.phi (C'.Q 0 ab1 ab2 z) a), ⟨haIn, rfl⟩,
      (hAt'.2.1 a (C'.Q 0 ab1 ab2 z).1).2 (hAt'.2.2.2.2.1 _ _ haIn)⟩
  have hf_to_char : ∀ (i : ι) (y : P9Pt), y ∈ Vsrc_to i →
      (∀ a : κ, AtlasInChart C'.O (f_to (i, y)) a ↔
        y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a) ∧
      (∀ a : κ, AtlasInChart C'.O (f_to (i, y)) a →
        atlasCoord C'.phi (f_to (i, y)) a = C.phi i (ref a) y) ∧
      AtlasSame C.O C.phi (i, y) (ref (f_to (i, y)).1, (f_to (i, y)).2) ∧
      (f_to (i, y)).2 ∈ U' (f_to (i, y)).1 := by
    intro i y hy
    have hEx : ∃ a : κ, y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a := hy.2
    let a0 : κ := hEx.choose
    have ha0 := hEx.choose_spec
    have hfeq : f_to (i, y) = (a0, C.phi i (ref a0) y) := by simp only [f_to, dite_eq_left hEx]; rfl
    have hIff : ∀ a : κ, AtlasInChart C'.O (f_to (i, y)) a ↔
        y ∈ C.O i (ref a) ∧ C.phi i (ref a) y ∈ U' a := by
      intro a; rw [hfeq]
      constructor
      · intro hIn
        have hc := hAt.2.2.2.2.2.2.1 i (ref a0) (ref a) y ha0.1 hIn.1
        exact ⟨hc.1, by rw [← hc.2]; exact hIn.2.2⟩
      · rintro ⟨h1, h2⟩
        have hov := h4c1_atlas_in_overlap hAt (p := (i, y)) ha0.1 h1
        dsimp only [atlasCoord] at hov
        exact ⟨hov.1, ha0.2, by rw [hov.2]; exact h2⟩
    refine ⟨hIff, fun a hIn => ?_, by rw [hfeq]; exact ⟨ha0.1, rfl⟩, by rw [hfeq]; exact ha0.2⟩
    have h1 := ((hIff a).mp hIn).1
    rw [hfeq]; dsimp only [atlasCoord, C']
    exact (h4c1_atlas_in_overlap hAt (p := (i, y)) ha0.1 h1).2
  have hMap_to : IsAtlasMapOn C.O C.phi C'.O C'.phi Vsrc_to f_to := by
    refine ⟨fun p q hp hq hS => ?_, fun p hp => ?_⟩
    · have hpC := hf_to_char p.1 p.2 hp
      have hqC := hf_to_char q.1 q.2 hq
      have hS1 := h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hpC.2.2.1)
        (h4c1_atlas_same_trans hAt hS hqC.2.2.1)
      exact ⟨⟨hS1.1, hpC.2.2.2, by rw [hS1.2]; exact hqC.2.2.2⟩, hS1.2⟩
    · obtain ⟨a, ha1, ha2⟩ := hp.2
      refine ⟨a, ?_, ?_⟩
      · have hO_ia : IsOpen {y ∈ C.O p.1 (ref a) | C.phi p.1 (ref a) y ∈ U' a} :=
          (hAt.2.2.2.1 p.1 (ref a)).continuousOn.isOpen_inter_preimage (hAt.2.1 p.1 (ref a)).1 (hOU' a)
        filter_upwards [hO_ia.mem_nhds ⟨ha1, ha2⟩] with y hy
        have hyV : y ∈ Vsrc_to p.1 := ⟨(hAt.2.1 p.1 (ref a)).2 hy.1, a, hy⟩
        exact ((hf_to_char p.1 y hyV).1 a).mpr hy
      · have hO_ia : IsOpen {y ∈ C.O p.1 (ref a) | C.phi p.1 (ref a) y ∈ U' a} :=
          (hAt.2.2.2.1 p.1 (ref a)).continuousOn.isOpen_inter_preimage (hAt.2.1 p.1 (ref a)).1 (hOU' a)
        have hDiff : DifferentiableAt ℂ (C.phi p.1 (ref a)) p.2 :=
          (hAt.2.2.2.1 p.1 (ref a)).differentiableAt ((hAt.2.1 p.1 (ref a)).1.mem_nhds ha1)
        refine hDiff.congr_of_eventuallyEq ?_
        filter_upwards [hO_ia.mem_nhds ⟨ha1, ha2⟩] with y hy
        have hyV : y ∈ Vsrc_to p.1 := ⟨(hAt.2.1 p.1 (ref a)).2 hy.1, a, hy⟩
        exact (hf_to_char p.1 y hyV).2.1 a (((hf_to_char p.1 y hyV).1 a).mpr hy)
  have hMap_from : IsAtlasMapOn C'.O C'.phi C.O C.phi U' (fun p => (ref p.1, p.2)) := by
    refine ⟨fun p q _ _ hS => ⟨hS.1.1, hS.2⟩, fun p hp => ⟨ref p.1, ?_, ?_⟩⟩
    · filter_upwards [(hOU' p.1).mem_nhds hp] with y hy
      change y ∈ C.O (ref p.1) (ref p.1); rw [(hAt.2.2.1 (ref p.1)).1]; exact hSubU' p.1 hy
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(hOU' p.1).mem_nhds hp] with y hy
      exact (hAt.2.2.1 (ref p.1)).2 y (hSubU' p.1 hy)
  have hMapsTo_to_iff : ∀ (p : ι × P9Pt) (q : κ × P9Pt),
      AtlasMapsTo C.O C.phi C'.O C'.phi Vsrc_to f_to p q ↔
        ∃ a y, y ∈ U' a ∧ AtlasSame C.O C.phi p (ref a, y) ∧ AtlasSame C'.O C'.phi (a, y) q := by
    intro p q; constructor
    · rintro ⟨p0, hSp, hp0V, hSq⟩
      have hC0 := hf_to_char p0.1 p0.2 hp0V
      exact ⟨(f_to p0).1, (f_to p0).2, hC0.2.2.2,
        h4c1_atlas_same_trans hAt hSp hC0.2.2.1, hSq⟩
    · rintro ⟨a, y, hyU, hSp, hSq⟩
      have hyV : y ∈ Vsrc_to (ref a) :=
        ⟨hSubU' a hyU, a, by rw [(hAt.2.2.1 (ref a)).1]; exact hSubU' a hyU,
          by rw [(hAt.2.2.1 (ref a)).2 _ (hSubU' a hyU)]; exact hyU⟩
      have hC0 := hf_to_char (ref a) y hyV
      have hSame_f : AtlasSame C'.O C'.phi (f_to (ref a, y)) (a, y) := by
        have hIn : AtlasInChart C'.O (f_to (ref a, y)) a :=
          (hC0.1 a).mpr ⟨by rw [(hAt.2.2.1 (ref a)).1]; exact hSubU' a hyU,
            by rw [(hAt.2.2.1 (ref a)).2 _ (hSubU' a hyU)]; exact hyU⟩
        exact ⟨hIn, by change atlasCoord C'.phi (f_to (ref a, y)) a = y; rw [hC0.2.1 a hIn, (hAt.2.2.1 (ref a)).2 _ (hSubU' a hyU)]⟩
      exact ⟨(ref a, y), hSp, hyV, h4c1_atlas_same_trans hAt' hSame_f hSq⟩
  have hMapsTo_from_iff : ∀ (q : κ × P9Pt) (p : ι × P9Pt),
      AtlasMapsTo C'.O C'.phi C.O C.phi U' (fun r => (ref r.1, r.2)) q p ↔
        ∃ a y, y ∈ U' a ∧ AtlasSame C.O C.phi p (ref a, y) ∧ AtlasSame C'.O C'.phi (a, y) q := by
    intro q p; constructor
    · rintro ⟨q0, hSq, hq0U, hSp⟩
      exact ⟨q0.1, q0.2, hq0U, h4c1_atlas_same_symm hAt hSp, h4c1_atlas_same_symm hAt' hSq⟩
    · rintro ⟨a, y, hyU, hSp, hSq⟩
      exact ⟨(a, y), h4c1_atlas_same_symm hAt' hSq, hyU, h4c1_atlas_same_symm hAt hSp⟩
  have hCmp_to : IsCalibratedAffineComparison C C' h_to := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd_C, hNbhd_C', hMap_to, hMap_from,
      fun p q h => (hMapsTo_from_iff q p).mpr ((hMapsTo_to_iff p q).mp h),
      fun p q h => (hMapsTo_to_iff p q).mpr ((hMapsTo_from_iff q p).mp h),
      fun i a => ⟨(hCon.1.1 i (ref a)).mono fun y hy => ((hf_to_char i y hy.1).1 a).mp hy.2 |>.1,
        (hTor.1 i (ref a)).mono fun y hy => ((hf_to_char i y hy.1).1 a).mp hy.2 |>.1⟩,
      fun i y a hy hIn => ?_, fun i i2 a a2 y y2 hy hy2 hS hIn1 hIn2 => ?_, ?_⟩
    · have hya := ((hf_to_char i y hy).1 a).mp hIn
      have hc_ne : C.c i (ref a) y ≠ 0 := by
        intro h0
        have h1 := hCon.1.2.2 i (ref a) i y hya.1 (hAt.2.2.2.2.1 _ _ hya.1)
        rw [h0, mul_zero, hCon.1.2.1 i y hy.1] at h1; exact one_ne_zero h1.symm
      refine ⟨hc_ne, fun w => ?_⟩
      have hO_ia : IsOpen {y' ∈ C.O i (ref a) | C.phi i (ref a) y' ∈ U' a} :=
        (hAt.2.2.2.1 i (ref a)).continuousOn.isOpen_inter_preimage (hAt.2.1 i (ref a)).1 (hOU' a)
      have hEq : (fun y' => atlasCoord C'.phi (f_to (i, y')) a) =ᶠ[𝓝 y] C.phi i (ref a) := by
        filter_upwards [hO_ia.mem_nhds hya] with y' hy'
        have hy'V : y' ∈ Vsrc_to i := ⟨(hAt.2.1 i (ref a)).2 hy'.1, a, hy'⟩
        exact (hf_to_char i y' hy'V).2.1 a (((hf_to_char i y' hy'V).1 a).mpr hy')
      dsimp only [h_to, C']
      rw [(hf_to_char i y hy).2.1 a hIn, hEq.fderiv_eq]
      exact hCon.2.2.2.2 i (ref a) y hya.1 w
    · have hya1 := ((hf_to_char i y hy).1 a).mp hIn1
      have hya2 := ((hf_to_char i2 y2 hy2).1 a2).mp hIn2
      have hCoord1 : atlasCoord C'.phi (f_to (i, y)) a = C.phi i (ref a) y :=
        (hf_to_char i y hy).2.1 a hIn1
      have hC12 : C.phi i i2 y = y2 := hS.2
      have hCoc_c1 := hCon.1.2.2 i i2 (ref a2) y hS.1 (by rw [hC12]; exact hya2.1)
      have hO_aa2 : C.phi i (ref a) y ∈ C.O (ref a) (ref a2) := by
        have h1 := hAt.2.2.2.2.1 i (ref a) hya1.1
        have h2 := hAt.2.2.2.2.2.1 i (ref a) y hya1.1
        have h3 : y ∈ C.O i (ref a2) := (hAt.2.2.2.2.2.2.1 i i2 (ref a2) y hS.1 (by rw [hC12]; exact hya2.1)).1
        exact (hAt.2.2.2.2.2.2.1 (ref a) i (ref a2) _ h1 (by rw [h2]; exact h3)).1
      have hCoc_c2 := hCon.1.2.2 i (ref a) (ref a2) y hya1.1 hO_aa2
      have hCoc_a1 := hTor.2.2 i i2 (ref a2) y hS.1 (by rw [hC12]; exact hya2.1)
      have hCoc_a2 := hTor.2.2 i (ref a) (ref a2) y hya1.1 hO_aa2
      dsimp only [h_to, C']; rw [hCoord1]; rw [hC12] at hCoc_c1 hCoc_a1
      exact ⟨by rw [hCoc_c1, ← hCoc_c2], by rw [add_comm] at hCoc_a1 hCoc_a2; rw [← hCoc_a1, hCoc_a2]⟩
    · filter_upwards [hW_cov_nhds, hLift] with x hx hLx
      refine ⟨fun a z1 => (a, z1), fun b z2 => (b, z2), fun ab1 ab2 z => ?_⟩
      obtain ⟨a0, ha0In, ha0S⟩ := (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).1
      have ha0U : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0 ∈ U' a0 :=
        (hAt'.2.1 a0 (C'.Q x ab1 ab2 z).1).2 (hAt'.2.2.2.2.1 _ _ ha0In)
      refine ⟨(hMapsTo_to_iff _ _).mpr ⟨a0, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0, ha0U,
        h4c1_atlas_same_symm hAt ha0S, h4c1_atlas_same_symm hAt' ⟨ha0In, rfl⟩⟩, ?_⟩
      intro i a hi; dsimp only; intro _ _ haIn
      exact hLx.2.2.2.1 ab1 ab2 z i (ref a) hi (hQ'_coord_eq x hx ab1 ab2 z a haIn).1
  have hCmp_from : IsCalibratedAffineComparison C' C h_from := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd_C', hNbhd_C, hMap_from, hMap_to,
      fun q p h => (hMapsTo_to_iff p q).mpr ((hMapsTo_from_iff q p).mp h),
      fun q p h => (hMapsTo_from_iff q p).mpr ((hMapsTo_to_iff p q).mp h),
      fun a i => ⟨(hCon.1.1 (ref a) i).mono fun _ hy => hy.2,
        (hTor.1 (ref a) i).mono fun _ hy => hy.2⟩,
      fun a y i hy hIn => ?_, fun a a2 i i2 y y2 hy hy2 hS hIn1 hIn2 => ?_, ?_⟩
    · have hc_ne : C.c (ref a) i y ≠ 0 := by
        intro h0
        have h1 := hCon.1.2.2 (ref a) i (ref a) y hIn (hAt.2.2.2.2.1 _ _ hIn)
        rw [h0, mul_zero, hCon.1.2.1 (ref a) y (hSubU' a hy)] at h1; exact one_ne_zero h1.symm
      refine ⟨hc_ne, fun w => ?_⟩
      dsimp only [h_from, atlasCoord, C']
      exact hCon.2.2.2.2 (ref a) i y hIn w
    · have hS_C : AtlasSame C.O C.phi (ref a, y) (ref a2, y2) := ⟨hS.1.1, hS.2⟩
      have hCoc_c1 := hCon.1.2.2 (ref a) (ref a2) i2 y hS_C.1 (by rw [hS_C.2]; exact hIn2)
      have hO_ii2 : C.phi (ref a) i y ∈ C.O i i2 := by
        have h1 := hAt.2.2.2.2.1 (ref a) i hIn1
        have h2 := hAt.2.2.2.2.2.1 (ref a) i y hIn1
        have h3 : y ∈ C.O (ref a) i2 := (hAt.2.2.2.2.2.2.1 (ref a) (ref a2) i2 y hS_C.1 (by rw [hS_C.2]; exact hIn2)).1
        exact (hAt.2.2.2.2.2.2.1 i (ref a) i2 _ h1 (by rw [h2]; exact h3)).1
      have hCoc_c2 := hCon.1.2.2 (ref a) i i2 y hIn1 hO_ii2
      have hCoc_a1 := hTor.2.2 (ref a) (ref a2) i2 y hS_C.1 (by rw [hS_C.2]; exact hIn2)
      have hCoc_a2 := hTor.2.2 (ref a) i i2 y hIn1 hO_ii2
      dsimp only [h_from, atlasCoord, C']; rw [hS_C.2] at hCoc_c1 hCoc_a1
      exact ⟨by rw [hCoc_c1, ← hCoc_c2], by rw [add_comm] at hCoc_a1 hCoc_a2; rw [← hCoc_a1, hCoc_a2]⟩
    · filter_upwards [hW_cov_nhds, hLift] with x hx hLx
      refine ⟨fun a z1 => (a, z1), fun b z2 => (b, z2), fun ab1 ab2 z => ?_⟩
      obtain ⟨a0, ha0In, ha0S⟩ := (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).1
      have ha0U : atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0 ∈ U' a0 :=
        (hAt'.2.1 a0 (C'.Q x ab1 ab2 z).1).2 (hAt'.2.2.2.2.1 _ _ ha0In)
      refine ⟨(hMapsTo_from_iff _ _).mpr ⟨a0, atlasCoord C'.phi (C'.Q x ab1 ab2 z) a0, ha0U,
        h4c1_atlas_same_symm hAt ha0S, h4c1_atlas_same_symm hAt' ⟨ha0In, rfl⟩⟩, ?_⟩
      intro a i haIn; dsimp only; intro _ _ hiIn
      dsimp only [h_from, C']; rw [(hQ'_coord_eq x hx ab1 ab2 z a haIn).2]
      exact hLx.2.2.2.1 ab1 ab2 z (ref a) i (hQ'_coord_eq x hx ab1 ab2 z a haIn).1 hiIn
  -- Step 8: Germ equivalence of h_from ∘ h_to and h_to ∘ h_from with idCalibratedAffineHom
  have hGerm_C : CalibratedAffineComparisonGermEq C C
      (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C) := by
    refine ⟨Filter.EventuallyEq.rfl, Vsrc_to, hNbhd_C, fun p ⟨p0, hSp, hp0V⟩ => ?_,
      fun p q ⟨p0, hSp, hp0V⟩ => ?_, fun i i2 j y y2 hy1 hy2 _ hS hIn1 hIn2 => ?_⟩
    · have hC0 := hf_to_char p0.1 p0.2 hp0V
      have hInV : p0.2 ∈ (h4CompAffHom C' h_to h_from).Vsrc p0.1 :=
        ⟨hp0V, (f_to p0).1, by rw [AtlasInChart, (hAt'.2.2.1 _).1]; exact hC0.2.2.2,
          by dsimp only [atlasCoord]; rw [(hAt'.2.2.1 _).2 _ hC0.2.2.2]; exact hC0.2.2.2⟩
      exact ⟨⟨p0, hSp, hInV⟩, ⟨p0, hSp, hp0V.1⟩⟩
    · constructor
      · rintro ⟨r0, hSr, hr0V, hSq⟩
        have hEx : ∃ a : κ, AtlasInChart C'.O (f_to r0) a ∧
            atlasCoord C'.phi (f_to r0) a ∈ U' a := hr0V.2
        have hfeq : (h4CompAffHom C' h_to h_from).f r0 =
            (ref hEx.choose, atlasCoord C'.phi (f_to r0) hEx.choose) := by
          dsimp only [h4CompAffHom, h_to, h_from]; rw [dite_eq_left hEx]
        rw [hfeq] at hSq
        have hC0 := hf_to_char r0.1 r0.2 hr0V.1
        have hCoord := hC0.2.1 hEx.choose hEx.choose_spec.1
        have hIn_r := ((hC0.1 hEx.choose).mp hEx.choose_spec.1).1
        rw [hCoord] at hSq
        have hSame_r : AtlasSame C.O C.phi r0 (ref hEx.choose, C.phi r0.1 (ref hEx.choose) r0.2) :=
          ⟨hIn_r, rfl⟩
        exact ⟨p0, hSp, hp0V.1, h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hSp)
          (h4c1_atlas_same_trans hAt hSr (h4c1_atlas_same_trans hAt hSame_r hSq))⟩
      · rintro ⟨r0, hSr, _, hSq⟩
        have hC0 := hf_to_char p0.1 p0.2 hp0V
        have hEx : ∃ a : κ, AtlasInChart C'.O (f_to p0) a ∧
            atlasCoord C'.phi (f_to p0) a ∈ U' a :=
          ⟨(f_to p0).1, by rw [AtlasInChart, (hAt'.2.2.1 _).1]; exact hC0.2.2.2,
            by dsimp only [atlasCoord]; rw [(hAt'.2.2.1 _).2 _ hC0.2.2.2]; exact hC0.2.2.2⟩
        have hfeq : (h4CompAffHom C' h_to h_from).f p0 =
            (ref hEx.choose, atlasCoord C'.phi (f_to p0) hEx.choose) := by
          dsimp only [h4CompAffHom, h_to, h_from]; rw [dite_eq_left hEx]
        have hCoord := hC0.2.1 hEx.choose hEx.choose_spec.1
        have hIn_p := ((hC0.1 hEx.choose).mp hEx.choose_spec.1).1
        have hSame_fp : AtlasSame C.O C.phi ((h4CompAffHom C' h_to h_from).f p0) p0 := by
          rw [hfeq, hCoord]; exact h4c1_atlas_same_symm hAt ⟨hIn_p, rfl⟩
        exact ⟨p0, hSp, ⟨hp0V, hEx⟩, h4c1_atlas_same_trans hAt hSame_fp
          (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hSp) (h4c1_atlas_same_trans hAt hSr hSq))⟩
    · have hEx : ∃ a : κ, AtlasInChart C'.O (f_to (i, y)) a ∧
          atlasCoord C'.phi (f_to (i, y)) a ∈ U' a := hy1.2
      let a := hEx.choose
      have ha := hEx.choose_spec
      have hC0 := hf_to_char i y hy1.1
      have hCoord : atlasCoord C'.phi (f_to (i, y)) a = C.phi i (ref a) y := hC0.2.1 a ha.1
      have hya : y ∈ C.O i (ref a) := ((hC0.1 a).mp ha.1).1
      have hIn1' : C.phi i (ref a) y ∈ C.O (ref a) j := by
        have hfeq : (h4CompAffHom C' h_to h_from).f (i, y) = (ref a, C.phi i (ref a) y) := by
          dsimp only [h4CompAffHom, h_to, h_from]; rw [dite_eq_left hEx, hCoord]
        rw [hfeq] at hIn1; exact hIn1
      have hCoc_c1 := hCon.1.2.2 i i2 j y hS.1 (by rw [hS.2]; exact hIn2)
      have hCoc_c2 := hCon.1.2.2 i (ref a) j y hya hIn1'
      have hCoc_a1 := hTor.2.2 i i2 j y hS.1 (by rw [hS.2]; exact hIn2)
      have hCoc_a2 := hTor.2.2 i (ref a) j y hya hIn1'
      dsimp only [h4CompAffHom, idCalibratedAffineHom, h_to, h_from]
      simp only [dite_eq_left hEx]; rw [hCoord]; rw [hS.2] at hCoc_c1 hCoc_a1
      exact ⟨by rw [hCoc_c1, ← hCoc_c2], by rw [add_comm] at hCoc_a1 hCoc_a2; rw [← hCoc_a1, hCoc_a2]⟩
  have hGerm_C' : CalibratedAffineComparisonGermEq C' C'
      (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C') := by
    refine ⟨Filter.EventuallyEq.rfl, U', hNbhd_C', fun p ⟨p0, hSp, hp0U⟩ => ?_,
      fun p q ⟨p0, hSp, hp0U⟩ => ?_, fun a a2 b y y2 hy1 hy2 _ hS hIn1 hIn2 => ?_⟩
    · have hp0V : p0.2 ∈ Vsrc_to (ref p0.1) :=
        ⟨hSubU' p0.1 hp0U, p0.1, by rw [(hAt.2.2.1 (ref p0.1)).1]; exact hSubU' p0.1 hp0U,
          by rw [(hAt.2.2.1 (ref p0.1)).2 _ (hSubU' p0.1 hp0U)]; exact hp0U⟩
      have hEx : ∃ i : ι, AtlasInChart C.O (ref p0.1, p0.2) i ∧
          atlasCoord C.phi (ref p0.1, p0.2) i ∈ Vsrc_to i :=
        ⟨ref p0.1, by rw [AtlasInChart, (hAt.2.2.1 _).1]; exact hSubU' p0.1 hp0U,
          by dsimp only [atlasCoord]; rw [(hAt.2.2.1 _).2 _ (hSubU' p0.1 hp0U)]; exact hp0V⟩
      exact ⟨⟨p0, hSp, hp0U, hEx⟩, ⟨p0, hSp, hp0U⟩⟩
    · constructor
      · rintro ⟨r0, hSr, hr0V, hSq⟩
        have hEx := hr0V.2
        have hfeq : (h4CompAffHom C h_from h_to).f r0 =
            f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose) := by
          dsimp only [h4CompAffHom, h_from, h_to]; rw [dite_eq_left hEx]
        rw [hfeq] at hSq
        have hC0 := hf_to_char hEx.choose (atlasCoord C.phi (ref r0.1, r0.2) hEx.choose) hEx.choose_spec.2
        have hSame_C : AtlasSame C.O C.phi (ref r0.1, r0.2)
            (ref (f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)).1,
              (f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)).2) :=
          h4c1_atlas_same_trans hAt (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame C.O C.phi (ref r0.1, r0.2) (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)) hC0.2.2.1
        have hSame_r : AtlasSame C'.O C'.phi r0
            (f_to (hEx.choose, atlasCoord C.phi (ref r0.1, r0.2) hEx.choose)) :=
          ⟨⟨hSame_C.1, hr0V.1, by rw [hSame_C.2]; exact hC0.2.2.2⟩, hSame_C.2⟩
        exact ⟨p0, hSp, hp0U, h4c1_atlas_same_trans hAt' (h4c1_atlas_same_symm hAt' hSp)
          (h4c1_atlas_same_trans hAt' hSr (h4c1_atlas_same_trans hAt' hSame_r hSq))⟩
      · rintro ⟨r0, hSr, _, hSq⟩
        have hp0V : p0.2 ∈ Vsrc_to (ref p0.1) :=
          ⟨hSubU' p0.1 hp0U, p0.1, by rw [(hAt.2.2.1 (ref p0.1)).1]; exact hSubU' p0.1 hp0U,
            by rw [(hAt.2.2.1 (ref p0.1)).2 _ (hSubU' p0.1 hp0U)]; exact hp0U⟩
        have hEx : ∃ i : ι, AtlasInChart C.O (ref p0.1, p0.2) i ∧
            atlasCoord C.phi (ref p0.1, p0.2) i ∈ Vsrc_to i :=
          ⟨ref p0.1, by rw [AtlasInChart, (hAt.2.2.1 _).1]; exact hSubU' p0.1 hp0U,
            by dsimp only [atlasCoord]; rw [(hAt.2.2.1 _).2 _ (hSubU' p0.1 hp0U)]; exact hp0V⟩
        have hfeq : (h4CompAffHom C h_from h_to).f p0 =
            f_to (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose) := by
          dsimp only [h4CompAffHom, h_from, h_to]; rw [dite_eq_left hEx]
        have hC0 := hf_to_char hEx.choose (atlasCoord C.phi (ref p0.1, p0.2) hEx.choose) hEx.choose_spec.2
        have hSame_C : AtlasSame C.O C.phi (ref p0.1, p0.2)
            (ref (f_to (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose)).1,
              (f_to (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose)).2) :=
          h4c1_atlas_same_trans hAt (⟨hEx.choose_spec.1, rfl⟩ : AtlasSame C.O C.phi (ref p0.1, p0.2) (hEx.choose, atlasCoord C.phi (ref p0.1, p0.2) hEx.choose)) hC0.2.2.1
        have hSame_fp : AtlasSame C'.O C'.phi ((h4CompAffHom C h_from h_to).f p0) p0 := by
          rw [hfeq]; exact h4c1_atlas_same_symm hAt' ⟨⟨hSame_C.1, hp0U, by rw [hSame_C.2]; exact hC0.2.2.2⟩, hSame_C.2⟩
        exact ⟨p0, hSp, ⟨hp0U, hEx⟩, h4c1_atlas_same_trans hAt' hSame_fp
          (h4c1_atlas_same_trans hAt' (h4c1_atlas_same_symm hAt' hSp) (h4c1_atlas_same_trans hAt' hSr hSq))⟩
    · have hEx : ∃ j : ι, AtlasInChart C.O (ref a, y) j ∧ atlasCoord C.phi (ref a, y) j ∈ Vsrc_to j := hy1.2
      let i := hEx.choose
      have hi := hEx.choose_spec
      have hC0 := hf_to_char i (atlasCoord C.phi (ref a, y) i) hi.2
      have hIn1' : atlasCoord C.phi (ref a, y) i ∈ C.O i (ref b) := by
        have hfeq : (h4CompAffHom C h_from h_to).f (a, y) = f_to (i, atlasCoord C.phi (ref a, y) i) := by
          dsimp only [h4CompAffHom, h_from, h_to]; rw [dite_eq_left hEx]
        rw [hfeq] at hIn1; exact ((hC0.1 b).mp hIn1).1
      have hCoc_c1 := hCon.1.2.2 (ref a) (ref a2) (ref b) y hS.1.1 (by rw [hS.2]; exact hIn2.1)
      have hCoc_c2 := hCon.1.2.2 (ref a) i (ref b) y hi.1 hIn1'
      have hCoc_a1 := hTor.2.2 (ref a) (ref a2) (ref b) y hS.1.1 (by rw [hS.2]; exact hIn2.1)
      have hCoc_a2 := hTor.2.2 (ref a) i (ref b) y hi.1 hIn1'
      dsimp only [h4CompAffHom, idCalibratedAffineHom, h_from, h_to, C']
      simp only [dite_eq_left hEx]; rw [hS.2] at hCoc_c1 hCoc_a1
      exact ⟨by rw [hCoc_c1, ← hCoc_c2]; rfl, by rw [add_comm] at hCoc_a1 hCoc_a2; rw [← hCoc_a1, hCoc_a2]; rfl⟩
  exact ⟨C', h_to, h_from, hC', fun hD a y hy w => hD (ref a) y (hSubU' a hy) w,
    rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, rfl, rfl, hQ'_hol, hSkyAt', hQ'_coord_eq,
    fun x hx ab1 ab2 z =>
      ⟨(hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).1,
       (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).2.2,
       (hQ'_pt x ab1 ab2 z (hW_cov x hx ab1 ab2 z)).2.1⟩,
    rfl, rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, hMapsTo_to_iff,
    hCmp_to, hCmp_from, hGerm_C, hGerm_C'⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
