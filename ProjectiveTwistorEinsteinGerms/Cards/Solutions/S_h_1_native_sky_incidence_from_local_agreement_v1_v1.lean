module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_sky_incidence_from_local_agreement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts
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



set_option maxHeartbeats 1700000 in
theorem S_h_1_native_sky_incidence_from_local_agreement_v1_v1 : T_h_1_native_sky_incidence_from_local_agreement_v1 := by
  intro ι C U O Q hC hAt' hCon' hhol hEq
  classical
  refine ⟨hAt',hCon',hhol,?_⟩
  let C' : CalibratedAffineTuple ι := { C with U := U, O := O, Q := Q }
  have hAt := hC.1
  have hCon := hC.2.1
  obtain ⟨W_hol,hW_hol_nhds,hQ_hol⟩ := hC.2.2.1
  obtain ⟨W',hW',hQ'_hol⟩ := hhol
  obtain ⟨W_cov,hW_sub,hW_cov_open,h0⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hW_hol_nhds (Filter.inter_mem hW' (Filter.inter_mem hEq hC.2.2.2)))
  have hW_cov_nhds := hW_cov_open.mem_nhds h0
  have hQ'_coord_eq : ∀ x ∈ W_cov, ∀ b d z i, AtlasInChart C'.O (C'.Q x b d z) i →
      AtlasInChart C.O (C.Q x b d z) i ∧
      atlasCoord C'.phi (C'.Q x b d z) i = atlasCoord C.phi (C.Q x b d z) i :=
    fun _ hx => (hW_sub hx).2.2.1.2
  have hW_cov : ∀ x ∈ W_cov, ∀ b d z, ∃ i,
      AtlasInChart C.O (C.Q x b d z) i ∧ AtlasInChart C'.O (C'.Q x b d z) i := by
    intro x hx b d z
    obtain ⟨i,hi,_⟩ := hQ'_hol b d (x,z) ⟨(hW_sub hx).2.1,trivial⟩
    have hi' : AtlasInChart C'.O (C'.Q x b d z) i := hi.self_of_nhds
    exact ⟨i,(hQ'_coord_eq x hx b d z i hi').1,hi'⟩
  have hQ'_coord_ev : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : ι),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) =ᶠ[𝓝 (x, z)]
        (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) a) := by
    intro x hx ab1 ab2 z a hIn
    have hIn_ev := h4c1_atlas_inChart_open hAt' (hQ'_hol ab1 ab2) (y := (x, z)) ⟨(hW_sub hx).2.1, trivial⟩ hIn
    have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W_cov :=
      continuous_fst.continuousAt.eventually (hW_cov_open.mem_nhds hx)
    filter_upwards [hW_ev, hIn_ev] with p hpW hpIn
    exact (hQ'_coord_eq p.1 hpW ab1 ab2 p.2 a hpIn).2
  have hSkyKod_eq : ∀ x ∈ W_cov, ∀ v (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : ι),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      skyKod C'.phi C'.alpha C'.Q x v ab1 ab2 z a =
        skyKod C.phi C.alpha C.Q x v ab1 ab2 z a := by
    intro x hx v ab1 ab2 z a hIn
    have hEq_x : (fun x' => atlasCoord C'.phi (C'.Q x' ab1 ab2 z) a) =ᶠ[𝓝 x]
        (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) a) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hQ'_coord_ev x hx ab1 ab2 z a hIn)
    dsimp only [skyKod]
    rw [(hQ'_coord_eq x hx ab1 ab2 z a hIn).2, hEq_x.fderiv_eq]

  filter_upwards [hW_cov_nhds] with x hx
  change IsSkyAt C'.O C'.phi C'.alpha C'.c C'.Q x
  have hSx : IsSkyAt C.O C.phi C.alpha C.c C.Q x := (hW_sub hx).2.2.2
  have hsame : ∀ a b z, AtlasSame C.O C.phi (C.Q x a b z) (C'.Q x a b z) := by
    intro a b z
    let i := (C'.Q x a b z).1
    obtain ⟨j,_,hj⟩ := hW_cov x hx a b z
    have h0' : (C'.Q x a b z).2 ∈ U i := (hAt'.2.1 i j).2 hj
    have hi : AtlasInChart C'.O (C'.Q x a b z) i := by
      change (C'.Q x a b z).2 ∈ O i i
      rwa [(hAt'.2.2.1 i).1]
    have hh := hQ'_coord_eq x hx a b z i hi
    exact ⟨hh.1,hh.2.symm.trans ((hAt'.2.2.1 i).2 _ h0')⟩
  have hSame'_iff : ∀ a b z c d w,
      AtlasSame C'.O C'.phi (C'.Q x a b z) (C'.Q x c d w) ↔
      AtlasSame C.O C.phi (C.Q x a b z) (C.Q x c d w) := by
    intro a b z c d w
    constructor
    · intro he
      have h : AtlasSame C.O C.phi (C.Q x a b z) (C'.Q x c d w) := by
        have hi := hQ'_coord_eq x hx a b z (C'.Q x c d w).1 he.1
        exact ⟨hi.1, hi.2.symm.trans he.2⟩
      exact h4c1_atlas_same_trans hAt h (h4c1_atlas_same_symm hAt (hsame c d w))
    · intro he
      exact (hW_sub hx).2.2.1.1 a b z c d w (hSx.2.1.1 a b z c d w he)
  refine ⟨fun a b z a' b' z' hp => (hSame'_iff a b z a' b' z').mpr (hSx.1 a b z a' b' z' hp),
    ⟨fun a b z a' b' z' hs => hSx.2.1.1 a b z a' b' z' ((hSame'_iff a b z a' b' z').mp hs),
     fun a b z j hIn => ?_⟩,
    fun a b z j hIn w => ?_, ?_, ?_, ?_, fun a b z j hIn => ?_⟩
  · have hEq_z : (fun z' => atlasCoord C'.phi (C'.Q x a b z') j) =ᶠ[𝓝 z]
        (fun z' => atlasCoord C.phi (C.Q x a b z') j) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hQ'_coord_ev x hx a b z j hIn)
    rw [hEq_z.fderiv_eq]; exact hSx.2.1.2 a b z j (hQ'_coord_eq x hx a b z j hIn).1
  · have hEq_z : (fun z' => atlasCoord C'.phi (C'.Q x a b z') j) =ᶠ[𝓝 z]
        (fun z' => atlasCoord C.phi (C.Q x a b z') j) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hQ'_coord_ev x hx a b z j hIn)
    dsimp only [C']; rw [(hQ'_coord_eq x hx a b z j hIn).2, hEq_z.fderiv_eq]
    exact hSx.2.2.1 a b z j (hQ'_coord_eq x hx a b z j hIn).1 w
  · obtain ⟨s, hs, hsnz⟩ := hSx.2.2.2.1
    refine ⟨fun a b z j => s a b z j, ⟨?_, ?_, ?_, ?_⟩, fun a b z j hIn =>
      hsnz a b z j (hQ'_coord_eq x hx a b z j hIn).1⟩
    · intro a b j
      exact (hs.1 a b j).mono fun z hz => (hQ'_coord_eq x hx a b z j hz).1
    · intro a b z i j hi hj
      dsimp only [C']; rw [(hQ'_coord_eq x hx a b z i hi).2]
      exact hs.2.1 a b z i j (hQ'_coord_eq x hx a b z i hi).1 (hQ'_coord_eq x hx a b z j hj).1
    · intro b z j hz h1 h2
      exact hs.2.2.1 b z j hz (hQ'_coord_eq x hx false b z j h1).1 (hQ'_coord_eq x hx true b _ j h2).1
    · intro a z j hz h1 h2
      exact hs.2.2.2 a z j hz (hQ'_coord_eq x hx a false z j h1).1 (hQ'_coord_eq x hx a true _ j h2).1
  · intro v hv
    apply hSx.2.2.2.2.1 v; intro a b z j hIn
    obtain ⟨a0, _, ha0In⟩ := hW_cov x hx a b z
    have hEq0 := hv a b z a0 ha0In
    rw [hSkyKod_eq x hx v a b z a0 ha0In] at hEq0
    have hIn0 := (hQ'_coord_eq x hx a b z a0 ha0In).1
    have h0j := (h4c1_atlas_in_overlap hAt hIn0 hIn).1
    have hCoordEq : (fun x' => atlasCoord C.phi (C.Q x' a b z) j) =ᶠ[𝓝 x]
        (fun x' => C.phi a0 j (atlasCoord C.phi (C.Q x' a b z) a0)) := by
      have hIn0_ev := h4c1_atlas_inChart_open hAt (hQ_hol a b) (y := (x, z)) ⟨(hW_sub hx).1, trivial⟩ hIn0
      have hDiff0 := h4c1_atlasCoord_diffAt hAt (hQ_hol a b) (y := (x, z)) ⟨(hW_sub hx).1, trivial⟩ hIn0
      have hIn0_x := (continuous_id.prodMk continuous_const).continuousAt.eventually hIn0_ev
      have hMem_x := ((continuous_id.prodMk continuous_const).continuousAt.eventually
        (hDiff0.continuousAt.preimage_mem_nhds ((hAt.2.1 a0 j).1.mem_nhds h0j)))
      filter_upwards [hIn0_x, hMem_x] with x' hx1 hx2
      exact (hAt.2.2.2.2.2.2.1 (C.Q x' a b z).1 a0 j (C.Q x' a b z).2 hx1 hx2).2.symm
    have hDiff0_x : DifferentiableAt ℂ (fun x' => atlasCoord C.phi (C.Q x' a b z) a0) x :=
      (h4c1_atlasCoord_diffAt hAt (hQ_hol a b) ⟨(hW_sub hx).1, trivial⟩ hIn0).comp x
        (differentiableAt_id.prodMk (differentiableAt_const z))
    have hPhi_diff : DifferentiableAt ℂ (C.phi a0 j) (atlasCoord C.phi (C.Q x a b z) a0) :=
      (hAt.2.2.2.1 a0 j).differentiableAt ((hAt.2.1 a0 j).1.mem_nhds h0j)
    have hCoordJ : atlasCoord C.phi (C.Q x a b z) j = C.phi a0 j (atlasCoord C.phi (C.Q x a b z) a0) :=
      hCoordEq.self_of_nhds
    dsimp only [skyKod] at hEq0 ⊢
    have hfcomp : fderiv ℂ (fun x' => C.phi a0 j (atlasCoord C.phi (C.Q x' a b z) a0)) x =
        (fderiv ℂ (C.phi a0 j) (atlasCoord C.phi (C.Q x a b z) a0)).comp
          (fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' a b z) a0) x) :=
      fderiv_comp x hPhi_diff hDiff0_x
    rw [hCoordEq.fderiv_eq, hfcomp, ContinuousLinearMap.comp_apply,
      hCoordJ, hCon.2.2.2.2 a0 j _ h0j, hEq0, mul_zero]
  · intro s hs
    -- Extend sky section s on C' to a sky section s_C on C using c transitions
    let sC : Bool → Bool → ℂ × ℂ → ι → ℂ := fun a b z j =>
      let a0 := (hW_cov x hx a b z).choose
      C.c a0 j (atlasCoord C.phi (C.Q x a b z) a0) * s a b z a0
    have hsC_eq : ∀ a b z j (i : ι), AtlasInChart C.O (C.Q x a b z) j →
        AtlasInChart C'.O (C'.Q x a b z) i →
        sC a b z j = C.c i j (atlasCoord C.phi (C.Q x a b z) i) * s a b z i := by
      intro a b z j i hInj hIni
      let a0 := (hW_cov x hx a b z).choose
      have ha0 := (hW_cov x hx a b z).choose_spec
      have ha0_in : AtlasInChart C'.O (C'.Q x a b z) a0 :=
        ha0.2
      have hs_tr := hs.2.1 a b z i a0 hIni ha0_in
      rw [(hQ'_coord_eq x hx a b z i hIni).2] at hs_tr
      have hi_in := (hQ'_coord_eq x hx a b z i hIni).1
      have hov_i0 := h4c1_atlas_in_overlap hAt hi_in ha0.1
      have h0j := (h4c1_atlas_in_overlap hAt ha0.1 hInj).1
      dsimp only [sC]
      rw [hs_tr, ← mul_assoc]
      have hcoc := hCon.1.2.2 i a0 j (atlasCoord C.phi (C.Q x a b z) i) hov_i0.1
        (by rwa [hov_i0.2])
      rw [hov_i0.2] at hcoc; rw [hcoc]
    have hsC : IsSkyLineSection C.O C.phi C.c (C.Q x) 0 0 sC := by
      refine ⟨fun a b j => fun z hz => ?_, fun a b z i j hi hj => ?_,
        fun b z j hz h1 h2 => ?_, fun a z j hz h1 h2 => ?_⟩
      · obtain ⟨i, hiIn, hiMem⟩ := hW_cov x hx a b z
        have hiIn' : AtlasInChart C'.O (C'.Q x a b z) i := hiMem
        have hIn_i_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
          (h4c1_atlas_inChart_open hAt' (hQ'_hol a b) ⟨(hW_sub hx).2.1, trivial⟩ hiIn')
        have hIn_j_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
          (h4c1_atlas_inChart_open hAt (hQ_hol a b) ⟨(hW_sub hx).1, trivial⟩ hz)
        have hDiff_i : DifferentiableAt ℂ (fun z' => atlasCoord C.phi (C.Q x a b z') i) z :=
          (h4c1_atlasCoord_diffAt hAt (hQ_hol a b) ⟨(hW_sub hx).1, trivial⟩ hiIn).comp z
            ((differentiableAt_const x).prodMk differentiableAt_id)
        have hij : atlasCoord C.phi (C.Q x a b z) i ∈ C.O i j :=
          (h4c1_atlas_in_overlap hAt hiIn hz).1
        have hc_diff : DifferentiableAt ℂ (fun z' => C.c i j (atlasCoord C.phi (C.Q x a b z') i)) z :=
          ((hCon.1.1 i j).differentiableAt ((hAt.2.1 i j).1.mem_nhds hij)).comp z hDiff_i
        have hs_diff : DifferentiableAt ℂ (fun z' => s a b z' i) z :=
          (hs.1 a b i).differentiableAt (Filter.mem_of_superset hIn_i_ev fun _ h => h)
        have hprod := hc_diff.mul hs_diff
        refine (hprod.congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [hIn_i_ev, hIn_j_ev] with z' hz'i hz'j
        exact hsC_eq a b z' j i hz'j hz'i
      · obtain ⟨k, _, hkIn⟩ := hW_cov x hx a b z
        rw [hsC_eq a b z j k hj hkIn, hsC_eq a b z i k hi hkIn, ← mul_assoc]
        have hov_ki := h4c1_atlas_in_overlap hAt (hQ'_coord_eq x hx a b z k hkIn).1 hi
        have hij := (h4c1_atlas_in_overlap hAt hi hj).1
        have hcoc := hCon.1.2.2 k i j _ hov_ki.1 (by rwa [hov_ki.2])
        rw [hov_ki.2] at hcoc; rw [hcoc]
      · obtain ⟨k, _, hkIn⟩ := hW_cov x hx false b z
        have hS := hSx.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        have hkIn2 : AtlasInChart C'.O (C'.Q x true b (z.1⁻¹, z.2)) k := by
          have hS' := (hSame'_iff false b z true b (z.1⁻¹, z.2)).mpr hS
          have hS'i := h4c1_atlas_same_symm hAt' hS'
          exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
        rw [hsC_eq false b z j k h1 hkIn, hsC_eq true b (z.1⁻¹, z.2) j k h2 hkIn2]
        have hCoordEq : atlasCoord C.phi (C.Q x false b z) k =
            atlasCoord C.phi (C.Q x true b (z.1⁻¹, z.2)) k := by
          have hc := (hAt.2.2.2.2.2.2.1 _ _ k _ hS.1 (by rw [hS.2]; exact (hQ'_coord_eq x hx true b _ k hkIn2).1)).2
          rw [hS.2] at hc; exact hc.symm
        rw [hCoordEq, hs.2.2.1 b z k hz hkIn hkIn2]; simp
      · obtain ⟨k, _, hkIn⟩ := hW_cov x hx a false z
        have hS := hSx.1 a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩
        have hkIn2 : AtlasInChart C'.O (C'.Q x a true (z.1, z.2⁻¹)) k := by
          have hS' := (hSame'_iff a false z a true (z.1, z.2⁻¹)).mpr hS
          have hS'i := h4c1_atlas_same_symm hAt' hS'
          exact (hAt'.2.2.2.2.2.2.1 _ _ k _ hS'i.1 (by rw [hS'i.2]; exact hkIn)).1
        rw [hsC_eq a false z j k h1 hkIn, hsC_eq a true (z.1, z.2⁻¹) j k h2 hkIn2]
        have hCoordEq : atlasCoord C.phi (C.Q x a false z) k =
            atlasCoord C.phi (C.Q x a true (z.1, z.2⁻¹)) k := by
          have hc := (hAt.2.2.2.2.2.2.1 _ _ k _ hS.1 (by rw [hS.2]; exact (hQ'_coord_eq x hx a true _ k hkIn2).1)).2
          rw [hS.2] at hc; exact hc.symm
        rw [hCoordEq, hs.2.2.2 a z k hz hkIn hkIn2]; simp
    obtain ⟨v, hv⟩ := hSx.2.2.2.2.2.1 sC hsC
    refine ⟨v, fun a b z i hIn => ?_⟩
    have hC_in := (hQ'_coord_eq x hx a b z i hIn).1
    have h1 := hv a b z i hC_in
    rw [hsC_eq a b z i i hC_in hIn] at h1
    have hci1 : C.c i i (atlasCoord C.phi (C.Q x a b z) i) = 1 :=
      hCon.1.2.1 i _ ((hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ _ hC_in))
    rw [hci1, one_mul] at h1
    rw [h1, hSkyKod_eq x hx v a b z i hIn]
  · rw [(hQ'_coord_ev x hx a b z j hIn).fderiv_eq]
    exact hSx.2.2.2.2.2.2 a b z j (hQ'_coord_eq x hx a b z j hIn).1
end ProjectiveTwistorEinsteinGerms.Cards
end
