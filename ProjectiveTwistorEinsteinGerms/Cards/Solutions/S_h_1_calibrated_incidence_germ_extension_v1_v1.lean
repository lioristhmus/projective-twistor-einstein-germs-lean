module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_calibrated_incidence_germ_extension_v1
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

set_option maxHeartbeats 1200000 in
theorem S_h_1_calibrated_incidence_germ_extension_v1_v1 : T_h_1_calibrated_incidence_germ_extension_v1 := by
  intro ι Lam C U O Q A hC hInc' hTor' hEq
  let C' : CalibratedAffineTuple ι := { C with U := U, O := O, Q := Q, a := A }
  change IsCalibratedAffineObject Lam C'
  have hAt : IsHoloAtlas 5 C.U C.O C.phi := hC.1.1
  have hCon : IsHoloContact C.U C.O C.phi C.alpha C.c := hC.1.2.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hC.1.2.2.1
  have hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a := hC.2.2.2.1
  have hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau := hC.2.2.2.2.1
  have hAt' := hInc'.1
  obtain ⟨W', hW', hQ'_hol⟩ := hInc'.2.2.1
  obtain ⟨W_cov, hW_sub, hW_cov_open, h0⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hW_hol_nhds (Filter.inter_mem hW' hEq))
  have hW_cov_nhds := hW_cov_open.mem_nhds h0
  have hQ'_coord_eq : ∀ x ∈ W_cov, ∀ b d z i, AtlasInChart C'.O (C'.Q x b d z) i →
      AtlasInChart C.O (C.Q x b d z) i ∧
      atlasCoord C'.phi (C'.Q x b d z) i = atlasCoord C.phi (C.Q x b d z) i := by
    intro x hx b d z i hi
    have e := (hW_sub hx).2.2 b d z i hi
    exact ⟨e.1, e.2.1⟩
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
  have hLift' : IsCalibratedAffineSkyLift C'.O C'.phi C'.c C'.Q C'.a C'.tau := by
    filter_upwards [hLift, hW_cov_nhds] with x hLx hx
    refine ⟨fun a b z i hIn => hLx.1 a b z i (hQ'_coord_eq x hx a b z i hIn).1,
      fun b z i hz h1 h2 => hLx.2.1 b z i hz (hQ'_coord_eq x hx false b z i h1).1 (hQ'_coord_eq x hx true b _ i h2).1,
      fun a z i hz h1 h2 => hLx.2.2.1 a z i hz (hQ'_coord_eq x hx a false z i h1).1 (hQ'_coord_eq x hx a true _ i h2).1,
      fun a b z i j hi hj => ?_, fun a b z i hi v w hKer hne => ?_⟩
    · rw [(hQ'_coord_eq x hx a b z i hi).2]
      dsimp only [C']
      rw [((hW_sub hx).2.2 a b z i hi).2.2 j hj]
      exact hLx.2.2.2.1 a b z i j (hQ'_coord_eq x hx a b z i hi).1 (hQ'_coord_eq x hx a b z j hj).1
    · rw [(hQ'_coord_ev x hx a b z i hi).fderiv_eq] at hKer
      exact hLx.2.2.2.2 a b z i (hQ'_coord_eq x hx a b z i hi).1 v w hKer hne
  have hProj' : IsCalibratedAffineProjectiveExt C' := by
    obtain ⟨W_p, hWp_nhds, hWp⟩ := hC.2.2.2.2.2.2.2.2.2.1
    refine ⟨W_p ∩ W_cov, Filter.inter_mem hWp_nhds hW_cov_nhds, ?_⟩
    intro a zc ab1 ab2 gamma z e f D Sgr hTG
    dsimp only
    intro u0 hu0 hgu0
    let D' : Set ℂ := D ∩ gamma ⁻¹' W_cov
    have hOD' : IsOpen D' := hTG.2.2.2.1.continuousOn.isOpen_inter_preimage hTG.2.2.1 hW_cov_open
    have hu0' : u0 ∈ D' := ⟨hu0, hgu0.2⟩
    have hTG_C : IsTangentSkyGraph C.O C.phi C.alpha C.Q a zc ab1 ab2 gamma z e f D' Sgr := by
      refine ⟨hTG.1, hTG.2.1, hOD', hTG.2.2.2.1.mono Set.inter_subset_left,
        hTG.2.2.2.2.1.mono Set.inter_subset_left, hTG.2.2.2.2.2.1.mono Set.inter_subset_left, ?_⟩
      intro u hu
      have hgu := hTG.2.2.2.2.2.2 u hu.1
      have hCe := hQ'_coord_eq (gamma u) hu.2 ab1 ab2 (z u) a hgu.1
      have hEq_w : (fun w' => atlasCoord C'.phi (C'.Q (gamma u) ab1 ab2 w') a) =ᶠ[𝓝 (z u)]
          (fun w' => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 w') a) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (hQ'_coord_ev (gamma u) hu.2 ab1 ab2 (z u) a hgu.1)
      refine ⟨hCe.1, by rw [← hCe.2, hgu.2.1], hgu.2.2.1, hgu.2.2.2.1, ?_, ?_⟩
      · intro k; obtain ⟨t, ht⟩ := hgu.2.2.2.2.1 k
        exact ⟨t, by rw [← hEq_w.fderiv_eq]; exact ht⟩
      · intro t; obtain ⟨c, hc⟩ := hgu.2.2.2.2.2 t
        exact ⟨c, by rw [← hEq_w.fderiv_eq]; exact hc⟩
    have hRes := hWp a zc ab1 ab2 gamma z e f D' Sgr hTG_C u0 hu0' hgu0.1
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
      obtain ⟨lam, hlam⟩ := hR ab1 z1 a (hQ'_coord_eq 0 h0_W_cov ab1 b (z1, z2) a hIn).1
      exact ⟨lam, fun v => by rw [hSkyKod_eq 0 h0_W_cov v ab1 b (z1, z2) a hIn]; exact hlam v⟩
    · intro ab1 z1
      obtain ⟨lam, hlam, hR⟩ := hC.2.2.1 ab1 z1
      refine ⟨lam, hlam, fun b z2 a hIn => ?_⟩
      obtain ⟨pi, hpi⟩ := hR b z2 a (hQ'_coord_eq 0 h0_W_cov ab1 b (z1, z2) a hIn).1
      exact ⟨pi, fun v => by rw [hSkyKod_eq 0 h0_W_cov v ab1 b (z1, z2) a hIn]; exact hpi v⟩
    · intro ab1 ab2 z a hIn v w hKer u
      have hEq := hQ'_coord_ev 0 h0_W_cov ab1 ab2 z a hIn
      rw [hEq.fderiv_eq] at hKer
      dsimp only [affineVerticalPairing]
      rw [hSkyKod_eq 0 h0_W_cov u ab1 ab2 z a hIn]
      exact hC.2.2.2.2.2.2.2.2.1 ab1 ab2 z a (hQ'_coord_eq 0 h0_W_cov ab1 ab2 z a hIn).1 v w hKer u
    · intro g hRec'
      apply hC.2.2.2.2.2.2.2.2.2.2 g
      refine ⟨hRec'.1, ?_⟩
      filter_upwards [hRec'.2, eventually_eventually_nhds.mpr hLift, hW_cov_nhds] with x hRx hLx_ev hx
      have hLx := hLx_ev.self_of_nhds
      refine ⟨hRx.1, hRx.2.1, ?_⟩
      intro ab1 ab2 z i hIn v w hKer u
      obtain ⟨a, haev, _⟩ := hQ'_hol ab1 ab2 (x,z) ⟨(hW_sub hx).2.1,trivial⟩
      have haIn' : AtlasInChart C'.O (C'.Q x ab1 ab2 z) a := haev.self_of_nhds
      have haIn : AtlasInChart C.O (C.Q x ab1 ab2 z) a :=
        (hQ'_coord_eq x hx ab1 ab2 z a haIn').1
      let Fa : MPt × (ℂ × ℂ) → P9Pt := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) a
      let Fi : MPt × (ℂ × ℂ) → P9Pt := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
      have hDiff_a : DifferentiableAt ℂ Fa (x, z) :=
        h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨(hW_sub hx).1, trivial⟩ haIn
      have hDiff_i : DifferentiableAt ℂ Fi (x, z) :=
        h4c1_atlasCoord_diffAt hAt (hQ_hol ab1 ab2) ⟨(hW_sub hx).1, trivial⟩ hIn
      have hov_ai := h4c1_atlas_in_overlap hAt haIn hIn
      have hov_ia := h4c1_atlas_in_overlap hAt hIn haIn
      have hIn_a_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨(hW_sub hx).1, trivial⟩ haIn
      have hIn_i_ev := h4c1_atlas_inChart_open hAt (hQ_hol ab1 ab2) (y := (x, z)) ⟨(hW_sub hx).1, trivial⟩ hIn
      have hFa_eq : Fa =ᶠ[𝓝 (x, z)] (fun y => C.phi i a (Fi y)) := by
        have hMem := hDiff_i.continuousAt.preimage_mem_nhds ((hAt.2.1 i a).1.mem_nhds hov_ia.1)
        filter_upwards [hIn_i_ev, hMem] with y hyi hym
        exact (hAt.2.2.2.2.2.2.1 (C.Q y.1 ab1 ab2 y.2).1 i a (C.Q y.1 ab1 ab2 y.2).2 hyi hym).2.symm
      have hPhi_ia_diff : DifferentiableAt ℂ (C.phi i a) (Fi (x, z)) :=
        (hAt.2.2.2.1 i a).differentiableAt ((hAt.2.1 i a).1.mem_nhds hov_ia.1)
      have hKer_a : fderiv ℂ Fa (x, z) (v, w) = 0 := by
        have hfc : fderiv ℂ (fun y => C.phi i a (Fi y)) (x, z) =
            (fderiv ℂ (C.phi i a) (Fi (x, z))).comp (fderiv ℂ Fi (x, z)) :=
          fderiv_comp (x, z) hPhi_ia_diff hDiff_i
        rw [hFa_eq.fderiv_eq, hfc, ContinuousLinearMap.comp_apply, hKer, map_zero]
      have hKer_a' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C'.phi (C'.Q y.1 ab1 ab2 y.2) a) (x, z) (v, w) = 0 := by
        rw [(hQ'_coord_ev x hx ab1 ab2 z a haIn').fderiv_eq]; exact hKer_a
      have hRec_a := hRx.2.2 ab1 ab2 z a haIn' v w hKer_a' u
      -- Compare skyKod in charts a and i
      have hFi_x_eq : (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) i) =ᶠ[𝓝 x]
          (fun x' => C.phi a i (atlasCoord C.phi (C.Q x' ab1 ab2 z) a)) := by
        have hMem := (hDiff_a.continuousAt.preimage_mem_nhds ((hAt.2.1 a i).1.mem_nhds hov_ai.1))
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hIn_a_ev,
          (continuous_id.prodMk continuous_const).continuousAt.eventually hMem] with x' hx1 hx2
        exact (hAt.2.2.2.2.2.2.1 (C.Q x' ab1 ab2 z).1 a i (C.Q x' ab1 ab2 z).2 hx1 hx2).2.symm
      have hDiff_ax : DifferentiableAt ℂ (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) a) x := by
        change DifferentiableAt ℂ (Fa ∘ fun x' => (x', z)) x
        exact hDiff_a.comp x (differentiableAt_id.prodMk (differentiableAt_const z))
      have hPhi_ai_diff : DifferentiableAt ℂ (C.phi a i) (Fa (x, z)) :=
        (hAt.2.2.2.1 a i).differentiableAt ((hAt.2.1 a i).1.mem_nhds hov_ai.1)
      have hSky_rel : skyKod C.phi C.alpha C.Q x u ab1 ab2 z i =
          C.c a i (Fa (x, z)) * skyKod C.phi C.alpha C.Q x u ab1 ab2 z a := by
        dsimp only [skyKod]
        have hfc : fderiv ℂ (fun x' => C.phi a i (atlasCoord C.phi (C.Q x' ab1 ab2 z) a)) x =
            (fderiv ℂ (C.phi a i) (Fa (x, z))).comp
              (fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) a) x) :=
          fderiv_comp x hPhi_ai_diff hDiff_ax
        rw [hFi_x_eq.fderiv_eq, hfc, ContinuousLinearMap.comp_apply,
          ← hov_ai.2, hCon.2.2.2.2 a i (Fa (x, z)) hov_ai.1]
      -- Compare fderiv of tau along (v, w) ∈ ker dFa
      have hc_ne : C.c a i (Fa (x, z)) ≠ 0 := by
        intro h0
        have h1 := hCon.1.2.2 a i a (Fa (x, z)) hov_ai.1 (by rw [hov_ai.2]; exact hov_ia.1)
        rw [h0, mul_zero, hCon.1.2.1 a (Fa (x, z)) ((hAt.2.1 a i).2 hov_ai.1)] at h1
        exact one_ne_zero h1.symm
      have hLift_ev : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) =ᶠ[𝓝 (x, z)]
          (fun y : MPt × (ℂ × ℂ) =>
            (C.c a i (Fa y))⁻¹ * C.tau y.1 ab1 ab2 y.2 a + C.a a i (Fa y)) := by
        have hLx_prod := (continuous_fst.continuousAt (x := (x, z))).eventually hLx_ev
        filter_upwards [hLx_prod, hIn_a_ev, hIn_i_ev] with y hyL hya hyi
        exact hyL.2.2.2.1 ab1 ab2 y.2 a i hya hyi
      have hc_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => (C.c a i (Fa y))⁻¹) (x, z) :=
        (((hCon.1.1 a i).differentiableAt ((hAt.2.1 a i).1.mem_nhds hov_ai.1)).comp
          (x, z) hDiff_a).inv hc_ne
      have ha_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.a a i (Fa y)) (x, z) :=
        ((hTor.1 a i).differentiableAt ((hAt.2.1 a i).1.mem_nhds hov_ai.1)).comp
          (x, z) hDiff_a
      have htau_diff : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 a) (x, z) :=
        hLx.1 ab1 ab2 z a haIn
      have hdc_zero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => (C.c a i (Fa y))⁻¹) (x, z) (v, w) = 0 := by
        have h1 : DifferentiableAt ℂ (fun y : P9Pt => (C.c a i y)⁻¹) (Fa (x, z)) :=
          ((hCon.1.1 a i).differentiableAt ((hAt.2.1 a i).1.mem_nhds hov_ai.1)).inv hc_ne
        have h2 := fderiv_comp (x, z) h1 hDiff_a
        change fderiv ℂ ((fun y : P9Pt => (C.c a i y)⁻¹) ∘ Fa) (x, z) (v, w) = 0
        rw [h2, ContinuousLinearMap.comp_apply, hKer_a, map_zero]
      have hda_zero : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.a a i (Fa y)) (x, z) (v, w) = 0 := by
        have h1 : DifferentiableAt ℂ (C.a a i) (Fa (x, z)) :=
          (hTor.1 a i).differentiableAt ((hAt.2.1 a i).1.mem_nhds hov_ai.1)
        have h2 := fderiv_comp (x, z) h1 hDiff_a
        change fderiv ℂ (C.a a i ∘ Fa) (x, z) (v, w) = 0
        rw [h2, ContinuousLinearMap.comp_apply, hKer_a, map_zero]
      have hTau_rel : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) =
          (C.c a i (Fa (x, z)))⁻¹ *
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 a) (x, z) (v, w) := by
        have hfd := ((hc_diff.hasFDerivAt.mul htau_diff.hasFDerivAt).add ha_diff.hasFDerivAt).fderiv
        rw [hLift_ev.fderiv_eq]
        change (fderiv ℂ (((fun y : MPt × (ℂ × ℂ) => (C.c a i (Fa y))⁻¹) *
            fun y => C.tau y.1 ab1 ab2 y.2 a) + fun y => C.a a i (Fa y)) (x, z)) (v, w) = _
        rw [hfd]
        simp only [add_apply, smul_apply, smul_eq_mul, hdc_zero, hda_zero]
        ring
      rw [hRec_a]
      dsimp only [affineVerticalPairing]
      rw [hTau_rel, hSky_rel, hSkyKod_eq x hx u ab1 ab2 z a haIn']
      have hMul : (C.c a i (Fa (x, z)))⁻¹ *
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 a) (x, z) (v, w) *
          (C.c a i (Fa (x, z)) * skyKod C.phi C.alpha C.Q x u ab1 ab2 z a) =
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 a) (x, z) (v, w) *
          skyKod C.phi C.alpha C.Q x u ab1 ab2 z a := by
        field_simp [hc_ne]
      exact hMul.symm
  exact hC'

end ProjectiveTwistorEinsteinGerms.Cards
end
