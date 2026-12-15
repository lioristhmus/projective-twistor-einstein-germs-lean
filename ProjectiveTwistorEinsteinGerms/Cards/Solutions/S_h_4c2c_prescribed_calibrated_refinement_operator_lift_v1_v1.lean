module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_prescribed_calibrated_refinement_operator_lift_v1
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

/-!
# The operator lift on the prescribed calibrated refinement
-/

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


private lemma h4c1_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]


private lemma h4c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]


private lemma h4c1_phaseToContact_symplect (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (f1PhaseToContact q) ≠ 0) :
    f1PhaseToContact (f1ContactSymplect phi c q) = phi (f1PhaseToContact q) := by
  have ht : (c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact h4c1_phaseToContact_contactToPhase _ ht


private lemma h4c1_symplect_conic (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} {lam : ℂ} (hlam : lam ≠ 0) :
    f1ContactSymplect phi c (q.1, lam • q.2) =
      ((f1ContactSymplect phi c q).1, lam • (f1ContactSymplect phi c q).2) := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_conic hlam]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [f1ContactToPhase] <;> ring


private lemma h4c1_phaseToContact_continuousOn :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn


private lemma h4c1_symplect_continuousOn {U : Set F1PhasePt} {V : Set P9Pt}
    {phi : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hU : U ⊆ f1ConicSector) (hMap : Set.MapsTo f1PhaseToContact U V)
    (hphi : ContinuousOn phi V) (hc : ContinuousOn c V)
    (hcnz : ∀ y ∈ V, c y ≠ 0) :
    ContinuousOn (f1ContactSymplect phi c) U := by
  have hP : ContinuousOn f1PhaseToContact U := h4c1_phaseToContact_continuousOn.mono hU
  have hPhiU : ContinuousOn (fun q => phi (f1PhaseToContact q)) U := hphi.comp hP hMap
  have hcU : ContinuousOn (fun q => (c (f1PhaseToContact q))⁻¹ * q.2 0) U :=
    ((hc.comp hP hMap).inv₀ fun q hq => hcnz _ (hMap hq)).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn
  refine ContinuousOn.prodMk ?_ ?_
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact ((continuous_apply (0 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (1 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (4 : Fin 5)).comp_continuousOn hPhiU)
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact hcU
    · exact hcU.mul ((continuous_apply (2 : Fin 5)).comp_continuousOn hPhiU)
    · exact hcU.mul ((continuous_apply (3 : Fin 5)).comp_continuousOn hPhiU)


/-- Keep the exact phase restrictions in the operator lift of the given
calibrated geometry. The construction is the lift used in H.4c1b. -/
theorem S_h_4c2c_prescribed_calibrated_refinement_operator_lift_v1_v1 :
    T_h_4c2c_prescribed_calibrated_refinement_operator_lift_v1 := by
  intro Lam ι κ _ O C' ref W_sky' hO hC' hRefC hWsky'_nhds hWsky'_is hWsky'_cov
  have ⟨hSQ, hSheaf, hTriple, hDarb, hU_sec, hO_sym, hO3_map, hO4_map, hPhaseCov,
    hU1_mem, hU1_diag, hU1_coc, hCal, hMod, hMarg⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  dsimp only [opToCalibratedAffine, h4IsCalibratedAffineFiniteRefinement] at hRefC
  have hAt' : IsHoloAtlas 5 C'.U C'.O C'.phi := hC'.1.1
  have hc_ne : ∀ i j, ∀ y ∈ O.OY i j, O.cY i j y ≠ 0 := by
    intro i j y hy h0
    have h1 := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 _ _ hy)
    rw [h0, mul_zero, hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact one_ne_zero h1.symm
  let UOp' : κ → Set F1PhasePt := fun a => {q ∈ O.UOp (ref a) | f1PhaseToContact q ∈ C'.U a}
  let OOp' : κ → κ → Set F1PhasePt := fun a b => {q ∈ O.OOp (ref a) (ref b) | f1PhaseToContact q ∈ C'.O a b}
  let O3Op' : κ → κ → κ → Set F1PhasePt := fun a b c =>
    {q ∈ O.O3Op (ref a) (ref b) (ref c) |
      q ∈ OOp' a b ∧ f1ContactSymplect (C'.phi a b) (C'.c a b) q ∈ OOp' b c ∧ q ∈ OOp' a c}
  let O4Op' : κ → κ → κ → κ → Set F1PhasePt := fun a b c d =>
    {q ∈ O.O4Op (ref a) (ref b) (ref c) (ref d) |
      q ∈ O3Op' a b c ∧ q ∈ O3Op' a c d ∧ q ∈ O3Op' a b d ∧
      f1ContactSymplect (C'.phi a b) (C'.c a b) q ∈ O3Op' b c d}
  let O' : IndependentOperatorTuple κ :=
    { UOp := UOp'
      OOp := OOp'
      O3Op := O3Op'
      O4Op := O4Op'
      phiOp := fun a b => O.phiOp (ref a) (ref b)
      COp := fun a b c => O.COp (ref a) (ref b) (ref c)
      UY := C'.U
      OY := C'.O
      phiY := C'.phi
      alphaY := C'.alpha
      cY := C'.c
      u1Torsor := fun a b => O.u1Torsor (ref a) (ref b)
      u1Shift := C'.a
      Q := C'.Q
      tau := C'.tau
      e0 := C'.e0
      beta0 := C'.beta0
      modPatch := fun a => O.modPatch (ref a)
      modDom := fun x a => {pt : (ℂ × ℂ) × ℂ | pt.2 ≠ 0 ∧ AtlasInChart C'.O (C'.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) a}
      modAct := fun x a => O.modAct x (ref a)
      tauMod := fun x a b => O.tauMod x (ref a) (ref b)
      rootTrans := fun a b => O.rootTrans (ref a) (ref b)
      rootSquareId := fun a b => O.rootSquareId (ref a) (ref b)
      baseCanonFactor := fun a b => O.baseCanonFactor (ref a) (ref b)
      totalCanonCocycle := fun a b => O.totalCanonCocycle (ref a) (ref b)
      coneLocSys := O.coneLocSys
      coneFrame := O.coneFrame
      skyFrame := fun x a => O.skyFrame x (ref a) }
  have hOpToCal : opToCalibratedAffine O' = C' := by cases C'; rfl
  have hSym_eq_O : ∀ a b, ∀ q ∈ OOp' a b,
      f1ContactSymplect (C'.phi a b) (C'.c a b) q =
        f1ContactSymplect (O.phiY (ref a) (ref b)) (O.cY (ref a) (ref b)) q := by
    intro a b q hq
    have hR := hRefC.2.2.1 a b (f1PhaseToContact q) hq.2
    dsimp only [f1ContactSymplect]; rw [hR.1, hR.2.1]
  have hUOp'_open : ∀ a, IsOpen (UOp' a) := fun a =>
    (h4c1_phaseToContact_continuousOn.mono (hU_sec (ref a)).1).isOpen_inter_preimage (hSQ.1 (ref a)).1 (hAt'.1 a)
  have hUOp'_conic : ∀ a, f1IsConic (UOp' a) := fun a q hq c hc =>
    ⟨(hSQ.1 (ref a)).2 q hq.1 c hc, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp'_open : ∀ a b, IsOpen (OOp' a b) := fun a b =>
    (h4c1_phaseToContact_continuousOn.mono ((hSQ.2.1 (ref a) (ref b)).2.2.trans (hU_sec (ref a)).1)).isOpen_inter_preimage
      (hSQ.2.1 (ref a) (ref b)).1 (hAt'.2.1 a b).1
  have hOOp'_conic : ∀ a b, f1IsConic (OOp' a b) := fun a b q hq c hc =>
    ⟨(hSQ.2.1 (ref a) (ref b)).2.1 q hq.1 c hc, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp'_sub : ∀ a b, OOp' a b ⊆ UOp' a := fun a b q hq =>
    ⟨(hSQ.2.1 (ref a) (ref b)).2.2 hq.1, (hAt'.2.1 a b).2 hq.2⟩
  have hOOp'_sym : ∀ a b, Set.MapsTo (f1ContactSymplect (C'.phi a b) (C'.c a b)) (OOp' a b) (OOp' b a) := by
    intro a b q hq
    rw [hSym_eq_O a b q hq]
    have hqSec : q ∈ f1ConicSector := (hU_sec (ref a)).1 ((hSQ.2.1 (ref a) (ref b)).2.2 hq.1)
    have hqO : f1PhaseToContact q ∈ O.OY (ref a) (ref b) := (hO_sym (ref a) (ref b)).1 hq.1
    refine ⟨(hO_sym (ref a) (ref b)).2 hq.1, ?_⟩
    rw [h4c1_phaseToContact_symplect _ _ hqSec (hc_ne _ _ _ hqO), ← (hRefC.2.2.1 a b _ hq.2).1]
    exact hAt'.2.2.2.2.1 a b hq.2
  have hSym_cont : ∀ a b, ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b)) (OOp' a b) := by
    intro a b
    refine (h4c1_symplect_continuousOn
      (fun q hq => (hU_sec (ref a)).1 ((hSQ.2.1 (ref a) (ref b)).2.2 hq.1))
      (fun q hq => (hO_sym (ref a) (ref b)).1 hq.1)
      (hAt.2.2.2.1 (ref a) (ref b)).continuousOn
      (hCon.1.1 (ref a) (ref b)).continuousOn (hc_ne (ref a) (ref b))).congr
      (fun q hq => hSym_eq_O a b q hq)
  have hO3Op'_open : ∀ a b c, IsOpen (O3Op' a b c) := by
    intro a b c
    have h1 : IsOpen (O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c) :=
      ((hSQ.2.2.1 (ref a) (ref b) (ref c)).1.inter (hOOp'_open a b)).inter (hOOp'_open a c)
    have h2 : ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b))
        (O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c) :=
      (hSym_cont a b).mono fun _ h => h.1.2
    have heq : O3Op' a b c = (O.O3Op (ref a) (ref b) (ref c) ∩ OOp' a b ∩ OOp' a c) ∩
        (f1ContactSymplect (C'.phi a b) (C'.c a b)) ⁻¹' OOp' b c := by
      ext q; simp only [O3Op', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [heq]; exact h2.isOpen_inter_preimage h1 (hOOp'_open b c)
  have hO3Op'_conic : ∀ a b c, f1IsConic (O3Op' a b c) := fun a b c q hq lam hlam =>
    ⟨(hSQ.2.2.1 (ref a) (ref b) (ref c)).2.1 q hq.1 lam hlam,
     hOOp'_conic a b q hq.2.1 lam hlam,
     by rw [h4c1_symplect_conic _ _ hlam]; exact hOOp'_conic b c _ hq.2.2.1 lam hlam,
     hOOp'_conic a c q hq.2.2.2 lam hlam⟩
  have hO4Op'_open : ∀ a b c d, IsOpen (O4Op' a b c d) := by
    intro a b c d
    have h1 : IsOpen (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) :=
      (((hSQ.2.2.2.1 _ _ _ _).1.inter (hO3Op'_open a b c)).inter (hO3Op'_open a c d)).inter (hO3Op'_open a b d)
    have h2 : ContinuousOn (f1ContactSymplect (C'.phi a b) (C'.c a b))
        (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) :=
      (hSym_cont a b).mono fun _ h => h.1.1.2.2.1
    have heq : O4Op' a b c d = (O.O4Op (ref a) (ref b) (ref c) (ref d) ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) ∩
        (f1ContactSymplect (C'.phi a b) (C'.c a b)) ⁻¹' O3Op' b c d := by
      ext q; simp only [O4Op', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [heq]; exact h2.isOpen_inter_preimage h1 (hO3Op'_open b c d)
  have hO4Op'_conic : ∀ a b c d, f1IsConic (O4Op' a b c d) := fun a b c d q hq lam hlam =>
    ⟨(hSQ.2.2.2.1 _ _ _ _).2.1 q hq.1 lam hlam,
     hO3Op'_conic a b c q hq.2.1 lam hlam,
     hO3Op'_conic a c d q hq.2.2.1 lam hlam,
     hO3Op'_conic a b d q hq.2.2.2.1 lam hlam,
     by rw [h4c1_symplect_conic _ _ hlam]; exact hO3Op'_conic b c d _ hq.2.2.2.2 lam hlam⟩
  have hSheaf' : ∀ a b, f1IsSheafLocalOpMap (UOp' b) (OOp' a b) (O.phiOp (ref a) (ref b))
      (f1ContactSymplect (C'.phi a b) (C'.c a b)) := by
    intro a b V_s V_t hOVs hCVs hVs hOVt hCVt hVt hMap
    have hMapO : Set.MapsTo (f1ContactSymplect (O.phiY (ref a) (ref b)) (O.cY (ref a) (ref b))) V_t V_s :=
      fun q hq => by rw [← hSym_eq_O a b q (hVt hq)]; exact hMap hq
    have hLoc := hSheaf (ref a) (ref b) V_s V_t hOVs hCVs (hVs.trans fun _ h => h.1)
      hOVt hCVt (hVt.trans fun _ h => h.1) hMapO
    refine ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1,
      fun m P hP => ⟨(hLoc.2.2.2.2.1 m P hP).1, fun q hq => by
        dsimp only; rw [hSym_eq_O a b q (hVt hq)]; exact (hLoc.2.2.2.2.1 m P hP).2 q hq⟩,
      hLoc.2.2.2.2.2.1, hLoc.2.2.2.2.2.2⟩
  have hSQ' : f1IsStructuredQuantization O'.UOp O'.OOp O'.O3Op O'.O4Op O'.phiOp O'.COp
      (opClassicalSymbolMap O'.phiY O'.cY) := by
    refine ⟨fun a => ⟨hUOp'_open a, hUOp'_conic a⟩,
      fun a b => ⟨hOOp'_open a b, hOOp'_conic a b, hOOp'_sub a b⟩,
      fun a b c => ⟨hO3Op'_open a b c, hO3Op'_conic a b c, fun _ h => h.2.1, fun _ h => h.2.2.2⟩,
      fun a b c d => ⟨hO4Op'_open a b c d, hO4Op'_conic a b c d,
        fun _ h => h.2.1, fun _ h => h.2.2.1, fun _ h => h.2.2.2.1⟩,
      fun a b => hSheaf' a b (UOp' b) (OOp' a b) (hUOp'_open b) (hUOp'_conic b) Subset.rfl
        (hOOp'_open a b) (hOOp'_conic a b) Subset.rfl (fun q hq => hOOp'_sub b a (hOOp'_sym a b hq)),
      fun a b c => hSheaf' a b (OOp' b c) (O3Op' a b c) (hOOp'_open b c) (hOOp'_conic b c) (hOOp'_sub b c)
        (hO3Op'_open a b c) (hO3Op'_conic a b c) (fun _ h => h.2.1) (fun _ h => h.2.2.1),
      fun a b c d => hSheaf' a b (O3Op' b c d) (O4Op' a b c d) (hO3Op'_open b c d) (hO3Op'_conic b c d)
        (fun _ h => hOOp'_sub b c h.2.1) (hO4Op'_open a b c d) (hO4Op'_conic a b c d)
        (fun _ h => h.2.1.2.1) (fun _ h => h.2.2.2.2),
      fun a b c => ?_, fun a b c m P hP => ?_, fun a b c d k q hq => hSQ.2.2.2.2.2.2.2.2.2 (ref a) (ref b) (ref c) (ref d) k q hq.1⟩
    · have hC := hSQ.2.2.2.2.2.2.2.1 (ref a) (ref b) (ref c)
      have hSub : O3Op' a b c ⊆ O.O3Op (ref a) (ref b) (ref c) := fun _ h => h.1
      have hAna : f1ZIsAnalytic 0 (O3Op' a b c) (O.COp (ref a) (ref b) (ref c)) :=
        ⟨fun d hd q hq => hC.1.1 d hd q (hSub hq),
         hO3Op'_open a b c, hO3Op'_conic a b c,
         fun r => ⟨(hC.1.2.2.2.1 r).1.mono hSub, fun q hq => (hC.1.2.2.2.1 r).2 q (hSub hq)⟩,
         fun K hK hKsub => hC.1.2.2.2.2 K hK (hKsub.trans hSub)⟩
      exact ⟨hAna, ⟨fun d hd q hq => hC.2.1.1 d hd q (hSub hq), fun q hq => hC.2.1.2 q (hSub hq)⟩,
        fun d q hq => hC.2.2.1 d q (hSub hq), fun d q hq => hC.2.2.2 d q (hSub hq)⟩
    · exact hTriple (ref a) (ref b) (ref c) (UOp' c) (O3Op' a b c)
        (hUOp'_open c) (hUOp'_conic c) (fun _ h => h.1)
        (hO3Op'_open a b c) (hO3Op'_conic a b c) (fun _ h => h.1)
        (fun q hq => hOOp'_sub c a (by rw [← hSym_eq_O a c q hq.2.2.2]; exact hOOp'_sym a c hq.2.2.2)) m P hP
  -- Build open neighborhood W0 around 0 from hRefC, hPhaseCov, hMod, hC'.1.2.2.1, W_sky'
  obtain ⟨W_ref, hWref_sub, hWref_is, h0_ref⟩ := mem_nhds_iff.mp hRefC.2.2.2.2.1
  obtain ⟨W_hol', hWhol'_nhds, hQ'_hol⟩ := hC'.1.2.2.1
  obtain ⟨W_hol'_o, hWhol'_sub, hWhol'_is, h0_hol'⟩ := mem_nhds_iff.mp hWhol'_nhds
  obtain ⟨W_covO, hWcovO_nhds, hWcovO_is, hCovO_at⟩ := hPhaseCov
  obtain ⟨W_modO, hWmodO_nhds, hWmodO_is, hModO_at, hSkyFrame_ana, hRoot_ana, hRoot_diag,
    hRoot_coc, hRoot_p1, hBase_ana, hBase_diag, hBase_coc, hCone_sys, hCone_ana, hFrame_ana,
    hFrame_ne, hConeH⟩ := hMod
  let W0 : Set MPt := W_ref ∩ W_hol'_o ∩ W_covO ∩ W_modO ∩ W_sky'
  have hW0_is : IsOpen W0 := (((hWref_is.inter hWhol'_is).inter hWcovO_is).inter hWmodO_is).inter hWsky'_is
  have h0_W0 : (0 : MPt) ∈ W0 := ⟨⟨⟨⟨h0_ref, h0_hol'⟩, mem_of_mem_nhds hWcovO_nhds⟩,
    mem_of_mem_nhds hWmodO_nhds⟩, mem_of_mem_nhds hWsky'_nhds⟩
  have hW0_nhds : W0 ∈ 𝓝 (0 : MPt) := hW0_is.mem_nhds h0_W0
  have hCoord_W0 : ∀ x ∈ W0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : κ),
      AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord C'.phi (C'.Q x ab1 ab2 z) a ∈ C'.U a := by
    intro x hx ab1 ab2 z a ha
    have hS := ((hWref_sub hx.1.1.1.1 ab1 ab2 z).2 a ha).1
    have hInO : AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) := by
      have hm := hAt.2.2.2.2.1 (ref a) _ hS.1; rwa [hS.2] at hm
    have hinv := hAt.2.2.2.2.2.1 (ref a) _ _ hS.1; rw [hS.2] at hinv
    exact ⟨hInO, hinv.symm, (hAt'.2.1 a _).2 (hAt'.2.2.2.2.1 _ _ ha)⟩
  have hPhaseCov' : ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
      (∀ a b, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b) ∧
      (∀ a b c, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.O3Op a b c) ∧
      (∀ a b c d, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
        AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c → AtlasInChart O'.OY (O'.Q x ab1 ab2 z) d →
        f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.O4Op a b c d) := by
    refine ⟨W0, hW0_nhds, hW0_is, fun x hx ab1 ab2 z t ht => ?_⟩
    have hxO := hCovO_at x hx.1.1.2 ab1 ab2 z t ht
    have hOvC : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
        atlasCoord C'.phi (C'.Q x ab1 ab2 z) a ∈ C'.O a b ∧
        C'.phi a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) = atlasCoord C'.phi (C'.Q x ab1 ab2 z) b :=
      fun a b ha hb => h4c1_atlas_in_overlap hAt' ha hb
    have hInOOp : ∀ a b, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a → AtlasInChart C'.O (C'.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ OOp' a b := by
      intro a b ha hb
      have hEa := hCoord_W0 x hx ab1 ab2 z a ha; have hEb := hCoord_W0 x hx ab1 ab2 z b hb
      exact ⟨by rw [hEa.2.1]; exact hxO.2.1 (ref a) (ref b) hEa.1 hEb.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hOvC a b ha hb).1⟩
    have hInO3 : ∀ a b c, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
        AtlasInChart C'.O (C'.Q x ab1 ab2 z) b → AtlasInChart C'.O (C'.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t ∈ O3Op' a b c := by
      intro a b c ha hb hc
      have hEa := hCoord_W0 x hx ab1 ab2 z a ha; have hEb := hCoord_W0 x hx ab1 ab2 z b hb
      have hEc := hCoord_W0 x hx ab1 ab2 z c hc
      have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
          f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
        dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
      have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
        rw [(hRefC.2.2.1 a b _ (hOvC a b ha hb).1).2.1]
        exact hc_ne (ref a) (ref b) _ (hRefC.2.1 a b (hOvC a b ha hb).1)
      have ht' := mul_ne_zero (inv_ne_zero hcnz) ht
      have hxO' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht'
      refine ⟨by rw [hEa.2.1]; exact hxO.2.2.1 (ref a) (ref b) (ref c) hEa.1 hEb.1 hEc.1,
        hInOOp a b ha hb, ?_, hInOOp a c ha hc⟩
      rw [hSym_eq]
      exact ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩
    refine ⟨fun a ha => ⟨by rw [(hCoord_W0 x hx ab1 ab2 z a ha).2.1]; exact hxO.1 (ref a) (hCoord_W0 x hx ab1 ab2 z a ha).1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hCoord_W0 x hx ab1 ab2 z a ha).2.2⟩,
      hInOOp, hInO3, fun a b c d ha hb hc hd => ?_⟩
    have hEa := hCoord_W0 x hx ab1 ab2 z a ha; have hEb := hCoord_W0 x hx ab1 ab2 z b hb
    have hEc := hCoord_W0 x hx ab1 ab2 z c hc; have hEd := hCoord_W0 x hx ab1 ab2 z d hd
    have hSym_eq : f1ContactSymplect (C'.phi a b) (C'.c a b) (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) t) =
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b)
          ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t) := by
      dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht, (hOvC a b ha hb).2]; rfl
    have hcnz : C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) ≠ 0 := by
      rw [(hRefC.2.2.1 a b _ (hOvC a b ha hb).1).2.1]
      exact hc_ne (ref a) (ref b) _ (hRefC.2.1 a b (hOvC a b ha hb).1)
    have ht' := mul_ne_zero (inv_ne_zero hcnz) ht
    have hxO' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht'
    have hcnz_bc : C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b) ≠ 0 := by
      rw [(hRefC.2.2.1 b c _ (hOvC b c hb hc).1).2.1]
      exact hc_ne (ref b) (ref c) _ (hRefC.2.1 b c (hOvC b c hb hc).1)
    have ht'' := mul_ne_zero (inv_ne_zero hcnz_bc) ht'
    have hxO'' := hCovO_at x hx.1.1.2 ab1 ab2 z _ ht''
    have hSym_bc : f1ContactSymplect (C'.phi b c) (C'.c b c)
        (f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b) ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t)) =
        f1ContactToPhase (atlasCoord C'.phi (C'.Q x ab1 ab2 z) c)
          ((C'.c b c (atlasCoord C'.phi (C'.Q x ab1 ab2 z) b))⁻¹ *
            ((C'.c a b (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a))⁻¹ * t)) := by
      dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht', (hOvC b c hb hc).2]; rfl
    refine ⟨by rw [hEa.2.1]; exact hxO.2.2.2 (ref a) (ref b) (ref c) (ref d) hEa.1 hEb.1 hEc.1 hEd.1,
      hInO3 a b c ha hb hc, hInO3 a c d ha hc hd, hInO3 a b d ha hb hd, ?_⟩
    rw [hSym_eq]
    refine ⟨by rw [hEb.2.1]; exact hxO'.2.2.1 (ref b) (ref c) (ref d) hEb.1 hEc.1 hEd.1,
      ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref c) hEb.1 hEc.1,
       by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b c hb hc).1⟩,
      by rw [hSym_bc]; exact ⟨by rw [hEc.2.1]; exact hxO''.2.1 (ref c) (ref d) hEc.1 hEd.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht'']; exact (hOvC c d hc hd).1⟩,
      ⟨by rw [hEb.2.1]; exact hxO'.2.1 (ref b) (ref d) hEb.1 hEd.1,
       by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact (hOvC b d hb hd).1⟩⟩
  have hModAt' : ∀ x ∈ W0, OpIsLocallyStandardModuleAtV2 O' x ∧
      (h4HasOrder0SymbolLawAt O x → h4HasOrder0SymbolLawAt O' x) ∧
      (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) := by
    intro x hx
    have hMod_x := hModO_at x hx.1.2
    have hDom_sub : ∀ a, O'.modDom x a ⊆ O.modDom x (ref a) := fun a ⟨q, t⟩ ⟨ht, hIn⟩ =>
      (hMod_x.2.1 (ref a) q t).mpr ⟨ht, (hCoord_W0 x hx _ _ q a hIn).1⟩
    have hDom_open : ∀ a, IsOpen (O'.modDom x a) := by
      intro a; rw [Metric.isOpen_iff]; intro ⟨q, t⟩ ⟨ht, hIn⟩
      have hIn_ev := (continuous_const.prodMk continuous_id).continuousAt.eventually
        (h4c1_atlas_inChart_open hAt' (hQ'_hol _ _) ⟨hWhol'_sub hx.1.1.1.2, trivial⟩ hIn)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (Filter.inter_mem
          ((continuous_snd.continuousAt (x := (q, t))).preimage_mem_nhds (isOpen_ne.mem_nhds ht))
          ((continuous_fst.continuousAt (x := (q, t))).eventually hIn_ev))
      exact ⟨δ, hδ_pos, fun ⟨q', t'⟩ hqt' => hδ (Metric.mem_ball.mp hqt')⟩
    have hLift_to_O : ∀ a U W, OpModDomLiftsInto O' x a U W → OpModDomLiftsInto O x (ref a) U W := by
      intro a U W ⟨hOU, hCU, hUsub, hOW, hCW, hWsub, hL⟩
      refine ⟨hOU, hCU, hUsub.trans fun _ h => h.1, hOW, hCW, hWsub.trans (hDom_sub a), fun pt hpt => ?_⟩
      obtain ⟨hIn', hMem⟩ := hL pt hpt
      have hC := hCoord_W0 x hx _ _ pt.1 a hIn'
      exact ⟨hC.1, by rwa [← hC.2.1]⟩
    have hOv_sub : ∀ a b, opModDomOv O' x a b ⊆ opModDomOv O x (ref a) (ref b) := fun a b pt h =>
      ⟨hDom_sub a h.1, h.2.1, h.2.2.1, (hCoord_W0 x hx _ _ pt.1 a h.2.2.2.1).1, (hCoord_W0 x hx _ _ pt.1 b h.2.2.2.2.1).1,
       by rw [← (hCoord_W0 x hx _ _ pt.1 a h.2.2.2.1).2.1]; exact h.2.2.2.2.2.1.1, hDom_sub b h.2.2.2.2.2.2⟩
    have hDom3_sub : ∀ a b c, opModDom3 O' x a b c ⊆ opModDom3 O x (ref a) (ref b) (ref c) := fun a b c pt h =>
      ⟨⟨hOv_sub a b h.1.1, hOv_sub a c h.1.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
       (hCoord_W0 x hx _ _ pt.1 c h.2.2.2.2.2.1).1,
       by rw [← (hCoord_W0 x hx _ _ pt.1 a h.1.1.2.2.2.1).2.1]; exact h.2.2.2.2.2.2.1.1,
       hOv_sub b c h.2.2.2.2.2.2.2⟩
    have hOv_to_O : ∀ a b W_src W_tgt, OpModOvPair O' x a b W_src W_tgt →
        OpModOvPair O x (ref a) (ref b) W_src W_tgt := by
      intro a b W_src W_tgt ⟨hOs, hCs, hSub_s, hOt, hCt, hSub_t, hMap⟩
      exact ⟨hOs, hCs, hSub_s.trans (hOv_sub b a), hOt, hCt, hSub_t.trans (hOv_sub a b), hMap⟩
    have hModX : OpIsLocallyStandardModuleAtV2 O' x := by
      refine ⟨fun a => ⟨hDom_open a, fun pt hpt => ⟨hpt.1, fun c hc => ⟨mul_ne_zero hc hpt.1, hpt.2⟩⟩⟩,
        fun _ _ _ => Iff.rfl,
        fun a pt hpt => by
          have hC := hCoord_W0 x hx _ _ pt.1 a hpt.2
          exact ⟨by rw [hC.2.1]; exact (hCovO_at x hx.1.1.2 _ _ pt.1 pt.2 hpt.1).1 (ref a) hC.1,
            by rw [h4c1_phaseToContact_contactToPhase _ hpt.1]; exact hC.2.2⟩,
        hWsky'_cov x hx.2,
        fun a U W m d P1 P2 m1 m2 hL => hMod_x.2.2.2.2.1 (ref a) U W m d P1 P2 m1 m2 (hLift_to_O a U W hL),
        fun a U W m d P v hL => hMod_x.2.2.2.2.2.1 (ref a) U W m d P v (hLift_to_O a U W hL),
        fun a U W d v hL => hMod_x.2.2.2.2.2.2.1 (ref a) U W d v (hLift_to_O a U W hL),
        fun a U W m1 m2 d P Q v hL => hMod_x.2.2.2.2.2.2.2.1 (ref a) U W m1 m2 d P Q v (hLift_to_O a U W hL),
        fun a U W m d P1 P2 v hL => hMod_x.2.2.2.2.2.2.2.2.1 (ref a) U W m d P1 P2 v (hLift_to_O a U W hL),
        fun a U W m d c P v hL => hMod_x.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d c P v (hLift_to_O a U W hL),
        fun a U W m d P m1 m2 hL => hMod_x.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d P m1 m2 (hLift_to_O a U W hL),
        fun a U W m d c P v hL => hMod_x.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W m d c P v (hLift_to_O a U W hL),
        fun a U W P v hL => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) U W P v (hLift_to_O a U W hL),
        ?_,
        fun a b W_src W_tgt hOv => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) W_src W_tgt (hOv_to_O a b W_src W_tgt hOv),
        fun a b => let ⟨inv, hinv⟩ := hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b);
          ⟨inv, fun W_s W_t h1 h2 => hinv W_s W_t (hOv_to_O a b W_s W_t h1) (hOv_to_O b a W_t W_s h2)⟩,
        fun a b U_s U_t W_s W_t hOv hLs hLt hUt hMap =>
          hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) U_s U_t W_s W_t
            (hOv_to_O a b W_s W_t hOv) (hLift_to_O b U_s W_s hLs) (hLift_to_O a U_t W_t hLt)
            (hUt.trans fun _ h => h.1) (fun q hq => by rw [← hSym_eq_O a b q (hUt hq)]; exact hMap hq),
        fun a W d v hOv => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) W d v (hOv_to_O a a W W hOv),
        fun a b c W_k W_3 hWk hWk_sub hW3 hW3_sub hMap =>
          hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) (ref c) W_k W_3 hWk
            (fun pt hpt => ⟨hOv_sub c b (hWk_sub hpt).1, hOv_sub c a (hWk_sub hpt).2⟩)
            hW3 (hW3_sub.trans (hDom3_sub a b c)) hMap,
        fun a b q t hqt => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) (ref b) q t
          (hOv_sub a b hqt),
        fun a pt hpt => hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) pt (hDom_sub a hpt),
        fun a b pt hpt => by
          have hC := hCoord_W0 x hx _ _ pt.1 a hpt.1.2
          have hOvC : atlasCoord C'.phi (C'.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) a ∈ C'.O a b := by
            have hMem := hpt.2.2.2.2.2.1.2
            rwa [h4c1_phaseToContact_contactToPhase _ hpt.1.1] at hMem
          dsimp only [O']
          rw [(hRefC.2.2.1 a b _ hOvC).2.1, hC.2.1]
          exact hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ref a) (ref b) pt (hOv_sub a b hpt)⟩
      intro a pt0 hpt0
      obtain ⟨V, rZ, rTh, φ_st, straight, iso, isoInv, hOV, hPreV, hq0V, hrZ, hrTh,
        hVdom, hAna_st, hMap_st, hHom_st, hSymp_st, hLam0_st, hSheaf_st, hIso_st⟩ :=
        hMod_x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref a) pt0 (hDom_sub a hpt0)
      let q0 : H3ModQ := ![pt0.1.1, pt0.1.2]
      have hCont_q : ContinuousAt (fun q : H3ModQ => (x, (q 0, q 1))) q0 :=
        continuousAt_const.prodMk ((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt)
      have hIn_ev := hCont_q.eventually (h4c1_atlas_inChart_open hAt' (hQ'_hol _ _) ⟨hWhol'_sub hx.1.1.1.2, trivial⟩ hpt0.2)
      obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem (hOV.mem_nhds hq0V) hIn_ev)
      let pt_std : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
      have hpt_std_mem : pt_std ∈ h3Tube V rZ rTh :=
        ⟨by simp [pt_std], by have heq : h3BaseQ pt_std = q0 := (by ext i; fin_cases i <;> rfl); simpa only [heq] using hq0V,
         by simp [pt_std, hrZ], by simp [pt_std, hrTh], by simp [pt_std, hrTh]⟩
      obtain ⟨t', ht'_ne, hφ_std⟩ := hLam0_st pt_std ⟨hpt_std_mem, ⟨by simp [pt_std], by simp [pt_std], by simp [pt_std], by simp [pt_std]⟩⟩
      have hφ_std_y : f1PhaseToContact (φ_st pt_std) ∈ C'.U a := by
        rw [hφ_std, h4c1_phaseToContact_contactToPhase _ ht'_ne]
        have hq2 : (h3BaseQ pt_std 0, h3BaseQ pt_std 1) = pt0.1 := rfl
        rw [hq2, ← (hCoord_W0 x hx _ _ pt0.1 a hpt0.2).2.1]; exact (hCoord_W0 x hx _ _ pt0.1 a hpt0.2).2.2
      have hCont_p2c : ContinuousAt (fun w => f1PhaseToContact (φ_st w)) pt_std :=
        (h4c1_phaseToContact_continuousOn.continuousAt
          (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd) |>.mem_nhds
            ((hU_sec (ref a)).1 (hMap_st hpt_std_mem)))).comp (hAna_st pt_std hpt_std_mem).continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hCont_p2c.preimage_mem_nhds ((hAt'.1 a).mem_nhds hφ_std_y))
      let ε := min ε1 (δ / 2); let rZ' := min rZ (δ / 2); let rTh' := min rTh (δ / 2)
      have hε_pos : 0 < ε := lt_min hε1_pos (half_pos hδ_pos)
      have hrZ'_pos : 0 < rZ' := lt_min hrZ (half_pos hδ_pos)
      have hrTh'_pos : 0 < rTh' := lt_min hrTh (half_pos hδ_pos)
      let V' : Set H3ModQ := Metric.ball q0 ε
      have hV'_sub : V' ⊆ V := fun q hq => (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))).1
      have hTube_sub : h3Tube V' rZ' rTh' ⊆ h3Tube V rZ rTh := fun w hw =>
        ⟨hw.1, hV'_sub hw.2.1, lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
         lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
      have hMap_UOp' : Set.MapsTo φ_st (h3Tube V' rZ' rTh') (UOp' a) := by
        intro w hw
        refine ⟨hMap_st (hTube_sub hw), ?_⟩
        have hp0 : w.2 0 ≠ 0 := hw.1
        let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
        have hdist : dist wn pt_std < δ := by
          rw [Prod.dist_eq]; refine max_lt ?_ ?_
          · rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
            · simpa [wn, pt_std, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · exact ((dist_le_pi_dist (![w.1 1, w.1 2] : H3ModQ) q0 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · exact ((dist_le_pi_dist (![w.1 1, w.1 2] : H3ModQ) q0 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          · rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
            · simp [wn, pt_std, inv_mul_cancel₀ hp0, hδ_pos]
            · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh' := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
              simpa [wn, pt_std, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh' := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
              simpa [wn, pt_std, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
        have hMem := hδ hdist
        have hHom := hHom_st w (hTube_sub hw) (w.2 0)⁻¹ (inv_ne_zero hp0)
        dsimp only [wn] at hMem; rw [hHom, h4c1_phaseToContact_conic (inv_ne_zero hp0)] at hMem; exact hMem
      refine ⟨V', rZ', rTh', φ_st, straight, iso, isoInv,
        Metric.isOpen_ball, (convex_ball q0 ε).isPreconnected, Metric.mem_ball_self hε_pos,
        hrZ'_pos, hrTh'_pos, fun q hq t ht => ⟨ht, (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))).2⟩,
        hAna_st.mono hTube_sub, hMap_UOp', fun q hq => hHom_st q (hTube_sub hq), fun q hq => hSymp_st q (hTube_sub hq),
        fun q ⟨hq1, hq2⟩ => by
          obtain ⟨t'', ht''_ne, hφ''⟩ := hLam0_st q ⟨hTube_sub hq1, hq2⟩
          have hIn'' := (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp hq1.2.1) (min_le_left _ _))).2
          exact ⟨t'', ht''_ne, by dsimp only [O']; rw [hφ'', ← (hCoord_W0 x hx _ _ _ a hIn'').2.1]⟩,
        fun V1 V2 hOV1 hCV1 hV1 hOV2 hCV2 hV2 hM =>
          hSheaf_st V1 V2 hOV1 hCV1 (hV1.trans fun _ h => h.1) hOV2 hCV2 (hV2.trans hTube_sub) hM,
        fun V'' hOV'' hV''sub => ?_⟩
      have hW_eq : {pt ∈ O'.modDom x a | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} =
          {pt ∈ O.modDom x (ref a) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} := by
        ext ⟨q, t⟩; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨h1, h2⟩ => ⟨hDom_sub a h1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
        exact ⟨((hMod_x.2.1 (ref a) q t).mp h1).1, (hε1 (lt_of_lt_of_le (Metric.mem_ball.mp (hV''sub h2)) (min_le_left _ _))).2⟩
      have hIso'' := hIso_st V'' hOV'' (hV''sub.trans hV'_sub)
      rw [hW_eq]
      exact ⟨hIso''.1, hIso''.2.1, hIso''.2.2.1, hIso''.2.2.2.1, hIso''.2.2.2.2.1,
        fun U' rZ1 rTh1 hrZ1 hrZ1' hrTh1 hrTh1' hOU' hCU' hU'sub hM =>
          hIso''.2.2.2.2.2 U' rZ1 rTh1 hrZ1 (hrZ1'.trans (min_le_left _ _)) hrTh1
            (hrTh1'.trans (min_le_left _ _)) hOU' hCU' (hU'sub.trans fun _ h => h.1) hM⟩
    refine ⟨hModX, fun hSym0 a U W P v hL hP hv pt hpt => ?_, hDom_sub⟩
    have h1 := hSym0 (ref a) U W P v (hLift_to_O a U W hL) hP hv pt hpt
    dsimp only [O'] at h1 ⊢
    rw [(hCoord_W0 x hx _ _ pt.1 a (hL.2.2.2.2.2.2 pt hpt).1).2.1]; exact h1
  have hMod' : OpIsLocallyStandardModuleV2 O' := by
    refine ⟨W0, hW0_nhds, hW0_is, fun x hx => (hModAt' x hx).1,
      fun a x hx pt hpt => hSkyFrame_ana (ref a) x hx.1.2 pt ((hModAt' x hx).2.2 a hpt),
      fun a b ab1 ab2 x hx p ha hb => hRoot_ana (ref a) (ref b) ab1 ab2 x hx.1.2 p
        (hCoord_W0 x hx ab1 ab2 p a ha).1 (hCoord_W0 x hx ab1 ab2 p b hb).1,
      fun a ab1 ab2 x hx p ha => hRoot_diag (ref a) ab1 ab2 x hx.1.2 p (hCoord_W0 x hx ab1 ab2 p a ha).1,
      fun a b c ab1 ab2 x hx p ha hb hc => hRoot_coc (ref a) (ref b) (ref c) ab1 ab2 x hx.1.2 p
        (hCoord_W0 x hx ab1 ab2 p a ha).1 (hCoord_W0 x hx ab1 ab2 p b hb).1 (hCoord_W0 x hx ab1 ab2 p c hc).1,
      fun a b x σ τ p hx h1 h2 ha hb => hRoot_p1 (ref a) (ref b) x σ τ p hx.1.2 h1 h2
        (hCoord_W0 x hx σ.1 σ.2 p a ha).1 (hCoord_W0 x hx σ.1 σ.2 p b hb).1,
      fun a b => ⟨(hBase_ana (ref a) (ref b)).1.mono fun _ hx => hx.1.2, fun x hx => (hBase_ana (ref a) (ref b)).2 x hx.1.2⟩,
      fun a x hx => hBase_diag (ref a) x hx.1.2,
      fun a b c x hx => hBase_coc (ref a) (ref b) (ref c) x hx.1.2,
      fun x hx => hCone_sys x hx.1.2,
      fun I J q hq => (hCone_ana I J q hq).mono fun _ hx => hx.1.2,
      hFrame_ana.mono fun _ hx => hx.1.2, fun x hx => hFrame_ne x hx.1.2, ?_⟩
    obtain ⟨hH, hH1, hH2, hH3⟩ := hConeH
    exact ⟨hH, fun x hx => hH1 x hx.1.2, fun I q hq => (hH2 I q hq).mono fun _ hx => hx.1.2, fun x hx => hH3 x hx.1.2⟩
  have hMarg' : OpHasSymbolAndRootMargins O' := by
    obtain ⟨hGev, W_m, hWm_nhds, rLo, rHi, fLo, fHi, hrLo, hrLe, hfLo, hfLe, hfB, hrB⟩ := hMarg
    refine ⟨fun a b K hK hKsub => hGev (ref a) (ref b) K hK (hKsub.trans fun _ h => h.1),
      W_m ∩ W0, Filter.inter_mem hWm_nhds hW0_nhds, rLo, rHi, fLo, fHi, hrLo, hrLe, hfLo, hfLe,
      fun x hx => hfB x hx.1, fun a b ab1 ab2 x hx p hp1 hp2 ha hb =>
        hrB (ref a) (ref b) ab1 ab2 x hx.1 p hp1 hp2
          (hCoord_W0 x hx.2 ab1 ab2 p a ha).1 (hCoord_W0 x hx.2 ab1 ab2 p b hb).1⟩
  have hO' : IsIndependentOperatorObjectV2 Lam O' := by
    refine ⟨hSQ', hSheaf',
      fun a b c V_k V_i hOVk hCVk hVk hOVi hCVi hVi hMap =>
        hTriple (ref a) (ref b) (ref c) V_k V_i hOVk hCVk (hVk.trans fun _ h => h.1)
          hOVi hCVi (hVi.trans fun _ h => h.1)
          (fun q hq => by rw [← hSym_eq_O a c q (hVi hq).2.2.2]; exact hMap hq),
      fun a y hy w => by dsimp only [O']; rw [hRefC.2.2.2.1 a y hy]; exact hDarb (ref a) y (hRefC.1 a hy) w,
      fun a => ⟨fun _ h => (hU_sec (ref a)).1 h.1, fun _ h => h.2⟩,
      fun a b => ⟨fun _ h => h.2, hOOp'_sym a b⟩,
      fun _ _ _ _ h => h.2.2.1, fun _ _ _ _ _ h => h.2.2.2.2,
      hPhaseCov', fun a b => ?_, fun a => ⟨fun q hq => (hU1_diag (ref a)).1 q hq.1, fun q hq => (hU1_diag (ref a)).2 q hq.1⟩,
      fun a b c => ⟨fun q hq => (hU1_coc (ref a) (ref b) (ref c)).1 q hq.1, fun q hq => (hU1_coc (ref a) (ref b) (ref c)).2 q hq.1⟩,
      by rw [hOpToCal]; exact hC', hMod', hMarg'⟩
    have hU := hU1_mem (ref a) (ref b)
    have hSub : OOp' a b ⊆ O.OOp (ref a) (ref b) := fun _ h => h.1
    exact ⟨⟨fun d hd q hq => hU.1.1 d hd q (hSub hq),
         hOOp'_open a b, hOOp'_conic a b,
         fun r => ⟨(hU.1.2.2.2.1 r).1.mono hSub, fun q hq => (hU.1.2.2.2.1 r).2 q (hSub hq)⟩,
         fun K hK hKsub => hU.1.2.2.2.2 K hK (hKsub.trans hSub)⟩,
      ⟨fun d hd q hq => hU.2.1.1 d hd q (hSub hq), fun q hq => hU.2.1.2 q (hSub hq)⟩,
      fun q hq => by
        dsimp only [O']
        rw [(hRefC.2.2.1 a b _ hq.2).2.1, (hRefC.2.2.1 a b _ hq.2).2.2]
        exact hU.2.2 q hq.1⟩
  have hRef' : IsOpFiniteRefinementV2 O O' ref := by
    obtain ⟨W_pc, hWpc_nhds, _, hWpc⟩ := hPhaseCov'
    exact ⟨fun a => ⟨rfl, hRefC.1 a, fun _ h => h.1⟩,
      fun a b => ⟨hRefC.2.1 a b, fun _ h => h.1⟩,
      fun _ _ _ _ h => h.1, fun _ _ _ _ _ h => h.1,
      hRefC.2.2.2.2.1,
      Filter.mem_of_superset hWpc_nhds fun x hx ab1 ab2 z t ht => ⟨(hWpc x hx ab1 ab2 z t ht).1, (hWpc x hx ab1 ab2 z t ht).2.1⟩,
      hRefC.2.2.1, hRefC.2.2.2.1,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      Filter.mem_of_superset hW0_nhds fun x hx =>
        ⟨(hModAt' x hx).2.2, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
         fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      hRefC.2.2.2.2.2.1, hRefC.2.2.2.2.2.2, rfl, rfl⟩
  exact ⟨O', hOpToCal, hO', hRef', fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
