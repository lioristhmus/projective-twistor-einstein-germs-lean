module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_root_quotient_v1

import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

private theorem refined_germ_analytic_mono {W Z : Set ((ℂ × ℂ) × ℂ)} {d : ℤ} {v : OpModSec}
    (ho : IsOpen Z) (hc : ∀ pt ∈ Z, pt.2 ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 → (pt.1, t * pt.2) ∈ Z)
    (hsub : Z ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d Z v := by
  have hsub' : opModToH3Set Z ⊆ opModToH3Set W := fun _ h => hsub h
  have hcont : Continuous (fun q : H3ModPt => ((q.1 0, q.1 1), q.2)) :=
    ((((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd)
  exact ⟨fun n hn q hq => hv.1 n hn q (hsub hq), ho.preimage hcont,
    fun pt hp c hc0 => (hc _ hp).2 c hc0, fun pt hp => (hc _ hp).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub',
      fun q hq c hc0 => (hv.2.2.2.2.1 r).2 q (hsub' hq) c hc0⟩,
    fun K hK hKW => hv.2.2.2.2.2 K hK (hKW.trans hsub')⟩

private theorem refined_germ_symbol_analytic_mono {U V : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (ho : IsOpen V) (hc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd p hp => hP.1 d hd p (hVU hp), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun p hp c hcn => (hP.2.2.2.1 r).2 p (hVU hp) c hcn⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem refined_germ_same_array
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι} {p : (ℂ × ℂ) × ℂ}
    {a b : H1RootGermRepV1 O x i p} (hU : a.U ⊆ b.U) (hW : a.W ⊆ b.W)
    (he : b.rep.val = a.rep.val) : H1RootGermRelV1 a b :=
  ⟨a.U, a.W, a.lift, a.at_point, Subset.rfl, hU, Subset.rfl, hW,
    a.rep, a.rep, fun _ _ _ => rfl, by rw [he]; exact fun _ _ _ => rfl, rfl⟩

private theorem refined_germ_coarse_fibre_restrict
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U V : Set F1PhasePt} {W Z : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hV : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hZ : IsOpen Z) (hZc : ∀ pt ∈ Z, pt.2 ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 → (pt.1, t * pt.2) ∈ Z)
    (hZW : Z ⊆ W) :
    ∃ f : H1SymbolFiber O x i U W p → H1SymbolFiber O x i V Z p,
      ∀ v : H1SymbolSection W, f (Quot.mk _ v) =
        Quot.mk _ ⟨v.val, refined_germ_analytic_mono hZ hZc hZW v.property⟩ := by
  let cut : H1SymbolSection W → H1SymbolSection Z :=
    fun v => ⟨v.val, refined_germ_analytic_mono hZ hZc hZW v.property⟩
  refine ⟨Quot.lift (fun v => Quot.mk _ (cut v)) ?_, fun _ => rfl⟩
  intro a b hr
  apply Quot.sound
  cases hr with
  | agree he => exact .agree (fun n q hq => he n q (hZW hq))
  | lower v hv he =>
    exact .lower (cut v) (refined_germ_analytic_mono hZ hZc hZW hv) (fun n q hq => he n q (hZW hq))
  | balance P hP v w ha hb =>
    exact .balance P (refined_germ_symbol_analytic_mono hV hVc hVU hP) (cut v) (cut w)
      (fun n q hq => ha n q (hZW hq)) (fun n q hq => hb n q (hZW hq))

theorem S_h_1_refined_root_germ_v1_v1 (hQuot : T_h_1_refined_root_quotient_v1) :
    T_h_1_refined_root_germ_v1 := by
  intro ι κ _ O R ref x a p hAtlas hFine hNear hStd hOU hCU hpR
  have hFibre := hQuot O R ref x hAtlas hFine hNear a
  have hSky := hNear.self_of_nhds.1
  have hAxis (q : (ℂ × ℂ) × ℂ) (hq : q ∈ R.modDom x a) :
      h1SymbolSkyLift R x a q = h1SymbolSkyLift O x (ref a) q := by
    let σ := R.modPatch a
    let P := O.Q x σ.1 σ.2 q.1
    let y := atlasCoord R.phiY (R.Q x σ.1 σ.2 q.1) a
    have hFineP := ((hStd.2.1 a q.1 q.2).1 hq).2
    have hSame : AtlasSame O.OY O.phiY (ref a, y) P := ((hSky σ.1 σ.2 q.1).2 a hFineP).1
    have hCoord : atlasCoord O.phiY P (ref a) = y := by
      have hv := hAtlas.2.2.2.2.2.1 (ref a) P.1 y hSame.1
      rw [hSame.2] at hv
      exact hv
    unfold h1SymbolSkyLift
    rw [← (hFine.1 a).1]
    change f1ContactToPhase y q.2 = f1ContactToPhase (atlasCoord O.phiY P (ref a)) q.2
    rw [hCoord]
  have hCut (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ))
      (hL : OpModDomLiftsInto O x (ref a) U W) :
      OpModDomLiftsInto R x a (U ∩ R.UOp a) (W ∩ R.modDom x a) := by
    refine ⟨hL.1.inter hOU, fun q hq t ht => ⟨hL.2.1 q hq.1 t ht, hCU q hq.2 t ht⟩,
      inter_subset_right, hL.2.2.2.1.inter (hStd.1 a).1,
      fun q hq => ⟨(hL.2.2.2.2.1 q hq.1).1,
        fun t ht => ⟨(hL.2.2.2.2.1 q hq.1).2 t ht, ((hStd.1 a).2 q hq.2).2 t ht⟩⟩,
      inter_subset_right, ?_⟩
    intro q hq
    have hin := ((hStd.2.1 a q.1 q.2).1 hq.2).2
    have hu : h1SymbolSkyLift R x a q ∈ R.UOp a := hStd.2.2.1 a q hq.2
    have hv : h1SymbolSkyLift R x a q ∈ U := by
      rw [hAxis q hq.2]
      exact (hL.2.2.2.2.2.2 q hq.1).2
    exact ⟨hin, hv, hu⟩
  let fineRep := H1RootGermRepV1 R x a p
  let coarseRep := H1RootGermRepV1 O x (ref a) p
  let coarsen (v : fineRep) : coarseRep :=
    ⟨v.U, v.W, Classical.choose (hFibre v.U v.W p v.lift v.at_point), v.at_point, v.rep⟩
  let cut (v : coarseRep) : fineRep :=
    let hL := hCut v.U v.W v.lift
    ⟨v.U ∩ R.UOp a, v.W ∩ R.modDom x a, hL, ⟨v.at_point, hpR⟩,
      ⟨v.rep.val, refined_germ_analytic_mono hL.2.2.2.1 hL.2.2.2.2.1 inter_subset_left v.rep.property⟩⟩
  have hCoarsen (r s : fineRep) (hr : H1RootGermRelV1 r s) :
      H1RootGermRelV1 (coarsen r) (coarsen s) := by
    obtain ⟨U, W, hL, hp, hu1, hu2, hw1, hw2, v, w, hr, hs, he⟩ := hr
    obtain ⟨hOld, e, _, he', _, _⟩ := hFibre U W p hL hp
    exact ⟨U, W, hOld, hp, hu1, hu2, hw1, hw2, v, w, hr, hs, by
      simpa only [he'] using congrArg e he⟩
  have hRestrict (r s : coarseRep) (hr : H1RootGermRelV1 r s) :
      H1RootGermRelV1 (cut r) (cut s) := by
    obtain ⟨U, W, hL, hp, hu1, hu2, hw1, hw2, v, w, hr, hs, he⟩ := hr
    let V := U ∩ R.UOp a
    let Z := W ∩ R.modDom x a
    have hL' : OpModDomLiftsInto R x a V Z := hCut U W hL
    obtain ⟨_, e, _, _, he', _⟩ := hFibre V Z p hL' ⟨hp, hpR⟩
    obtain ⟨g, hg⟩ := refined_germ_coarse_fibre_restrict
      (O := O) (x := x) (i := ref a) (U := U) (V := V) (W := W) (Z := Z) (p := p)
      hL'.1 hL'.2.1 inter_subset_left hL'.2.2.2.1 hL'.2.2.2.2.1 inter_subset_left
    let v' : H1SymbolSection Z :=
      ⟨v.val, refined_germ_analytic_mono hL'.2.2.2.1 hL'.2.2.2.2.1 inter_subset_left v.property⟩
    let w' : H1SymbolSection Z :=
      ⟨w.val, refined_germ_analytic_mono hL'.2.2.2.1 hL'.2.2.2.2.1 inter_subset_left w.property⟩
    have hCoarseEq : (Quot.mk (H1SymbolFiberRel O x (ref a) V Z p) v') = Quot.mk _ w' := by
      simpa only [hg, v', w'] using congrArg g he
    refine ⟨V, Z, hL', ⟨hp, hpR⟩,
      fun _ hq => ⟨hu1 hq.1, hq.2⟩, fun _ hq => ⟨hu2 hq.1, hq.2⟩,
      fun _ hq => ⟨hw1 hq.1, hq.2⟩, fun _ hq => ⟨hw2 hq.1, hq.2⟩,
      v', w', fun n q hq => hr n q hq.1, fun n q hq => hs n q hq.1, ?_⟩
    simpa only [he'] using congrArg e.symm hCoarseEq
  let e : H1RootGermV1 R x a p ≃ H1RootGermV1 O x (ref a) p :=
    { toFun := Quot.lift (fun v => Quot.mk _ (coarsen v)) (fun r s h => Quot.sound (hCoarsen r s h))
      invFun := Quot.lift (fun v => Quot.mk _ (cut v)) (fun r s h => Quot.sound (hRestrict r s h))
      left_inv := fun v => Quot.inductionOn v fun z => Quot.sound
        (refined_germ_same_array (a := cut (coarsen z)) (b := z) inter_subset_left inter_subset_left rfl)
      right_inv := fun v => Quot.inductionOn v fun z => Quot.sound
        (refined_germ_same_array (a := coarsen (cut z)) (b := z) inter_subset_left inter_subset_left rfl) }
  refine ⟨e, fun v => ⟨(coarsen v).lift, rfl⟩, ?_⟩
  intro v U W
  exact ⟨(cut v).lift, (cut v).at_point, (cut v).rep.property, rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
