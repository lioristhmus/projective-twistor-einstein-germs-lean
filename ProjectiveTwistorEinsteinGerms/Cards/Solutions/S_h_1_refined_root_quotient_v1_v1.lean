module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_root_quotient_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

theorem S_h_1_refined_root_quotient_v1_v1 : T_h_1_refined_root_quotient_v1 := by
  intro ι κ _ O R ref x hAtlas hFine hNear a U W p hL hp
  obtain ⟨hSky, _, hDom, hAct, _, _⟩ := hNear.self_of_nhds
  have hAxis (q : (ℂ × ℂ) × ℂ) (hq : q ∈ W) :
      AtlasInChart O.OY (O.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 q.1) (ref a) ∧
      h1SymbolSkyLift R x a q = h1SymbolSkyLift O x (ref a) q := by
    let σ := R.modPatch a
    let P := O.Q x σ.1 σ.2 q.1
    let y := atlasCoord R.phiY (R.Q x σ.1 σ.2 q.1) a
    have hSame : AtlasSame O.OY O.phiY (ref a, y) P :=
      (hSky σ.1 σ.2 q.1).2 a (hL.2.2.2.2.2.2 q hq).1 |>.1
    have hInP : AtlasInChart O.OY P (ref a) := by
      have hi := hAtlas.2.2.2.2.1 (ref a) P.1 hSame.1
      rw [hSame.2] at hi
      exact hi
    have hCoord : atlasCoord O.phiY P (ref a) = y := by
      have hv := hAtlas.2.2.2.2.2.1 (ref a) P.1 y hSame.1
      rw [hSame.2] at hv
      exact hv
    have hPatch : σ = O.modPatch (ref a) := (hFine.1 a).1
    have hLift : h1SymbolSkyLift R x a q = f1ContactToPhase (atlasCoord O.phiY P (ref a)) q.2 := by
      rw [hCoord]
      rfl
    unfold h1SymbolSkyLift
    rw [← hPatch]
    exact ⟨hInP, hLift⟩
  have hOld : OpModDomLiftsInto O x (ref a) U W := by
    refine ⟨hL.1, hL.2.1, hL.2.2.1.trans (hFine.1 a).2.2, hL.2.2.2.1,
      hL.2.2.2.2.1, hL.2.2.2.2.2.1.trans (hDom a), ?_⟩
    intro q hq
    have hqL := (hAxis q hq).2
    refine ⟨(hAxis q hq).1, ?_⟩
    change h1SymbolSkyLift O x (ref a) q ∈ U
    rw [← hqL]
    exact (hL.2.2.2.2.2.2 q hq).2
  let S := H1SymbolSection W
  let Rf := H1SymbolFiberRel R x a U W p
  let Rc := H1SymbolFiberRel O x (ref a) U W p
  have hAdd (P : F1ZSym) (hP : f1ZIsAnalytic 0 U P) (v w : S) :
      opModEqOn W (opModAdd w.val (R.modAct x a P v.val))
        (opModAdd w.val (O.modAct x (ref a) P v.val)) := by
    have h := hAct a U W 0 0 P v.val hL hP v.property
    intro n q hq
    change w.val n q.1 q.2 + R.modAct x a P v.val n q.1 q.2 =
      w.val n q.1 q.2 + O.modAct x (ref a) P v.val n q.1 q.2
    rw [h n q hq]
  have hfc (v w : S) (h : Rf v w) : Rc v w := by
    cases h with
    | agree h => exact .agree h
    | lower v hv h => exact .lower v hv h
    | balance P hP v' w' ha hb =>
      refine .balance P hP v' w' (fun n q hq => (ha n q hq).trans (hAdd P hP v' w' n q hq)) ?_
      rw [← (hAxis p hp).2]
      exact hb
  have hcf (v w : S) (h : Rc v w) : Rf v w := by
    cases h with
    | agree h => exact .agree h
    | lower v hv h => exact .lower v hv h
    | balance P hP v' w' ha hb =>
      refine .balance P hP v' w' (fun n q hq => (ha n q hq).trans (hAdd P hP v' w' n q hq).symm) ?_
      rw [(hAxis p hp).2]
      exact hb
  let e : Quot Rf ≃ Quot Rc :=
    { toFun := Quot.lift (Quot.mk Rc) (fun v w h => Quot.sound (hfc v w h))
      invFun := Quot.lift (Quot.mk Rf) (fun v w h => Quot.sound (hcf v w h))
      left_inv := fun v => Quot.inductionOn v (fun _ => rfl)
      right_inv := fun v => Quot.inductionOn v (fun _ => rfl) }
  refine ⟨hOld, e, (hAxis p hp).2, fun _ => rfl, fun _ => rfl, ?_⟩
  intro K hx
  exact ⟨(K.chart x hx (ref a) U W p hOld hp).rootRead ∘ e, rfl, fun _ => rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
