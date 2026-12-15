module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_cut_tractor_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_cut_affine_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_qfiber_evaluation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_eval_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology Metric

theorem S_4_3_two_cut_tractor_transition_v1 (hTwo : T_4_3_two_cut_affine_lift)
    (hEval : T_4_3_tractor_qfiber_evaluation) (hSky : T_4_3_sky_eval_transition)
    (hLin : T_4_2_tractor_linear) : T_4_3_two_cut_tractor_transition := by
  intro Λ ι U O φ α c Q G H I Y T hObj E A ιI ξ Hm hFrame hNormal g hg
    F γ transport ρ R K Tm hR hρ hTm hF hFlow hG hk
    κ U' O' φ' α' c' Q' G' H' I' Y' T' lab hU hOver hTractor P P' z₀ z₀' hP hP'
    q q' i i' j j' C hSame
  let y₀ := atlasCoord φ q i
  let y₀' := atlasCoord φ q' i'
  let a := P.sourceSpin.1
  let b := P.sourceSpin.2
  let a' := P'.sourceSpin.1
  let b' := P'.sourceSpin.2
  let d := lab j
  let p := (p1Hat d.1,p1Hat d.2)
  let J := rayTractorSplit Λ A ιI ξ
  have ha := hObj.1.1.1
  have hRec : RayRecovers O φ Q G H I Y T g := ⟨E,A,ιI,ξ,Hm,hFrame,hg⟩
  obtain ⟨W,hW,hRun⟩ := hEval Λ ι U O φ α c Q G H I Y T hObj.1 E A ιI ξ Hm hFrame hNormal g hg
  let W₀ : Set MPt := {x | x ∈ W ∧ IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x ∧
    IsSkyAt O φ α c Q x}
  have hW₀ : W₀ ∈ 𝓝 (0 : MPt) :=
    (show ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W from hW).and (hFrame.and hObj.1.1.2.2.2)
  obtain ⟨δ,τ,hδ,_,_,hTwoCuts⟩ := hTwo Λ ι U O φ α c Q G H I Y T hObj g hRec F γ ρ R K Tm
    hR hρ hTm hF hFlow hG hk κ U' O' φ' α' Q' lab hU hOver W₀ hW₀ P P' z₀ z₀' hP hP' hSame
  have hAligned : ∀ᶠ y in 𝓝 y₀,
      AtlasSame O' φ' (j,P.forward y) (j',P'.forward (φ i i' y)) ∧
      C P' (φ i i' y) * G' j j' (P.forward y) = G i i' y * C P y := by
    filter_upwards [hTwoCuts,hP.2.2.2.2.2.1] with y hy hc
    let y' := φ i i' y
    let w := P.forward y
    let w' := P'.forward y'
    let x := hitBase d w
    let k := canonDir F d w
    let f := γ x k
    let z := fun t => (P.box.symm (y,f t p)).2
    let M := fun t => Matrix.of fun l h => E (f t) h a b (z t) i l
    let D := ball (0 : ℂ) δ
    obtain ⟨hS,hS',hBase,hEnd,hAtEnd,hHit,hTime,hZ₀,hLift⟩ := hy
    have hx : x = (P.box.symm (y,0)).1 := hBase
    have ht : f (τ y) = (P'.box.symm (y',0)).1 := hEnd
    have hTarget : AtlasSame O' φ' (j,w) (j',w') := hS'
    have hGo : w ∈ canonChart R d := hU j ▸ hc.2.2.2.2.1
    have hxR : ‖x‖ < R := hGo.1
    have hkK : ‖k‖ < K := hk d x (hitDir w) hxR hGo.2.1 hGo.2.2
    have hTime' : τ y ∈ D := hTime
    have heval := hRun γ transport R K Tm hFlow hTractor.1 x k hxR hkK D isOpen_ball
      (convex_ball _ _) (mem_ball_self hδ) a b i y z
      (fun t ht => ⟨(hLift t ht).1,(hLift t ht).2.1.1,(hLift t ht).2.2⟩) (τ y) hTime'
    have hEvalAtEnd := hLift (τ y) hTime'
    have hwFrame : IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm (f (τ y)) :=
      hEvalAtEnd.2.1.2.1
    have hsAt : IsSkyAt O φ α c Q (f (τ y)) := hEvalAtEnd.2.1.2.2
    have hEvalEnd :
        (Matrix.of fun l h => E (f (τ y)) h a' b' (P'.box.symm (y',0)).2 i' l) =
        G i i' y * M (τ y) :=
      hSky ι U O φ (Q (f (τ y))) G (E (f (τ y))) ha hsAt.1 hsAt.2.1 hwFrame.1
        a b a' b' (z (τ y)) (P'.box.symm (y',0)).2 i i' y y'
        hEvalAtEnd.2.2.2 hAtEnd hS
    obtain ⟨scale,hhit⟩ := hHit
    obtain ⟨hTmem,τ₀,_,hUnique,hRead⟩ := hTractor.2.1 j j' w hTarget.1
    have hCoord : φ' j j' w = w' := hTarget.2
    have hm : w' ∈ U' j' := hCoord ▸ hTmem
    have hτ : τ y = τ₀ := (hUnique w' scale (τ y) hm hhit).2
    have hFend : hitBase (lab j') (φ' j j' w) = f (τ y) := by
      rw [hCoord]
      exact hhit.2.1.symm
    have hTransportMat :
        trFrameMat (F (f (τ y))) * G' j j' w = transport x k (τ y) * trFrameMat (F x) := by
      apply Matrix.ext
      intro l h
      have hv := congrFun (hRead (Pi.single h 1)) l
      change trFrame (F (hitBase (lab j') (φ' j j' w))) ((G' j j' w).mulVec (Pi.single h 1)) l =
        ((transport x k τ₀).mulVec (trFrame (F x) (Pi.single h 1))) l at hv
      rw [hFend, ← hτ, ← hLin.2.2.1, ← hLin.2.2.1, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec] at hv
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hv
    have ht₀ : f 0 = x := (hFlow.2 x k hxR hkK).1
    have hz₀' : z 0 = (P.box.symm (y,0)).2 := hZ₀
    have hCstart : M 0 * J x * trFrameMat (F x) = C P y := by
      change (Matrix.of fun l h => E (f 0) h a b (z 0) i l) * J x * trFrameMat (F x) =
        rayIncidenceTractorMap Λ E A ιI ξ F P y
      simp only [rayIncidenceTractorMap,ht₀,hz₀',hx]
      rfl
    have hCend : C P' y' = (G i i' y * M (τ y)) * J (f (τ y)) * trFrameMat (F (f (τ y))) := by
      change (Matrix.of fun l h => E (P'.box.symm (y',0)).1 h a' b' (P'.box.symm (y',0)).2 i' l) *
        J (P'.box.symm (y',0)).1 * trFrameMat (F (P'.box.symm (y',0)).1) = _
      rw [← ht,hEvalEnd]
    have hTransport :
        M (τ y) * J (f (τ y)) * transport x k (τ y) = M 0 * J x := heval
    refine ⟨hTarget,?_⟩
    change C P' y' * G' j j' w = G i i' y * C P y
    calc
      _ = G i i' y * (M (τ y) * J (f (τ y)) * (trFrameMat (F (f (τ y))) * G' j j' w)) := by
        rw [hCend]
        simp only [Matrix.mul_assoc]
      _ = G i i' y * ((M (τ y) * J (f (τ y)) * transport x k (τ y)) * trFrameMat (F x)) := by
        rw [hTransportMat]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTransport,hCstart]
  have hp₁ : Tendsto (Prod.fst : ((Fin 5 → ℂ) × (Fin 5 → ℂ)) → (Fin 5 → ℂ))
      (𝓝 (y₀,y₀')) (𝓝 y₀) := continuous_fst.continuousAt.tendsto
  filter_upwards [hp₁.eventually hAligned] with u hu h
  have hcoord : φ i i' u.1 = u.2 := h.2
  rw [← hcoord]
  exact hu

end ProjectiveTwistorEinsteinGerms.Cards
