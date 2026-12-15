module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_stored_affine_shift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_cocycles_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_cocycle
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

private theorem saStateEq {s t : P57State ℂ} (h : p57Column s = p57Column t) : s = t :=
  Prod.ext (Units.ext (congrFun h 0)) (congrFun h 1)

theorem S_h_1_stored_affine_shift_v1_v1 (hStoredCoc : T_6_3_stored_cocycles_affine_v1)
    (hAffCoc : T_5_7_affine_transition_cocycle) : T_h_1_stored_affine_shift_v1 := by
  intro k P a W B hain hNorm
  have hBuf := hNorm.2.1
  have hAff₀ : (0 : ℂ) ∈ ball 0 B.D.affineRadius := mem_ball_self hBuf.2.2.1
  have hAnalytic := hNorm.2.2.2.2.2.1
  have hFiber := hNorm.2.2.2.2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,margin,_,hPar⟩ := hBuf
  let cut (p : GenerationParam k × ℂ × P9Pt) : GenerationParam k × ℂ × (P9Pt × ℂ) :=
    (p.1,p.2.1,(p.2.2,0))
  have hcut s : AnalyticAt ℂ cut s :=
    analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_const))
  have an i j (s : GenerationParam k × ℂ × P9Pt) (hp : s.1 ∈ B.nearby)
      (hε : s.2.1 ∈ closedBall 0 B.Tc) (hz : (s.2.2,(0 : ℂ)) ∈ B.D.parent (.affine i j (Fin.last 5))) :
      AnalyticAt ℂ (fun u => h1StoredAffineShiftV1 (B.Y u.1 u.2.1) i j u.2.2) s :=
    (hAnalytic (.affine i j (Fin.last 5)) (cut s) ⟨hp,hε,hz⟩).comp_of_eq (hcut s) rfl
  refine ⟨?_,?_⟩
  · intro i j
    have hOpen : IsOpen (h1StoredAffineShiftParentV1 B i j) := by
      change IsOpen ((Prod.fst ⁻¹' B.nearby) ∩
        (((fun s : GenerationParam k × ℂ × P9Pt => s.2.1) ⁻¹' ball (0 : ℂ) B.Tc) ∩
          ((fun s : GenerationParam k × ℂ × P9Pt => (s.2.2,(0 : ℂ))) ⁻¹'
            B.D.parent (.affine i j (Fin.last 5)))))
      exact (hNorm.1.1.preimage continuous_fst).inter
        ((isOpen_ball.preimage (continuous_fst.comp continuous_snd)).inter
          ((hPar _).1.preimage ((continuous_snd.comp continuous_snd).prodMk continuous_const)))
    exact ⟨hOpen,fun s hs => an i j s hs.1 (ball_subset_closedBall hs.2.1) hs.2.2⟩
  intro p hp ε hε
  let Y := B.Y p ε
  let aB := h1StoredAffineShiftV1 Y
  have fb := hFiber p hp ε hε
  have hGeom := fb.2.2.2.2.1
  have hSec := fb.2.2.2.2.2.1
  have hFresh := fb.2.2.2.2.2.2.2.1
  have hBstored := (hStoredCoc k P a W B hain hNorm).1 p hp ε hε
  generalize hRay : B.ray p ε = S at hGeom hSec hFresh hBstored ⊢
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Yr,T⟩
  obtain ⟨hU,_,_,_,_,_,hCore,hAtlas,hBundle,hStored⟩ := hGeom
  obtain ⟨_,_,hTriple⟩ := hBstored
  have hParent i j z (hz : z ∈ O i j) :
      (z,(0 : ℂ)) ∈ B.D.parent (.affine i j (Fin.last 5)) :=
    ((hPar _).2.2.1) (hCore i j z hz 0 hAff₀ (Fin.last 5))
  have hEdge i j z (hz : z ∈ O i j) :
      ∃ (u : ℂˣ) (s t : P57State ℂ),
        (u : ℂ) = c i j z ∧
        p57Column s = (fun q => Y (.cauchy i q) z) ∧
        p57Column t = (fun q => Y (.cauchy j q) (φ i j z)) ∧
        let M := (p57Frame t)⁻¹ * storedOptical Y i j false z * p57Frame s
        aB i j z = p57Translation (M 0 1) u ∧
        ∀ w ∈ ball (0 : ℂ) B.D.affineRadius,
          storedAffine Y i j (z,w) = p57AffineMap (φ i j) (fun _ => u)
            (fun _ => p57Translation (M 0 1) u) (z,w) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,u,s,t,_,_,_,_,_,_,_,hu,_,_,_,hs,ht,_,hA,_⟩ := hFresh i j z hz
    refine ⟨u,s z,t (φ i j z),hu,hs,ht,?_,?_⟩
    · simpa only [aB, Y, h1StoredAffineShiftV1, p57AffineMap, p57Adapt, mul_zero, zero_add] using
        (hA 0 hAff₀).2
    · intro w hw
      apply Prod.ext
      · funext q
        exact (hA w hw).1 q
      · exact (hA w hw).2
  have hRead i j z (hz : z ∈ O i j) : ∀ t ∈ ball (0 : ℂ) B.D.affineRadius,
      storedAffine Y i j (z,t) = (φ i j z,(c i j z)⁻¹ * t + aB i j z) := by
    obtain ⟨u,s,r,hu,_,_,hShift,hA⟩ := hEdge i j z hz
    intro t ht
    rw [hA t ht, hShift]
    simp only [p57AffineMap, Units.val_inv_eq_inv_val, hu]
  refine ⟨⟨?_,?_,?_⟩,fun i j z hz => ⟨fun he => ⟨hp,he,hParent i j z hz⟩, hRead i j z hz⟩⟩
  · intro i j z hz
    have hι : AnalyticAt ℂ (fun y : P9Pt => (p,ε,y)) z := (analyticAt_const.prod
      (analyticAt_const.prod analyticAt_id))
    exact ((an i j (p,ε,z) hp hε (hParent i j z hz)).comp_of_eq hι rfl).differentiableAt.differentiableWithinAt
  · intro i z hz
    have hDiag := (hStoredCoc k P a W B hain hNorm).1 p hp ε hε
    rw [hRay] at hDiag
    have hPoint := (hDiag.1 i z (hU ▸ hz)).2.2.2 0 hAff₀
    exact congrArg Prod.snd hPoint
  · intro i j l z hz hw
    let y := φ i j z
    have hPoint := (hStored i j z hz).1
    have hCoc := hTriple i j l z hz (by rw [← hPoint]; exact hw)
    have hzL : z ∈ O i l := hCoc.1
    have hΦ := (hAtlas.2.2.2.2.2.2.1 i j l z hz hw).2
    have hBCoc : storedOptical Y j l false y * storedOptical Y i j false z = storedOptical Y i l false z := by
      dsimp only [y]
      rw [hPoint]
      exact hCoc.2.2.2.1
    have hCCoc : c j l y * c i j z = c i l z := by
      rw [(hStored j l y hw).2.1, (hStored i j z hz).2.1, (hStored i l z hzL).2.1]
      dsimp only [y]
      rw [hPoint]
      exact hCoc.2.2.1
    obtain ⟨uIJ,sI,sJ,huIJ,hsI,hsJ,hAIJ,_⟩ := hEdge i j z hz
    obtain ⟨uJL,tJ,sL,huJL,htJ,hsL,hAJL,_⟩ := hEdge j l y hw
    obtain ⟨uIL,tI,tL,huIL,htI,htL,hAIL,_⟩ := hEdge i l z hzL
    have hJ : tJ = sJ := saStateEq (htJ.trans hsJ.symm)
    have hI : tI = sI := saStateEq (htI.trans hsI.symm)
    have hL : tL = sL := saStateEq (by rw [htL, hsL]; exact congrArg (fun w : P9Pt => fun q : Fin 2 => Y (.cauchy l q) w) hΦ.symm)
    have hu : uIL = uJL * uIJ := by
      apply Units.ext
      rw [Units.val_mul,huIL,huJL,huIJ,hCCoc]
    have hzU := (hAtlas.2.1 i j).2 hz
    have hyU := (hAtlas.2.1 j l).2 hw
    have hlU : φ j l y ∈ U l := (hAtlas.2.1 l j).2 (hAtlas.2.2.2.2.1 j l hw)
    have hSecIJ : (storedOptical Y i j false z).mulVec (p57Column sI) = p57Column sJ := by
      rw [hsI,hsJ]
      exact (hSec.2 i j z hz hzU hyU).symm
    have hSecJL : (storedOptical Y j l false y).mulVec (p57Column sJ) = p57Column sL := by
      rw [hsJ,hsL]
      exact (hSec.2 j l y hw hyU hlU).symm
    have hDetIJ : (storedOptical Y i j false z).det = (uIJ : ℂ) :=
      (hStored i j z hz).2.2.2.2.2.trans huIJ.symm
    have hDetJL : (storedOptical Y j l false y).det = (uJL : ℂ) :=
      (hStored j l y hw).2.2.2.2.2.trans huJL.symm
    have hFormula := hAffCoc ℂ PUnit PUnit PUnit id id
      (fun _ => sL) (fun _ => sJ) (fun _ => sI)
      (fun _ => storedOptical Y j l false y) (fun _ => storedOptical Y i j false z)
      (fun _ => storedOptical Y i l false z) (fun _ => uJL) (fun _ => uIJ) ()
      hBCoc.symm hSecJL hSecIJ hDetJL hDetIJ
    change aB i l z = aB j l y + (c j l y)⁻¹ * aB i j z
    rw [hAIL,hAJL,hAIJ,hJ,hI,hL,hu,← huJL,← Units.val_inv_eq_inv_val]
    exact hFormula.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards

end
