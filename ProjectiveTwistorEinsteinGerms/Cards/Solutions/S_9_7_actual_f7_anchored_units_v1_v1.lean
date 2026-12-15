module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_f7_anchored_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_comparison_compatibility_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

private theorem fixedOppositeRay (hFlat : T_5_flat_charts_cocycle) (i j : K5Chart)
    {z : P9Pt} {q : F1PhasePt} (hz : CompactModelSkyOverlap i j z)
    (hq : q ∈ f1ConicSector) (hqz : f1PhaseToContact q = z) :
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let S := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
    let z' := k5Transition i j z
    CompactModelSkyOverlap j i z' ∧ R q ∈ f1ConicSector ∧ f1PhaseToContact (R q) = z' ∧ S (R q) = q := by
  intro R S z'
  obtain ⟨hOv,hPt⟩ := hFlat.2.1 i j z hz.2.1
  have hMult := (hFlat.2.2.1 i j i z hz.2.1 hOv).2.2
  rw [(hFlat.1 i z).2.2] at hMult
  change k5Multiplier j i z' * k5Multiplier i j z = 1 at hMult
  have hn : k5Multiplier i j z ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hMult
    exact zero_ne_one hMult
  let t := (k5Multiplier i j z)⁻¹ * q.2 0
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hn) hq
  have hR : R q = f1ContactToPhase z' t := by
    change f1ContactToPhase (k5Transition i j (f1PhaseToContact q))
      ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) = _
    rw [hqz]
  have hY : f1PhaseToContact (R q) = z' := by
    rw [hR]
    funext l
    fin_cases l
    · rfl
    · rfl
    · exact mul_div_cancel_left₀ _ ht
    · exact mul_div_cancel_left₀ _ ht
    · rfl
  have hT : (R q).2 0 = t := by simp [hR,f1ContactToPhase]
  have hC : (k5Multiplier j i z')⁻¹ * t = q.2 0 := by
    change (k5Multiplier j i z')⁻¹ * ((k5Multiplier i j z)⁻¹ * q.2 0) = q.2 0
    rw [← mul_assoc,← mul_inv]
    rw [hMult,inv_one,one_mul]
  have hId : f1ContactToPhase z (q.2 0) = q := by
    rw [← hqz]
    apply Prod.ext
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact]
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq]
  refine ⟨⟨hz.2.2,hOv,?_⟩,?_,hY,?_⟩
  · rw [hPt]
    exact hz.1
  · change (R q).2 0 ≠ 0
    rwa [hT]
  · change f1ContactToPhase (k5Transition j i (f1PhaseToContact (R q)))
      ((k5Multiplier j i (f1PhaseToContact (R q)))⁻¹ * (R q).2 0) = q
    rw [hY,hT,hC,hPt,hId]

private theorem oppositePreimage (hGood : T_9_7_flat_phase_good_sector_v1) (a b : K5Chart) (P Q : Set F1PhasePt)
    (hoP : IsOpen P) (hoQ : IsOpen Q) (hcP : f1IsConic P) (hcQ : f1IsConic Q)
    (hP : P ⊆ f1ConicSector) (hQ : Q ⊆ f1ConicSector) :
    let F := f1ContactSymplect (k5Transition a b) (k5Multiplier a b)
    IsOpen (P ∩ F ⁻¹' Q) ∧ f1IsConic (P ∩ F ⁻¹' Q) := by
  intro F
  refine ⟨?_,?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    have hC := (hGood.2.2 a b v (hP hv.1) (hQ hv.2)).2
    have hHere : ∀ᶠ w in 𝓝 v, w ∈ P := hoP.mem_nhds hv.1
    exact hHere.and (hC.eventually (hoQ.mem_nhds hv.2))
  · intro v hv c hc
    refine ⟨hcP _ hv.1 c hc,?_⟩
    change F (v.1,c • v.2) ∈ Q
    rw [show F (v.1,c • v.2) = ((F v).1,c • (F v).2) from hGood.2.1 a b v c hc]
    exact hcQ _ hv.2 c hc

set_option maxHeartbeats 7000000 in
theorem S_9_7_actual_f7_anchored_units_v1_v1
    (hCompat : T_9_7_actual_adjacent_comparison_compatibility_v1)
    (hFlat : T_5_flat_charts_cocycle) (hGood : T_9_7_flat_phase_good_sector_v1) :
    T_9_7_actual_f7_anchored_units_v1 := by
  intro k P a E₀ E Ucan δ Rcan F W J Bn ℓ ℓMax K Cc X p L Aphys S Y Z c ha hP hW hJ
    hRep hOn hFR₀ hFR hShrink hNear hFull hBn hExt hp hpRet hWit hActual hGraph hDensity
    Rs Re hRs hRe hRT isFwd hOrient hDiag Eμ r A₀ A Φ_rel Ψ_rel H_rel B_fwd B_an μ b
    Comp Φ Here Vtx WithWindow From
  obtain ⟨I,hI⟩ := hCompat P a E₀ E Ucan δ Rcan F W J Bn ℓ ℓMax K Cc X p L Aphys S Y
    ha hP hW hJ hRep hOn hFR₀ hFR hShrink hNear hFull hBn hExt hp hpRet hWit
    hActual hGraph hDensity Rs Re hRs hRe hRT isFwd hOrient hDiag
  classical
  let Good := fun i j z q => P.independent i j ∧ CompactModelSkyOverlap i j z ∧
    q ∈ f1ConicSector ∧ f1PhaseToContact q = z
  let Old := fun i j z q => if h : Good i j z q then
      Classical.choose (hI i j z h.1 h.2.1 q h.2.2.1 h.2.2.2)
    else fun n => (fun _ _ _ => 0 : F1JetSym n)
  have oldSpec (i j z q) (h : Good i j z q) :
      Old i j z q = Classical.choose (hI i j z h.1 h.2.1 q h.2.2.1 h.2.2.2) :=
    dite_eq_left h
  let Wtab := fun n i j z q => if i = j then f1JetOne n else if P.independent i j then
      Comp n i j (Old i j z q n)
    else Comp n i j (f1JetNeg n (f1JetExtend n (r i j) (Old j i (k5Transition i j z) (A₀ i j q) n)))
  have hPstate := hFR.1.1.1.2.2.1
  have Wforward (n i j z q) (hn : i ≠ j) (h : P.independent i j) :
      Wtab n i j z q = Comp n i j (Old i j z q n) := by simp [Wtab,hn,h]
  have Wreverse (n i j z q) (hn : i ≠ j) (h : P.independent j i) :
      Wtab n i j z q =
        Comp n i j (f1JetNeg n (f1JetExtend n (r i j) (Old j i (k5Transition i j z) (A₀ i j q) n))) := by
    have hi := (hPstate j i hn.symm).mp h
    simp [Wtab,hn,hi]
  refine ⟨Wtab,fun n i z q => by simp [Wtab],?_,?_⟩
  · intro i j z q hn hz hq hqz N
    by_cases h : P.independent i j
    · have hG : Good i j z q := ⟨h,hz,hq,hqz⟩
      have hs := Classical.choose_spec (hI i j z h hz q hq hqz) N
      obtain ⟨U,M,hoU,hcU,hqU,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hW,_⟩ := hs
      refine ⟨U,hoU,hcU,hqU,?_⟩
      rw [Wforward (N+1) i j z q hn h,Wforward N i j z q hn h,oldSpec i j z q hG]
      exact hW
    · have hi : P.independent j i := (hPstate j i hn.symm).mpr h
      obtain ⟨hzj,hqj,hqjz,hqRound⟩ := fixedOppositeRay hFlat i j hz hq hqz
      let zj := k5Transition i j z
      let qj := A₀ i j q
      have hG : Good j i zj qj := ⟨hi,hzj,hqj,hqjz⟩
      have hs := Classical.choose_spec (hI j i zj hi hzj qj hqj hqjz) N
      obtain ⟨U,M,_,_,_,hoM,hcM,hqM,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hW,_⟩ := hs
      refine ⟨M,hoM,hcM,show q ∈ M from hqRound ▸ hqM,?_⟩
      rw [Wreverse (N+1) i j z q hn hi,Wreverse N i j z q hn hi,oldSpec j i zj qj hG]
      exact hW
  · intro N i j z q hn hz hq hqz U X' hoU hcU hqU hFrom
    rcases hFrom with ⟨hI',hX'a,hX'i,hX'w⟩ | ⟨hI',D,B,hoD,hcD,hqD,hXB,hB'a,hB'i,hB'w⟩
    · obtain ⟨Di,Dj,ti,tj,Ψi,Ψj,hDi,hDj,hAi,hAj,hExp⟩ := hX'w
      have hG : Good i j z q := ⟨hI',hz,hq,hqz⟩
      have hs := Classical.choose_spec (hI i j z hI' hz q hq hqz) N
      obtain ⟨L,M,hoL,hcL,hqL,hoM,hcM,hqM,hLs,hMs,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hGlue⟩ := hs
      let R := A₀ i j
      let Cut := (L ∩ U) ∩ R ⁻¹' (M ∩ Dj)
      have hCut := oppositePreimage hGood i j (L ∩ U) (M ∩ Dj) (hoL.inter hoU) (hoM.inter hAj.1)
        (fun v hv c hc => ⟨hcL v hv.1 c hc,hcU v hv.2 c hc⟩)
        (fun v hv c hc => ⟨hcM v hv.1 c hc,hAj.2.1 v hv.2 c hc⟩)
        (fun _ hv => hLs hv.1) (fun _ hv => hMs hv.1)
      have hqCut : q ∈ Cut := ⟨⟨hqL,hqU⟩,hqM,hDj hqU⟩
      have hEq := (hGlue Ψi Ψj Di Dj U Dj ti tj X' hAi hAj hoU hcU hAj.1 hAj.2.1
        hDi Subset.rfl hX'a hX'i hExp).1
      refine ⟨Cut,hCut.1,hCut.2,hqCut,fun _ hv => hv.1.2,?_⟩
      rw [Wforward N i j z q hn hI',oldSpec i j z q hG]
      exact hEq
    · obtain ⟨Dj,Di,tj,ti,Ψj,Ψi,hDj,hDi,hAj,hAi,hExp⟩ := hB'w
      obtain ⟨hzj,hqj,hqjz,hqRound⟩ := fixedOppositeRay hFlat i j hz hq hqz
      let zj := k5Transition i j z
      let qj := A₀ i j q
      have hG : Good j i zj qj := ⟨hI',hzj,hqj,hqjz⟩
      have hs := Classical.choose_spec (hI j i zj hI' hzj qj hqj hqjz) N
      obtain ⟨L,M,hoL,hcL,hqL,hoM,hcM,hqM,hLs,hMs,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hGlue⟩ := hs
      let R := A₀ i j
      let Small := U ∩ Di
      have hoSm : IsOpen Small := hoU.inter hAi.1
      have hcSm : f1IsConic Small := fun v hv c hc => ⟨hcU v hv.1 c hc,hAi.2.1 v hv.2 c hc⟩
      let Cut := (M ∩ Small) ∩ R ⁻¹' (L ∩ D)
      have hCut := oppositePreimage hGood i j (M ∩ Small) (L ∩ D) (hoM.inter hoSm) (hoL.inter hoD)
        (fun v hv c hc => ⟨hcM v hv.1 c hc,hcSm v hv.2 c hc⟩)
        (fun v hv c hc => ⟨hcL v hv.1 c hc,hcD v hv.2 c hc⟩)
        (fun _ hv => hMs hv.1) (fun _ hv => hLs hv.1)
      have hqCut : q ∈ Cut := ⟨⟨hqRound ▸ hqM,hqU,hqRound ▸ hDi hqD⟩,hqL,hqD⟩
      have hEq := (hGlue Ψj Ψi Dj Di D Small tj ti B hAj hAi hoD hcD hoSm hcSm
        hDj (fun _ h => h.2) hB'a hB'i hExp).2
      refine ⟨Cut,hCut.1,hCut.2,hqCut,fun _ hv => hv.1.2.1,?_⟩
      rw [Wreverse N i j z q hn hI',hXB,oldSpec j i zj qj hG]
      exact hEq

end ProjectiveTwistorEinsteinGerms.Cards

end
