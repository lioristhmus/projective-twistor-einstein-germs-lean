module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_comparison_compatibility_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_comparison_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_common_actual_reference_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

private theorem selectedTriple_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem fixedRoundTrip (hFlat : T_5_flat_charts_cocycle) (i j : K5Chart)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector)
    (hz : f1PhaseToContact q ∈ k5Overlap i j) :
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let S := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
    S (R q) = q := by
  intro R S
  let z := f1PhaseToContact q
  let z' := k5Transition i j z
  obtain ⟨hOv,hPt⟩ := hFlat.2.1 i j z hz
  have hMult := (hFlat.2.2.1 i j i z hz hOv).2.2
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
    rfl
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
    change f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q
    apply Prod.ext
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact]
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq]
  change f1ContactToPhase (k5Transition j i (f1PhaseToContact (R q)))
    ((k5Multiplier j i (f1PhaseToContact (R q)))⁻¹ * (R q).2 0) = q
  rw [hY,hT,hC,hPt,hId]


set_option maxHeartbeats 1900000 in
theorem S_9_7_actual_adjacent_comparison_compatibility_v1_v1
    (hAdjacent : T_9_7_actual_adjacent_comparison_windows_v1)
    (hCommon : T_9_7_f7_common_actual_reference_windows_v1)
    (hFlat : T_5_flat_charts_cocycle) (hGood : T_9_7_flat_phase_good_sector_v1) :
    T_9_7_actual_adjacent_comparison_compatibility_v1 := by
  intro k P a E₀ E Ucan δ Rcan F W J Bn ℓ ℓMax K Cc X p L Aphys S Y Z c ha hP hW hJ
    hRep hOn hFR₀ hFR hShrink hNear hFull hBn hExt hp hpRet hWit hActual hGraph hDensity
    Rs Re hRs hRe hRT isFwd hOrient hDiag Eμ r A₀ A Φ_rel Ψ_rel H_rel B_fwd B_an μ b
  obtain ⟨I,hI⟩ := hAdjacent P a E₀ E Ucan δ Rcan F W J Bn ℓ ℓMax K Cc X p L Aphys S Y
    ha hP hW hJ hRep hOn hFR₀ hFR hShrink hNear hFull hBn hExt hp hpRet hWit
    hActual hGraph hDensity Rs Re hRs hRe hRT isFwd hOrient hDiag
  refine ⟨I,?_⟩
  intro Φ Ψ H V Here FromOther Admits AdmitsEdge Prescribed i j z hInd hz q hq hqz
  obtain ⟨Xold,hOld⟩ := hI i j z hInd hz q hq hqz
  refine ⟨Xold,?_⟩
  intro N X₀ X₁ X₀rev X₁rev Comp Diagonal
  obtain ⟨U,M,hoU,hcU,hqU,hoM,hcM,hRqM,hUS,hMS,hMap,hBack,hExp,hExp',
    hXA,hXI,hXA',hXI',hWin,hWin',hD₁,hD₁',hD₂,hD₂',hXTr,hXrTr,hWTr,hWrTr⟩ := hOld N
  refine ⟨U,M,hoU,hcU,hqU,hoM,hcM,hRqM,hUS,hMS,hMap,hBack,hExp,hExp',
    hXA,hXI,hXA',hXI',hWin,hWin',hD₁,hD₁',hD₂,hD₂',hXTr,hXrTr,hWTr,hWrTr,?_⟩
  intro Ψi Ψj Ui Uj U' M' s t X' hi hj hoU' hcU' hoM' hcM' hUi hUj hX'A hX'I hX'E
  obtain ⟨Di,Dj,si,sj,hDi,hDj,hAi,hAj⟩ := hWin
  have toHere (i : K5Chart) (z : P9Pt) (D : Set F1PhasePt) (s : ℝ)
      (h : Admits N i z D s) : Here (Φ N i) (Ψ N i z) D s := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro v hv
    refine ⟨(h.2.2.2.2.1 v hv).2,?_⟩
    have hA := h.2.2.2.2.2.2 (0,v) ⟨mem_ball_self h.2.2.1,hv⟩
    have hB : AnalyticAt ℂ (fun a : ℂ => (a,v)) 0 := analyticAt_id.prod analyticAt_const
    exact (hA.comp (f := fun a : ℂ => (a,v)) hB).continuousAt
  let L₀ := U ∩ U'
  let L₁ := M ∩ M'
  let R := A₀ i j
  let R' := A₀ j i
  let z' := k5Transition i j z
  have ho₀ : IsOpen L₀ := hoU.inter hoU'
  have ho₁ : IsOpen L₁ := hoM.inter hoM'
  have hc₀ : f1IsConic L₀ := fun v hv b hb => ⟨hcU v hv.1 b hb,hcU' v hv.2 b hb⟩
  have hc₁ : f1IsConic L₁ := fun v hv b hb => ⟨hcM v hv.1 b hb,hcM' v hv.2 b hb⟩
  have hs₀ : L₀ ⊆ f1ConicSector := fun _ hv => hUS hv.1
  have hs₁ : L₁ ⊆ f1ConicSector := fun _ hv => hMS hv.1
  have hLeft (v : F1PhasePt) (hv : v ∈ L₀) (hRv : R v ∈ L₁) : R' (R v) = v :=
    fixedRoundTrip hFlat i j (hs₀ hv) ((hGood.2.2 i j v (hs₀ hv) (hs₁ hRv)).1)
  have hRight (v : F1PhasePt) (hv : v ∈ L₁) (hRv : R' v ∈ L₀) : R (R' v) = v :=
    fixedRoundTrip hFlat j i (hs₁ hv) ((hGood.2.2 j i v (hs₁ hv) (hs₀ hRv)).1)
  have glued (v : F1PhasePt) (hv : v ∈ L₀) (hRv : R v ∈ L₁) :=
    hCommon N i j Di Ui Dj Uj L₀ L₁ (Φ N i) (Φ N j) (Ψ N i z) Ψi (Ψ N j z') Ψj si s sj t
      (toHere i z Di si hAi) hi (toHere j z' Dj sj hAj) hj ho₀ hc₀ ho₁ hc₁ hs₀ hs₁
      (fun _ hv => ⟨hDi hv.1,hUi hv.2⟩) (fun _ hv => ⟨hDj hv.1,hUj hv.2⟩)
      hLeft hRight v hv hRv (f1JetSkewOfLog N ((E.stage N p).logCoeff i j)) X₀ X'
      (f4FiniteFundUnit N (b i j)) (f4FiniteFundUnit N (b j i))
      (fun n hn => selectedTriple_analytic_mono ho₀ hc₀ (fun _ h => h.1) (hXA n hn))
      (fun d v hv => hXI d v hv.1)
      (fun n hn => selectedTriple_analytic_mono ho₀ hc₀ (fun _ h => h.2) (hX'A n hn))
      (fun d v hv => hX'I d v hv.2)
      (fun d v hv => hExp d v hv.1) (fun d v hv => hX'E d v hv.2)
  constructor
  · intro d v hv
    obtain ⟨Us,Vs,_,_,hvUs,_,_,_,_,_,_,_,hEq,_⟩ := glued v hv.1 hv.2
    exact hEq d v hvUs
  · intro d v hv
    have hv' : R (R' v) ∈ L₁ := (hRight v hv.1 hv.2).symm ▸ hv.1
    obtain ⟨Us,Vs,_,_,_,_,_,_,hvVs,_,_,_,_,hEq⟩ := glued (R' v) hv.2 hv'
    exact hEq d v ((hRight v hv.1 hv.2) ▸ hvVs)

end ProjectiveTwistorEinsteinGerms.Cards

end
