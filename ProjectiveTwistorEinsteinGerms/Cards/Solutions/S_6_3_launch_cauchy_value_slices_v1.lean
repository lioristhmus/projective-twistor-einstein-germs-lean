module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_cauchy_value_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The first entry of the stored Cauchy state, for one amplitude. -/
private theorem launchFreshCauchyValue {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {phys S : RayTuple K5Chart} {g : MetricField}
    (hN : IsLaunchChartNormalization P D Y phys S) (hG : IsStoredRayGeometry D Y S)
    (hFr : IsLaunchFreshStoredOptics P D Y S g) (i : K5Chart) (z : P9Pt) (hz : z ∈ D.chart i)
    (hsmall : ‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
      D.pointRadius / 2) :
    Y (.cauchy i 0) z = Y (.density false)
      (storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨U, O, φ, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, hball⟩ := hN
  obtain ⟨hU, -, -, -, -, -, -, hAtlas, -⟩ := hG
  obtain ⟨-, -, hdiag, -⟩ := hAtlas
  have hzU : z ∈ U i := by
    rw [hU]
    exact hz
  have hzO : z ∈ O i i := by
    rw [(hdiag i).1]
    exact hzU
  have hφ : φ i i z = z := (hdiag i).2 z hzU
  obtain ⟨_, _, x, _, _, _, _, _, _, _, si, _, -, -, -, hFund, h0, -, -, -, -, -, hsiJet, hsi,
    -, -, -, hconf⟩ := hFr i i z hzO
  have hx0 : x 0 ∈ Metric.ball (0 : MPt) D.pointRadius :=
    (hconf hsmall (by rw [hφ]; exact hsmall)).2 0 hFund.2.1
  have hx0eq : x 0 = storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z)) := by
    rw [← h0]
    exact ((hball (x 0) hx0).1).symm
  have hv : opticalCauchyJet (Y (.density false) ∘ x) 0 0 = Y (.cauchy i 0) z :=
    congrFun (hsiJet.symm.trans hsi) 0
  calc Y (.cauchy i 0) z = opticalCauchyJet (Y (.density false) ∘ x) 0 0 := hv.symm
    _ = Y (.density false) (x 0) := rfl
    _ = _ := by rw [hx0eq]

private theorem hitBase_flat_sky (c : Bool × Bool) {x : P9Pt} (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (hx3 : x 3 = 0) : hitBase c (generationFlatToPhysical x) = 0 := by
  have h0 : generationFlatToPhysical x 0 = 0 := by
    show -x 3 = 0
    rw [hx3, neg_zero]
  have h1 : generationFlatToPhysical x 1 = 0 := by
    show x 1 = 0
    exact hx1
  have h2 : generationFlatToPhysical x 2 = 0 := by
    show x 0 + x 4 * x 3 = 0
    rw [hx0, hx3, mul_zero, add_zero]
  funext q
  simp only [hitBase]
  split_ifs
  · rfl
  · exact h0
  · exact h1
  · exact h2

private theorem analyticAt_hitBase (c : Bool × Bool) (v : P9Pt) :
    AnalyticAt ℂ (fun w : P9Pt => hitBase c w) v := by
  refine AnalyticAt.pi (f := fun q (w : P9Pt) => hitBase c w q) fun q => ?_
  simp only [hitBase]
  split_ifs
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt v

private theorem analyticAt_slice {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Yc : GenerationParam k → ℂ → E → ℂ}
    (h : componentAnalyticOn base Tc parent Yc) {p : GenerationParam k}
    (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun e : ℂ × E => Yc p e.1 e.2) (0, x) := by
  have h1 : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
      (p, (0 : ℂ), x) :=
    h (p, (0 : ℂ), x) (Set.mk_mem_prod hp (Set.mk_mem_prod (Metric.mem_closedBall_self hTc) hx))
  exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
    (f := fun e : ℂ × E => (p, e)) h1 (analyticAt_const.prod analyticAt_id)

private theorem jetTrunc_congr_of_eventually (N : ℕ) {f g : ℂ → ℂ}
    (h : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε = g ε) : jetTrunc N f = jetTrunc N g := by
  have hfg : f =ᶠ[𝓝 (0 : ℂ)] g := h
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold ampTaylorCoeff
  rw [hfg.iteratedDeriv_eq n]

private theorem compactSky_mem_chart {D : GenerationDomains} (hbuf : HasCommonSkyBuffer D)
    (i : K5Chart) {x : P9Pt} (hx : CompactModelSky x) : x ∈ D.chart i := by
  obtain ⟨-, hdr, -, -, ⟨δ, hδ, htube⟩, -⟩ := hbuf
  obtain ⟨⟨hs0, hs1, hs3⟩, h2, h4⟩ := hx
  apply htube i
  show ‖x 0‖ < δ ∧ ‖x 1‖ < δ ∧ ‖x 3‖ < δ ∧ ‖x 2‖ < D.directionRadius ∧
    ‖x 4‖ < D.directionRadius
  refine ⟨?_, ?_, ?_, lt_of_le_of_lt h2 hdr, lt_of_le_of_lt h4 hdr⟩
  · rw [hs0, norm_zero]
    exact hδ
  · rw [hs1, norm_zero]
    exact hδ
  · rw [hs3, norm_zero]
    exact hδ

/-- Three nested compositions of amplitude families commute with jet truncation. -/
private theorem jetTrunc_three_comp (comp : T_6_jet_multivariate_comp_congruent)
    (compv : T_6_jet_multivariate_comp_vec) (N : ℕ)
    (mF mB : ℂ × P9Pt → Fin 5 → ℂ) (eF eB : ℂ × MPt → MPt) (dF dB : ℂ × MPt → ℂ)
    (L : P9Pt → MPt) (hLc : Continuous L) (hLa : ∀ v, AnalyticAt ℂ L v)
    (x : P9Pt) (hLF : L (mF (0, x)) = 0) (hLB : L (mB (0, x)) = 0) (heF0 : eF (0, 0) = 0)
    (hmF : AnalyticAt ℂ mF (0, x)) (hmB : AnalyticAt ℂ mB (0, x))
    (heF : AnalyticAt ℂ eF (0, 0)) (heB : AnalyticAt ℂ eB (0, 0))
    (hdF : AnalyticAt ℂ dF (0, 0)) (hdB : AnalyticAt ℂ dB (0, 0))
    (hm : ∀ᶠ y in 𝓝 x, jetTruncVec N (fun ε => mF (ε, y)) = jetTruncVec N (fun ε => mB (ε, y)))
    (he : ∀ᶠ w in 𝓝 (0 : MPt),
      jetTruncVec N (fun ε => eF (ε, w)) = jetTruncVec N (fun ε => eB (ε, w)))
    (hd : ∀ᶠ w in 𝓝 (0 : MPt), jetTrunc N (fun ε => dF (ε, w)) = jetTrunc N (fun ε => dB (ε, w))) :
    ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => dF (ε, eF (ε, L (mF (ε, y))))) =
      jetTrunc N (fun ε => dB (ε, eB (ε, L (mB (ε, y))))) := by
  have tM : Tendsto (fun w : MPt => ((0 : ℂ), w)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : MPt))) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have tP : Tendsto (fun y : P9Pt => ((0 : ℂ), y)) (𝓝 x) (𝓝 ((0 : ℂ), x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  have Pe : ∀ᶠ w in 𝓝 (0 : MPt), ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ eF (0, w') ∧
      AnalyticAt ℂ eB (0, w') ∧
      jetTruncVec N (fun ε => eF (ε, w')) = jetTruncVec N (fun ε => eB (ε, w')) :=
    ((tM.eventually heF.eventually_analyticAt).and
      ((tM.eventually heB.eventually_analyticAt).and he)).eventually_nhds
  have Pd : ∀ᶠ w in 𝓝 (0 : MPt), ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ dF (0, w') ∧
      AnalyticAt ℂ dB (0, w') ∧
      jetTrunc N (fun ε => dF (ε, w')) = jetTrunc N (fun ε => dB (ε, w')) :=
    ((tM.eventually hdF.eventually_analyticAt).and
      ((tM.eventually hdB.eventually_analyticAt).and hd)).eventually_nhds
  have Pm : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ mF (0, y) ∧ AnalyticAt ℂ mB (0, y) :=
    (tP.eventually hmF.eventually_analyticAt).and (tP.eventually hmB.eventually_analyticAt)
  have cF : ContinuousAt (fun y : P9Pt => L (mF (0, y))) x :=
    hLc.continuousAt.comp (hmF.continuousAt.comp tP)
  have cB : ContinuousAt (fun y : P9Pt => L (mB (0, y))) x :=
    hLc.continuousAt.comp (hmB.continuousAt.comp tP)
  have tF : Tendsto (fun y : P9Pt => L (mF (0, y))) (𝓝 x) (𝓝 (L (mF (0, x)))) := cF
  have tB : Tendsto (fun y : P9Pt => L (mB (0, y))) (𝓝 x) (𝓝 (L (mB (0, x)))) := cB
  rw [hLF] at tF
  rw [hLB] at tB
  have tE : Tendsto (fun y : P9Pt => eF (0, L (mF (0, y)))) (𝓝 x) (𝓝 (eF (0, 0))) :=
    heF.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tF)
  rw [heF0] at tE
  filter_upwards [Pm, hm, tF.eventually Pe, tB.eventually Pe, tE.eventually Pd]
    with y hmy hjm hPeF hPeB hPd
  have aY : AnalyticAt ℂ (fun ε : ℂ => mF (ε, y)) 0 :=
    AnalyticAt.comp (g := mF) (f := fun ε : ℂ => (ε, y)) hmy.1 (analyticAt_id.prod analyticAt_const)
  have aZ : AnalyticAt ℂ (fun ε : ℂ => mB (ε, y)) 0 :=
    AnalyticAt.comp (g := mB) (f := fun ε : ℂ => (ε, y)) hmy.2 (analyticAt_id.prod analyticAt_const)
  have aFv : AnalyticAt ℂ (fun v : ℂ × P9Pt => eF (v.1, L v.2)) (0, mF (0, y)) :=
    AnalyticAt.comp (g := eF) (f := fun v : ℂ × P9Pt => (v.1, L v.2)) hPeF.self_of_nhds.1
      (analyticAt_fst.prod (AnalyticAt.comp (g := L) (f := fun v : ℂ × P9Pt => v.2)
        (hLa _) analyticAt_snd))
  have aGv : AnalyticAt ℂ (fun v : ℂ × P9Pt => eB (v.1, L v.2)) (0, mF (0, y)) :=
    AnalyticAt.comp (g := eB) (f := fun v : ℂ × P9Pt => (v.1, L v.2)) hPeF.self_of_nhds.2.1
      (analyticAt_fst.prod (AnalyticAt.comp (g := L) (f := fun v : ℂ × P9Pt => v.2)
        (hLa _) analyticAt_snd))
  have aGvB : AnalyticAt ℂ (fun v : ℂ × P9Pt => eB (v.1, L v.2)) (0, mB (0, y)) :=
    AnalyticAt.comp (g := eB) (f := fun v : ℂ × P9Pt => (v.1, L v.2)) hPeB.self_of_nhds.2.1
      (analyticAt_fst.prod (AnalyticAt.comp (g := L) (f := fun v : ℂ × P9Pt => v.2)
        (hLa _) analyticAt_snd))
  have hv1 : ∀ᶠ v in 𝓝 (mF (0, y)),
      jetTruncVec N (fun ε => eF (ε, L v)) = jetTruncVec N (fun ε => eB (ε, L v)) :=
    ((hLc.tendsto (mF (0, y))).eventually hPeF).mono fun _ hv => hv.2.2
  have hE := compv (Fin 5) Index N (fun v => eF (v.1, L v.2)) (fun v => eB (v.1, L v.2))
    (fun ε => mF (ε, y)) (fun ε => mB (ε, y)) aY aZ aFv aGv hv1 hjm
  have aY' : AnalyticAt ℂ (fun ε : ℂ => eF (ε, L (mF (ε, y)))) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × P9Pt => eF (v.1, L v.2))
      (f := fun ε : ℂ => (ε, mF (ε, y))) aFv (analyticAt_id.prod aY)
  have aZ' : AnalyticAt ℂ (fun ε : ℂ => eB (ε, L (mB (ε, y)))) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × P9Pt => eB (v.1, L v.2))
      (f := fun ε : ℂ => (ε, mB (ε, y))) aGvB (analyticAt_id.prod aZ)
  have hv2 : ∀ᶠ w in 𝓝 (eF (0, L (mF (0, y)))),
      jetTrunc N (fun ε => dF (ε, w)) = jetTrunc N (fun ε => dB (ε, w)) :=
    hPd.mono fun _ hw => hw.2.2
  exact comp Index N dF dB (fun ε => eF (ε, L (mF (ε, y)))) (fun ε => eB (ε, L (mB (ε, y))))
    aY' aZ' hPd.self_of_nhds.1 hPd.self_of_nhds.2.1 hv2 hE

/-- One side: near the compact sky core, the stored Cauchy value is the fixed formula. -/
private theorem cauchyValueSide {P : GenerationPresentation} {D : GenerationDomains}
    {Yf : ℂ → StoredRayTuple ℂ} (hbuf : HasCommonSkyBuffer D)
    (hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (phys S : RayTuple K5Chart) (g : MetricField),
      IsLaunchChartNormalization P D (Yf ε) phys S ∧ IsStoredRayGeometry D (Yf ε) S ∧
        IsLaunchFreshStoredOptics P D (Yf ε) S g ∧ IsActualCentralStorage D (Yf ε) S)
    (i : K5Chart) (x : P9Pt) (hx : CompactModelSky x)
    (hanM : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Yf e.1) i false e.2) (0, x))
    (hanE : AnalyticAt ℂ (fun e : ℂ × MPt => storedEval (Yf e.1) false e.2) (0, 0)) :
    hitBase (P.physicalChart i) (storedMoser (Yf 0) i false x) = 0 ∧
      storedEval (Yf 0) false 0 = 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℂ), Yf ε (.cauchy i 0) y = Yf ε (.density false)
        (storedEval (Yf ε) false (hitBase (P.physicalChart i) (storedMoser (Yf ε) i false y))) := by
  have hxc : x ∈ D.chart i := compactSky_mem_chart hbuf i hx
  obtain ⟨hpr, hdr, -, hchartOpen, -⟩ := hbuf
  obtain ⟨⟨hs0, hs1, hs3⟩, h2, h4⟩ := hx
  obtain ⟨_, S0, _, -, hG0, -, hC0⟩ := hev.self_of_nhds
  obtain ⟨U0, _, _, _, _, _, _, _, _, _, _⟩ := S0
  obtain ⟨hU0, -⟩ := hG0
  obtain ⟨hEf0, -, -, -, -, hmos, -⟩ := hC0
  have hxU0 : x ∈ U0 i := by
    rw [hU0]
    exact hxc
  have hmodel : ModelSkyIn D x := by
    show x ∈ k5Sky ∧ ‖x 2‖ < D.directionRadius ∧ ‖x 4‖ < D.directionRadius
    exact ⟨⟨hs0, hs1, hs3⟩, lt_of_le_of_lt h2 hdr, lt_of_le_of_lt h4 hdr⟩
  have hL0 : hitBase (P.physicalChart i) (storedMoser (Yf 0) i false x) = 0 := by
    rw [(hmos i x hxU0 hmodel).1]
    exact hitBase_flat_sky _ hs0 hs1 hs3
  refine ⟨hL0, hEf0, ?_⟩
  have hin : ContinuousAt (fun e : ℂ × P9Pt =>
      (e.1, hitBase (P.physicalChart i) (storedMoser (Yf e.1) i false e.2))) (0, x) :=
    continuousAt_fst.prodMk
      ((analyticAt_hitBase (P.physicalChart i) _).continuousAt.comp hanM.continuousAt)
  have hcont : ContinuousAt (fun e : ℂ × P9Pt =>
      storedEval (Yf e.1) false (hitBase (P.physicalChart i) (storedMoser (Yf e.1) i false e.2)))
      (0, x) :=
    ContinuousAt.comp_of_eq (g := fun e : ℂ × MPt => storedEval (Yf e.1) false e.2)
      hanE.continuousAt hin
      (by
        show ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (Yf 0) i false x)) =
          ((0 : ℂ), (0 : MPt))
        rw [hL0])
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 hcont (D.pointRadius / 2) (half_pos hpr)
  have hball' : ∀ q : ℂ × P9Pt, dist q (0, x) < η →
      ‖storedEval (Yf q.1) false (hitBase (P.physicalChart i) (storedMoser (Yf q.1) i false q.2))‖ <
        D.pointRadius / 2 := by
    intro q hq
    have h : dist (storedEval (Yf q.1) false
        (hitBase (P.physicalChart i) (storedMoser (Yf q.1) i false q.2)))
        (storedEval (Yf 0) false (hitBase (P.physicalChart i) (storedMoser (Yf 0) i false x))) <
        D.pointRadius / 2 := hball hq
    rw [hL0, hEf0, dist_zero_right] at h
    exact h
  filter_upwards [Metric.ball_mem_nhds x hη, (hchartOpen i).mem_nhds hxc] with y hy hyc
  filter_upwards [hev, Metric.ball_mem_nhds (0 : ℂ) hη] with ε hε hεη
  obtain ⟨_, _, _, hN, hG, hFr, -⟩ := hε
  have hd : dist ((ε, y) : ℂ × P9Pt) (0, x) < η := by
    rw [Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hεη) (Metric.mem_ball.mp hy)
  exact launchFreshCauchyValue hN hG hFr i y hyc (hball' (ε, y) hd)

/-- Group 5, first entry of `.cauchy`: for the successor normalizations v004, the germ
comparison of `.moser i false`, `.evaluation false` and `.density false` gives that of
`.cauchy i 0` at every point of the compact sky core. -/
private theorem launchCauchyValueSlices {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (comp : T_6_jet_multivariate_comp_congruent) (compv : T_6_jet_multivariate_comp_vec)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (hMoser : ∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y))
    (hEval : ∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y))
    (hDens : ∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
      F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y))
    (i : K5Chart) (x : P9Pt) (hx : x ∈ StoredSkyCore (.cauchy i 0)) :
    F.X N p (.cauchy i 0) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 0) y) := by
  have hxS : CompactModelSky x := hx
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  have hzero : (0 : MPt) ∈ ({x | x = 0} : Set MPt) := rfl
  -- finite side
  obtain ⟨-, hJoint, hFp⟩ := hF
  obtain ⟨hbuf, -, L, _, normalized, Y, -, -, -, -, -, hanal, hev, -, hX⟩ := hFp N p hpF
  have hxch : x ∈ (F.domain N p).chart i := compactSky_mem_chart hbuf i hxS
  have hbuf' := hbuf
  obtain ⟨hpr, -, -, -, -, hchM, -, hball8, _, -, hm⟩ := hbuf'
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) (F.domain N p).pointRadius :=
    Metric.mem_ball_self hpr
  have hanMF : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Y e.1) i false e.2) (0, x) :=
    AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => Y e.1 (.moser i false s) e.2) fun s =>
      analyticAt_slice (E := P9Pt) (base := Set.univ) (Tc := 0)
        (parent := (F.domain N p).parent (.moser i false s)) (Yc := fun _ ε => Y ε (.moser i false s))
        (hanal (.moser i false s)) (p := 0) (Set.mem_univ _) le_rfl
        ((hm (.moser i false s)).2.2.1 (hchM i s hxch))
  have hanEF : AnalyticAt ℂ (fun e : ℂ × MPt => storedEval (Y e.1) false e.2) (0, 0) :=
    AnalyticAt.pi (f := fun s (e : ℂ × MPt) => Y e.1 (.evaluation false s) e.2) fun s =>
      analyticAt_slice (E := MPt) (base := Set.univ) (Tc := 0)
        (parent := (F.domain N p).parent (.evaluation false s))
        (Yc := fun _ ε => Y ε (.evaluation false s))
        (hanal (.evaluation false s)) (p := 0) (Set.mem_univ _) le_rfl
        ((hm (.evaluation false s)).2.2.1 ((hball8 0 h0ball).1 false s))
  have hanDF : AnalyticAt ℂ (fun e : ℂ × MPt => Y e.1 (.density false) e.2) (0, 0) :=
    analyticAt_slice (E := MPt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.density false)) (Yc := fun _ ε => Y ε (.density false))
      (hanal (.density false)) (p := 0) (Set.mem_univ _) le_rfl
      ((hm (.density false)).2.2.1 ((hball8 0 h0ball).2.1 false))
  have hevF : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (phys S : RayTuple K5Chart) (g : MetricField),
      IsLaunchChartNormalization P (F.domain N p) (Y ε) phys S ∧
        IsStoredRayGeometry (F.domain N p) (Y ε) S ∧
        IsLaunchFreshStoredOptics P (F.domain N p) (Y ε) S g ∧
        IsActualCentralStorage (F.domain N p) (Y ε) S := by
    filter_upwards [hev] with ε hε
    obtain ⟨-, hN, -, hG, hFr, hC, -⟩ := hε
    exact ⟨_, normalized ε, L.metric ε, hN, hG, hFr, hC⟩
  obtain ⟨hL0F, hE0F, hformF⟩ := cauchyValueSide hbuf hevF i x hxS hanMF hanEF
  -- analytic side
  obtain ⟨-, hBbuf, hTc, -, -, hanB, -, -, hper⟩ := hB
  have hxchB : x ∈ B.D.chart i := compactSky_mem_chart hBbuf i hxS
  have hBbuf' := hBbuf
  obtain ⟨hprB, -, -, -, -, hchMB, -, hball8B, _, -, hmB⟩ := hBbuf'
  have h0ballB : (0 : MPt) ∈ Metric.ball (0 : MPt) B.D.pointRadius := Metric.mem_ball_self hprB
  have hTcpos : 0 < B.Tc := lt_trans zero_lt_one hTc
  have hanMB : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (B.Y p e.1) i false e.2) (0, x) :=
    AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => B.Y p e.1 (.moser i false s) e.2) fun s =>
      analyticAt_slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
        (parent := B.D.parent (.moser i false s)) (Yc := fun p' ε => B.Y p' ε (.moser i false s))
        (hanB (.moser i false s)) hpB hTcpos.le ((hmB (.moser i false s)).2.2.1 (hchMB i s hxchB))
  have hanEB : AnalyticAt ℂ (fun e : ℂ × MPt => storedEval (B.Y p e.1) false e.2) (0, 0) :=
    AnalyticAt.pi (f := fun s (e : ℂ × MPt) => B.Y p e.1 (.evaluation false s) e.2) fun s =>
      analyticAt_slice (E := MPt) (base := B.nearby) (Tc := B.Tc)
        (parent := B.D.parent (.evaluation false s))
        (Yc := fun p' ε => B.Y p' ε (.evaluation false s))
        (hanB (.evaluation false s)) hpB hTcpos.le
        ((hmB (.evaluation false s)).2.2.1 ((hball8B 0 h0ballB).1 false s))
  have hanDB : AnalyticAt ℂ (fun e : ℂ × MPt => B.Y p e.1 (.density false) e.2) (0, 0) :=
    analyticAt_slice (E := MPt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.density false)) (Yc := fun p' ε => B.Y p' ε (.density false))
      (hanB (.density false)) hpB hTcpos.le
      ((hmB (.density false)).2.2.1 ((hball8B 0 h0ballB).2.1 false))
  have hevB : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (phys S : RayTuple K5Chart) (g : MetricField),
      IsLaunchChartNormalization P B.D (B.Y p ε) phys S ∧ IsStoredRayGeometry B.D (B.Y p ε) S ∧
        IsLaunchFreshStoredOptics P B.D (B.Y p ε) S g ∧
        IsActualCentralStorage B.D (B.Y p ε) S := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hTcpos] with ε hε
    obtain ⟨-, -, hN, -, hG, -, hC, hFr, -⟩ := hper p hpB ε hε
    exact ⟨W.ray p ε, B.ray p ε, W.metric p ε, hN, hG, hFr, hC⟩
  obtain ⟨hL0B, -, hformB⟩ := cauchyValueSide hBbuf hevB i x hxS hanMB hanEB
  -- the jets of the three inner components
  have hmJ : ∀ᶠ y in 𝓝 x, jetTruncVec N (fun ε => storedMoser (Y ε) i false y) =
      jetTruncVec N (fun ε => storedMoser (B.Y p ε) i false y) := by
    have hs : ∀ s : Fin 5, ∀ᶠ y in 𝓝 x,
        jetTrunc N (fun ε => Y ε (.moser i false s) y) =
          jetTrunc N (fun ε => B.Y p ε (.moser i false s) y) := by
      intro s
      have hxcore : x ∈ (F.domain N p).core (.moser i false s) := hchM i s hxch
      filter_upwards [hMoser i s x hxS, ((hm (.moser i false s)).2.1).mem_nhds hxcore]
        with y h1 h2
      exact (hX (.moser i false s) y h2).symm.trans h1
    filter_upwards [Filter.eventually_all.2 hs] with y hy
    funext s
    exact hy s
  have heJ : ∀ᶠ w in 𝓝 (0 : MPt), jetTruncVec N (fun ε => storedEval (Y ε) false w) =
      jetTruncVec N (fun ε => storedEval (B.Y p ε) false w) := by
    have hs : ∀ s : Index, ∀ᶠ w in 𝓝 (0 : MPt),
        jetTrunc N (fun ε => Y ε (.evaluation false s) w) =
          jetTrunc N (fun ε => B.Y p ε (.evaluation false s) w) := by
      intro s
      have hcore : (0 : MPt) ∈ (F.domain N p).core (.evaluation false s) :=
        (hball8 0 h0ball).1 false s
      filter_upwards [hEval false s 0 hzero, ((hm (.evaluation false s)).2.1).mem_nhds hcore]
        with w h1 h2
      exact (hX (.evaluation false s) w h2).symm.trans h1
    filter_upwards [Filter.eventually_all.2 hs] with w hw
    funext s
    exact hw s
  have hdJ : ∀ᶠ w in 𝓝 (0 : MPt), jetTrunc N (fun ε => Y ε (.density false) w) =
      jetTrunc N (fun ε => B.Y p ε (.density false) w) := by
    have hcore : (0 : MPt) ∈ (F.domain N p).core (.density false) := (hball8 0 h0ball).2.1 false
    filter_upwards [hDens false 0 hzero, ((hm (.density false)).2.1).mem_nhds hcore] with w h1 h2
    exact (hX (.density false) w h2).symm.trans h1
  have hLa : ∀ v, AnalyticAt ℂ (hitBase (P.physicalChart i)) v := fun v =>
    analyticAt_hitBase (P.physicalChart i) v
  have hLc : Continuous (hitBase (P.physicalChart i)) :=
    continuous_iff_continuousAt.2 fun v => (hLa v).continuousAt
  have hjet := jetTrunc_three_comp comp compv N
    (fun e => storedMoser (Y e.1) i false e.2) (fun e => storedMoser (B.Y p e.1) i false e.2)
    (fun e => storedEval (Y e.1) false e.2) (fun e => storedEval (B.Y p e.1) false e.2)
    (fun e => Y e.1 (.density false) e.2) (fun e => B.Y p e.1 (.density false) e.2)
    (hitBase (P.physicalChart i)) hLc hLa x hL0F hL0B hE0F hanMF hanMB hanEF hanEB hanDF hanDB
    hmJ heJ hdJ
  have hxcoreC : x ∈ (F.domain N p).core (.cauchy i 0) :=
    ((hJoint N (.cauchy i 0)).2.2 (p, x) ((hJoint N (.cauchy i 0)).2.1
      (Set.mk_mem_prod hpF hx))).2
  have hcF : ∀ᶠ y in 𝓝 x,
      F.X N p (.cauchy i 0) y = jetTrunc N (fun ε => Y ε (.cauchy i 0) y) := by
    filter_upwards [((hm (.cauchy i 0)).2.1).mem_nhds hxcoreC] with y hy
    exact hX (.cauchy i 0) y hy
  filter_upwards [hcF, hformF, hformB, hjet] with y h1 h2 h3 h4
  exact h1.trans ((jetTrunc_congr_of_eventually N h2).trans (h4.trans
    (jetTrunc_congr_of_eventually N (h3.mono fun _ h => h.symm))))

/-- The card `T_6_3_launch_cauchy_value_slices`. -/
theorem S_6_3_launch_cauchy_value_slices_v1
    (h1 : T_6_jet_multivariate_comp_congruent)
    (h2 : T_6_jet_multivariate_comp_vec) :
    T_6_3_launch_cauchy_value_slices := by
  unfold T_6_3_launch_cauchy_value_slices
  intro k P a E F W B hF hB N p hp hMoser hEval hDens i x hx
  exact @launchCauchyValueSlices k P a E F W B h1 h2 hF hB N p hp hMoser hEval hDens i x hx

end ProjectiveTwistorEinsteinGerms.Cards
