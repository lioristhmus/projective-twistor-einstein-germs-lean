module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_two_sided_inverses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_inverse_core_is_flat_image
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Compactness.Compact

/-!
# Proof of `T_6_3_two_sided_inverses_v1`

Establishes explicit two-sided Moser, Moser-multiplier, four-point evaluation, and density
inverses across `a.retained × closedBall 0 B.Tc` using `T_6_3_compact_parameter_inverse`,
`T_6_3_inverse_core_is_flat_image`, and the generalized tube lemma.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

section TwoSidedInverses

private theorem pi_analyticAt {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {f : E → (ι → ℂ)} {x : E}
    (hf : ∀ q : ι, AnalyticAt ℂ (fun u => f u q) x) :
    AnalyticAt ℂ f x := by
  have hsum : AnalyticAt ℂ (fun u => ∑ q : ι, f u q • Pi.single q (1 : ℂ)) x :=
    Finset.analyticAt_fun_sum Finset.univ fun q _ => (hf q).smul analyticAt_const
  have heq : (fun u => ∑ q : ι, f u q • Pi.single q (1 : ℂ)) = f := by
    funext u q
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [heq] at hsum

private theorem flatFromTo (z : P9Pt) :
    generationFlatFromPhysical (generationFlatToPhysical z) = z := by
  funext q
  fin_cases q <;> simp [generationFlatFromPhysical, generationFlatToPhysical]

private theorem flatToFrom (w : P9Pt) :
    generationFlatToPhysical (generationFlatFromPhysical w) = w := by
  funext q
  fin_cases q <;> simp [generationFlatFromPhysical, generationFlatToPhysical]

private theorem flatToPhysical_diff : Differentiable ℂ generationFlatToPhysical := by
  intro z
  rw [differentiableAt_pi]
  intro q
  fin_cases q
  · exact (differentiableAt_apply 3 z).neg
  · exact differentiableAt_apply 1 z
  · exact (differentiableAt_apply 0 z).add
      ((differentiableAt_apply 4 z).mul (differentiableAt_apply 3 z))
  · exact (differentiableAt_apply 2 z).neg
  · exact (differentiableAt_apply 4 z).neg

private theorem flatFromPhysical_diff : Differentiable ℂ generationFlatFromPhysical := by
  intro w
  rw [differentiableAt_pi]
  intro q
  fin_cases q
  · exact (differentiableAt_apply 2 w).sub
      ((differentiableAt_apply 4 w).mul (differentiableAt_apply 0 w))
  · exact differentiableAt_apply 1 w
  · exact (differentiableAt_apply 3 w).neg
  · exact (differentiableAt_apply 0 w).neg
  · exact (differentiableAt_apply 4 w).neg

private theorem flatToPhysical_deriv_equiv (z : P9Pt) :
    ∃ L : P9Pt ≃L[ℂ] P9Pt, (L : P9Pt →L[ℂ] P9Pt) = fderiv ℂ generationFlatToPhysical z := by
  let D1 : P9Pt →L[ℂ] P9Pt := fderiv ℂ generationFlatToPhysical z
  let D2 : P9Pt →L[ℂ] P9Pt := fderiv ℂ generationFlatFromPhysical (generationFlatToPhysical z)
  have h1 : HasFDerivAt generationFlatToPhysical D1 z := (flatToPhysical_diff z).hasFDerivAt
  have h2 : HasFDerivAt generationFlatFromPhysical D2 (generationFlatToPhysical z) :=
    (flatFromPhysical_diff (generationFlatToPhysical z)).hasFDerivAt
  have h21 : D2.comp D1 = ContinuousLinearMap.id ℂ P9Pt := by
    have hc := h2.comp z h1
    have hid : generationFlatFromPhysical ∘ generationFlatToPhysical = id := funext flatFromTo
    rw [hid] at hc
    exact hc.unique (hasFDerivAt_id z)
  have h12 : D1.comp D2 = ContinuousLinearMap.id ℂ P9Pt := by
    have h1' : HasFDerivAt generationFlatToPhysical D1
        (generationFlatFromPhysical (generationFlatToPhysical z)) := by
      rw [flatFromTo]
      exact h1
    have hc := h1'.comp (generationFlatToPhysical z) h2
    have hid : generationFlatToPhysical ∘ generationFlatFromPhysical = id := funext flatToFrom
    rw [hid] at hc
    exact hc.unique (hasFDerivAt_id (generationFlatToPhysical z))
  refine ⟨ContinuousLinearEquiv.equivOfInverse D1 D2
    (fun v => by simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h21 v)
    (fun v => by simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h12 v),
    rfl⟩

private theorem isCompact_compactModelSky : IsCompact {z : P9Pt | CompactModelSky z} := by
  have hClosed : IsClosed {z : P9Pt | CompactModelSky z} := by
    have h0 : IsClosed {z : P9Pt | z 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {z : P9Pt | z 1 = 0} := isClosed_eq (continuous_apply 1) continuous_const
    have h3 : IsClosed {z : P9Pt | z 3 = 0} := isClosed_eq (continuous_apply 3) continuous_const
    have h2 : IsClosed {z : P9Pt | ‖z 2‖ ≤ 1} :=
      isClosed_le (continuous_apply 2).norm continuous_const
    have h4 : IsClosed {z : P9Pt | ‖z 4‖ ≤ 1} :=
      isClosed_le (continuous_apply 4).norm continuous_const
    have heq : {z : P9Pt | CompactModelSky z} =
        ({z : P9Pt | z 0 = 0} ∩ {z : P9Pt | z 1 = 0} ∩ {z : P9Pt | z 3 = 0}) ∩
          ({z : P9Pt | ‖z 2‖ ≤ 1} ∩ {z : P9Pt | ‖z 4‖ ≤ 1}) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, CompactModelSky, k5Sky, and_assoc]
    rw [heq]
    exact ((h0.inter h1).inter h3).inter (h2.inter h4)
  refine (isCompact_closedBall (0 : P9Pt) 1).of_isClosed_subset hClosed ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro q
  fin_cases q
  · simp [hz.1.1]
  · simp [hz.1.2.1]
  · exact hz.2.1
  · simp [hz.1.2.2]
  · exact hz.2.2

private theorem isCompact_moserInvCore (i : K5Chart) :
    IsCompact (StoredSkyCore (.moser i true 0) : Set P9Pt) := by
  have hClosed : IsClosed (StoredSkyCore (.moser i true 0) : Set P9Pt) := by
    have h0 : IsClosed {z : P9Pt | z 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {z : P9Pt | z 1 = 0} := isClosed_eq (continuous_apply 1) continuous_const
    have h2 : IsClosed {z : P9Pt | z 2 = 0} := isClosed_eq (continuous_apply 2) continuous_const
    have h3 : IsClosed {z : P9Pt | ‖z 3‖ ≤ 1} :=
      isClosed_le (continuous_apply 3).norm continuous_const
    have h4 : IsClosed {z : P9Pt | ‖z 4‖ ≤ 1} :=
      isClosed_le (continuous_apply 4).norm continuous_const
    have heq : (StoredSkyCore (.moser i true 0) : Set P9Pt) =
        ({z : P9Pt | z 0 = 0} ∩ {z : P9Pt | z 1 = 0} ∩ {z : P9Pt | z 2 = 0}) ∩
          ({z : P9Pt | ‖z 3‖ ≤ 1} ∩ {z : P9Pt | ‖z 4‖ ≤ 1}) := by
      ext z
      change (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ ‖z 3‖ ≤ 1 ∧ ‖z 4‖ ≤ 1) ↔
        (((z 0 = 0 ∧ z 1 = 0) ∧ z 2 = 0) ∧ (‖z 3‖ ≤ 1 ∧ ‖z 4‖ ≤ 1))
      tauto
    rw [heq]
    exact ((h0.inter h1).inter h2).inter (h3.inter h4)
  refine (isCompact_closedBall (0 : P9Pt) 1).of_isClosed_subset hClosed ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro q
  fin_cases q
  · simp [hz.1]
  · simp [hz.2.1]
  · simp [hz.2.2.1]
  · exact hz.2.2.2.1
  · exact hz.2.2.2.2

private theorem reassociate_analyticAt {k : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : GenerationParam k × ℂ × E → ℂ}
    {p : GenerationParam k} {ε : ℂ} {x : E}
    (hf : AnalyticAt ℂ f (p, ε, x)) :
    AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × E => f (u.1.1, u.1.2, u.2)) ((p, ε), x) := by
  have hg : AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × E => (u.1.1, u.1.2, u.2))
      ((p, ε), x) :=
    (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  exact AnalyticAt.comp_of_eq hf hg rfl

end TwoSidedInverses

theorem S_6_3_two_sided_inverses_v1_v1
    (hParamInv : T_6_3_compact_parameter_inverse)
    (hFlatImg : T_6_3_inverse_core_is_flat_image) :
    T_6_3_two_sided_inverses_v1 := by
  intro k P a W B ha hB
  obtain ⟨_, hRetCompact, _, _, _, _⟩ := ha
  obtain ⟨hNear, hBuf, hTc1, _, hSkyCore, hAna, _, _, hAmp⟩ := hB
  obtain ⟨hPtPos, hDir1, _, hChartOpen, ⟨δ, hδpos, hTube⟩, hChartMoser, _, hBallCore,
    ⟨_, _, hRanges⟩⟩ := hBuf
  have hKParam : IsCompact (a.retained ×ˢ Metric.closedBall (0 : ℂ) B.Tc) :=
    hRetCompact.prod (isCompact_closedBall 0 B.Tc)
  -- (1) Left Moser inverse and Moser multiplier inverses on `B.nearby × closedBall 0 B.Tc × B.D.chart i`
  have hMoserLeft : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i,
      ∀ z ∈ B.D.chart i,
        storedMoser (B.Y p ε) i true (storedMoser (B.Y p ε) i false z) = z ∧
        B.Y p ε (.moserMultiplier i false) z * B.Y p ε (.moserMultiplier i true) z = 1 ∧
        B.Y p ε (.moserMultiplier i true) z * B.Y p ε (.moserMultiplier i false) z = 1 := by
    intro p hp ε hε i z hz
    obtain ⟨_, hMoser, _⟩ := hAmp p hp ε hε
    obtain ⟨_, _, hM⟩ := hMoser
    obtain ⟨_, _, hLeft, _, hMul, _⟩ := hM i z hz
    exact ⟨hLeft, hMul, by rw [mul_comm]; exact hMul⟩
  -- (2) Uniform right Moser inverse on open `V i ⊇ StoredSkyCore (.moser i true 0)`
  have hMoserRight : ∃ V : K5Chart → Set P9Pt,
      (∀ i, IsOpen (V i) ∧ StoredSkyCore (.moser i true 0) ⊆ V i ∧
        ∀ q : Fin 5, V i ⊆ B.D.core (.moser i true q)) ∧
      ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i, ∀ w ∈ V i,
        storedMoser (B.Y p ε) i true w ∈ B.D.chart i ∧
        storedMoser (B.Y p ε) i false (storedMoser (B.Y p ε) i true w) = w := by
    have hPerChart : ∀ i : K5Chart,
        ∃ Vi : Set P9Pt,
          (IsOpen Vi ∧ StoredSkyCore (.moser i true 0) ⊆ Vi ∧
            ∀ q : Fin 5, Vi ⊆ B.D.core (.moser i true q)) ∧
          ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ w ∈ Vi,
            storedMoser (B.Y p ε) i true w ∈ B.D.chart i ∧
            storedMoser (B.Y p ε) i false (storedMoser (B.Y p ε) i true w) = w := by
      intro i
      let Kparam := a.retained ×ˢ Metric.closedBall (0 : ℂ) B.Tc
      let Ksky : Set P9Pt := {z | CompactModelSky z}
      let C : Set ((GenerationParam k × ℂ) × P9Pt) := Kparam ×ˢ Ksky
      let A : (GenerationParam k × ℂ) × P9Pt → P9Pt :=
        fun u => storedMoser (B.Y u.1.1 u.1.2) i false u.2
      have hSkyInChart : ∀ z ∈ Ksky, z ∈ B.D.chart i := by
        intro z hz
        apply hTube i
        refine ⟨?_, ?_, ?_, lt_of_le_of_lt hz.2.1 hDir1, lt_of_le_of_lt hz.2.2 hDir1⟩
        · simpa [hz.1.1] using hδpos
        · simpa [hz.1.2.1] using hδpos
        · simpa [hz.1.2.2] using hδpos
      have hSkyModel : ∀ z ∈ Ksky, ModelSkyIn B.D z := fun z hz =>
        ⟨hz.1, lt_of_le_of_lt hz.2.1 hDir1, lt_of_le_of_lt hz.2.2 hDir1⟩
      have hC_compact : IsCompact C := hKParam.prod isCompact_compactModelSky
      have hA_eq_flat : ∀ u ∈ C, A u = generationFlatToPhysical u.2 := by
        rintro ⟨⟨p, ε⟩, z⟩ ⟨⟨hp, hε⟩, hz⟩
        obtain ⟨_, _, _, _, hGeom, _, hCent, _⟩ := hAmp p (hNear.2.1 hp) ε hε
        have hUeq : (B.ray p ε).1 = B.D.chart := hGeom.1
        have hCent6 := hCent.2.2.2.2.2.1 i z (by rw [hUeq]; exact hSkyInChart z hz)
          (hSkyModel z hz)
        exact hCent6.1
      have hC_inj : Set.InjOn (fun u => (u.1, A u)) C := by
        intro u hu v hv huv
        have h1 : u.1 = v.1 := (Prod.mk.inj huv).1
        have h2 : generationFlatToPhysical u.2 = generationFlatToPhysical v.2 := by
          rw [← hA_eq_flat u hu, ← hA_eq_flat v hv]
          exact (Prod.mk.inj huv).2
        have h2' : u.2 = v.2 := by
          have := congrArg generationFlatFromPhysical h2
          rwa [flatFromTo, flatFromTo] at this
        exact Prod.ext h1 h2'
      have hC_ana : ∀ u ∈ C, AnalyticAt ℂ A u := by
        rintro ⟨⟨p, ε⟩, z⟩ ⟨⟨hp, hε⟩, hz⟩
        apply pi_analyticAt
        intro q
        have hq : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser i false q))
            (fun p' ε' => B.Y p' ε' (.moser i false q)) := hAna (.moser i false q)
        have hzParent : z ∈ B.D.parent (.moser i false q) :=
          (hRanges (.moser i false q)).2.2.1 (hChartMoser i q (hSkyInChart z hz))
        exact reassociate_analyticAt (E := P9Pt) (hq (p, ε, z) ⟨hNear.2.1 hp, hε, hzParent⟩)
      have hC_fderiv : ∀ u ∈ C, ∃ L : P9Pt ≃L[ℂ] P9Pt,
          HasFDerivAt (fun x => A (u.1, x)) (L : P9Pt →L[ℂ] P9Pt) u.2 := by
        rintro ⟨⟨p, ε⟩, z⟩ ⟨⟨hp, hε⟩, hz⟩
        obtain ⟨L, hL⟩ := flatToPhysical_deriv_equiv z
        refine ⟨L, ?_⟩
        have hSliceAna : AnalyticAt ℂ (fun x => A ((p, ε), x)) z :=
          (hC_ana ((p, ε), z) ⟨⟨hp, hε⟩, hz⟩).comp (analyticAt_const.prod analyticAt_id)
        have hFD : HasFDerivAt (fun x => A ((p, ε), x)) (fderiv ℂ (fun x => A ((p, ε), x)) z) z :=
          hSliceAna.differentiableAt.hasFDerivAt
        obtain ⟨_, _, _, _, hGeom, _, hCent, _⟩ := hAmp p (hNear.2.1 hp) ε hε
        have hUeq : (B.ray p ε).1 = B.D.chart := hGeom.1
        have hCent6 := hCent.2.2.2.2.2.1 i z (by rw [hUeq]; exact hSkyInChart z hz)
          (hSkyModel z hz)
        rw [hL, ← hCent6.2.2.1]
        exact hFD
      obtain ⟨U, Vprod, J, _, hCU, hVopen, hImgV, _, hLeftJ, hRightJ, hJana⟩ :=
        hParamInv A C hC_compact hC_inj hC_ana hC_fderiv
      let Kphys : Set P9Pt := StoredSkyCore (.moser i true 0)
      let coreInter : Set P9Pt := ⋂ q : Fin 5, B.D.core (.moser i true q)
      have hCoreOpen : IsOpen coreInter :=
        isOpen_iInter_of_finite fun q => (hRanges (.moser i true q)).2.1
      let Vgood : Set ((GenerationParam k × ℂ) × P9Pt) :=
        {u | u ∈ Vprod ∧ J u ∈ B.D.chart i ∧ u.2 ∈ coreInter}
      have hSubGood : Kparam ×ˢ Kphys ⊆ interior Vgood := by
        rintro ⟨⟨p, ε⟩, w⟩ ⟨⟨hp, hε⟩, hw⟩
        obtain ⟨z, hzSky, hzw⟩ := hFlatImg i w hw
        have huC : ((p, ε), z) ∈ C := ⟨⟨hp, hε⟩, hzSky⟩
        have hAeq : A ((p, ε), z) = w := (hA_eq_flat _ huC).trans hzw
        have huV : ((p, ε), w) ∈ Vprod := by
          rw [← hAeq]
          exact hImgV ⟨((p, ε), z), huC, rfl⟩
        have hJeq : J ((p, ε), w) = z := by
          rw [← hAeq]
          exact hLeftJ ((p, ε), z) (hCU huC)
        have hJcont : ContinuousAt J ((p, ε), w) := (hJana _ huV).continuousAt
        have hMem1 : Vprod ∈ 𝓝 ((p, ε), w) := hVopen.mem_nhds huV
        have hMem2 : J ⁻¹' B.D.chart i ∈ 𝓝 ((p, ε), w) :=
          hJcont.preimage_mem_nhds ((hChartOpen i).mem_nhds (by rw [hJeq]; exact hSkyInChart z hzSky))
        have hwCore : w ∈ coreInter := Set.mem_iInter.mpr fun q => hSkyCore (.moser i true q) hw
        have hMem3 : (Set.univ ×ˢ coreInter) ∈ 𝓝 ((p, ε), w) :=
          (isOpen_univ.prod hCoreOpen).mem_nhds ⟨Set.mem_univ _, hwCore⟩
        rw [mem_interior_iff_mem_nhds]
        filter_upwards [hMem1, hMem2, hMem3] with u hu1 hu2 hu3
        exact ⟨hu1, hu2, hu3.2⟩
      obtain ⟨Uparam, Vi0, _, hVi0Open, hKparamSub, hKphysSub, hProdSub⟩ :=
        generalized_tube_lemma hKParam (isCompact_moserInvCore i) isOpen_interior hSubGood
      let Vi := Vi0 ∩ coreInter
      refine ⟨Vi, ⟨hVi0Open.inter hCoreOpen, fun w hw =>
        ⟨hKphysSub hw, Set.mem_iInter.mpr fun q => hSkyCore (.moser i true q) hw⟩,
        fun q w hw => (Set.mem_iInter.mp hw.2) q⟩, ?_⟩
      intro p hp ε hε w hw
      have huGood : ((p, ε), w) ∈ Vgood :=
        interior_subset (hProdSub ⟨hKparamSub ⟨hp, hε⟩, hw.1⟩)
      have hzChart : J ((p, ε), w) ∈ B.D.chart i := huGood.2.1
      have hAw : storedMoser (B.Y p ε) i false (J ((p, ε), w)) = w := hRightJ _ huGood.1
      have hInvEq : storedMoser (B.Y p ε) i true w = J ((p, ε), w) :=
        calc
          storedMoser (B.Y p ε) i true w =
              storedMoser (B.Y p ε) i true (storedMoser (B.Y p ε) i false (J ((p, ε), w))) := by
            rw [hAw]
          _ = J ((p, ε), w) := (hMoserLeft p (hNear.2.1 hp) ε hε i (J ((p, ε), w)) hzChart).1
      rw [hInvEq]
      exact ⟨hzChart, hAw⟩
    choose V hV1 hV2 using hPerChart
    exact ⟨V, hV1, fun p hp ε hε i w hw => hV2 i p hp ε hε w hw⟩
  -- (3) Right evaluation inverse and density inverses on `B.nearby × closedBall 0 B.Tc × ball 0 B.D.pointRadius`
  have hEvalRight : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius,
        storedEval (B.Y p ε) false (storedEval (B.Y p ε) true x) = x ∧
        B.Y p ε (.density false) x * B.Y p ε (.density true) x = 1 ∧
        B.Y p ε (.density true) x * B.Y p ε (.density false) x = 1 := by
    intro p hp ε hε x hx
    obtain ⟨_, _, hChart, _⟩ := hAmp p hp ε hε
    obtain ⟨hE, _, hDen, _⟩ := hChart.2.2 x hx
    exact ⟨hE, hDen, by rw [mul_comm]; exact hDen⟩
  -- (4) Uniform left evaluation inverse on `ball 0 rE`
  have hEvalLeft : ∃ rE : ℝ, 0 < rE ∧ rE ≤ B.D.pointRadius ∧
      ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rE,
        storedEval (B.Y p ε) false x ∈ Metric.ball (0 : MPt) B.D.pointRadius ∧
        storedEval (B.Y p ε) true (storedEval (B.Y p ε) false x) = x := by
    let Kparam := a.retained ×ˢ Metric.closedBall (0 : ℂ) B.Tc
    let C : Set ((GenerationParam k × ℂ) × MPt) := Kparam ×ˢ {(0 : MPt)}
    let A : (GenerationParam k × ℂ) × MPt → MPt :=
      fun u => storedEval (B.Y u.1.1 u.1.2) false u.2
    let Ainv : (GenerationParam k × ℂ) × MPt → MPt :=
      fun u => storedEval (B.Y u.1.1 u.1.2) true u.2
    have hC_compact : IsCompact C := hKParam.prod isCompact_singleton
    have hC_inj : Set.InjOn (fun u => (u.1, A u)) C := by
      intro u hu v hv huv
      have h1 : u.1 = v.1 := (Prod.mk.inj huv).1
      have hu2 : u.2 = 0 := hu.2
      have hv2 : v.2 = 0 := hv.2
      exact Prod.ext h1 (hu2.trans hv2.symm)
    have hA_ana : ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
        AnalyticAt ℂ A ((p, ε), 0) := by
      intro p hp ε hε
      apply pi_analyticAt
      intro q
      have hq : componentAnalyticOn (E := MPt) B.nearby B.Tc (B.D.parent (.evaluation false q))
          (fun p' ε' => B.Y p' ε' (.evaluation false q)) := hAna (.evaluation false q)
      have h0Parent : (0 : MPt) ∈ B.D.parent (.evaluation false q) :=
        (hRanges (.evaluation false q)).2.2.1
          ((hBallCore 0 (Metric.mem_ball_self hPtPos)).1 false q)
      exact reassociate_analyticAt (E := MPt) (hq (p, ε, 0) ⟨hNear.2.1 hp, hε, h0Parent⟩)
    have hAinv_ana : ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
        AnalyticAt ℂ Ainv ((p, ε), 0) := by
      intro p hp ε hε
      apply pi_analyticAt
      intro q
      have hq : componentAnalyticOn (E := MPt) B.nearby B.Tc (B.D.parent (.evaluation true q))
          (fun p' ε' => B.Y p' ε' (.evaluation true q)) := hAna (.evaluation true q)
      have h0Parent : (0 : MPt) ∈ B.D.parent (.evaluation true q) :=
        (hRanges (.evaluation true q)).2.2.1
          ((hBallCore 0 (Metric.mem_ball_self hPtPos)).1 true q)
      exact reassociate_analyticAt (E := MPt) (hq (p, ε, 0) ⟨hNear.2.1 hp, hε, h0Parent⟩)
    have hC_ana : ∀ u ∈ C, AnalyticAt ℂ A u := by
      rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
      have hx0 : x = 0 := hx
      subst hx0
      exact hA_ana p hp ε hε
    have hC_fderiv : ∀ u ∈ C, ∃ L : MPt ≃L[ℂ] MPt,
        HasFDerivAt (fun x => A (u.1, x)) (L : MPt →L[ℂ] MPt) u.2 := by
      rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
      have hx0 : x = 0 := hx
      subst hx0
      obtain ⟨_, _, _, _, _, _, hCent, _⟩ := hAmp p (hNear.2.1 hp) ε hε
      exact ⟨ContinuousLinearEquiv.refl ℂ MPt, hCent.2.2.1⟩
    obtain ⟨UE, _, JE, hUEopen, hCUE, _, _, _, hLeftJE, _, _⟩ :=
      hParamInv A C hC_compact hC_inj hC_ana hC_fderiv
    let Sgood : Set ((GenerationParam k × ℂ) × MPt) :=
      {u | u ∈ UE ∧ u.2 ∈ Metric.ball (0 : MPt) B.D.pointRadius ∧
        A u ∈ Metric.ball (0 : MPt) B.D.pointRadius ∧ (u.1, Ainv (u.1, A u)) ∈ UE}
    have hSubGood : C ⊆ interior Sgood := by
      rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
      have hx0 : x = 0 := hx
      subst hx0
      obtain ⟨_, _, _, _, _, _, hCent, _⟩ := hAmp p (hNear.2.1 hp) ε hε
      have hA0 : A ((p, ε), 0) = 0 := hCent.1
      have hAinv0 : Ainv ((p, ε), 0) = 0 := hCent.2.1
      have hUmem : ((p, ε), (0 : MPt)) ∈ UE := hCUE ⟨⟨hp, hε⟩, rfl⟩
      have hAcont : ContinuousAt A ((p, ε), 0) := (hA_ana p hp ε hε).continuousAt
      have hAinvCont : ContinuousAt Ainv ((p, ε), 0) := (hAinv_ana p hp ε hε).continuousAt
      have hCompCont : ContinuousAt (fun u : (GenerationParam k × ℂ) × MPt => (u.1, Ainv (u.1, A u)))
          ((p, ε), 0) := by
        let pairFn : (GenerationParam k × ℂ) × MPt → (GenerationParam k × ℂ) × MPt :=
          fun u => (u.1, A u)
        have hPair : ContinuousAt pairFn ((p, ε), 0) := continuousAt_fst.prodMk hAcont
        have hAinvAt : ContinuousAt Ainv (pairFn ((p, ε), 0)) := by
          change ContinuousAt Ainv ((p, ε), A ((p, ε), 0))
          rw [hA0]
          exact hAinvCont
        have hAinvComp : ContinuousAt (fun u => Ainv (pairFn u)) ((p, ε), 0) :=
          ContinuousAt.comp (g := Ainv) (f := pairFn) hAinvAt hPair
        exact continuousAt_fst.prodMk hAinvComp
      have hMem1 : UE ∈ 𝓝 ((p, ε), (0 : MPt)) := hUEopen.mem_nhds hUmem
      have hMem2 : (Set.univ ×ˢ Metric.ball (0 : MPt) B.D.pointRadius) ∈ 𝓝 ((p, ε), (0 : MPt)) :=
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨Set.mem_univ _, Metric.mem_ball_self hPtPos⟩
      have hMem3 : A ⁻¹' Metric.ball (0 : MPt) B.D.pointRadius ∈ 𝓝 ((p, ε), (0 : MPt)) :=
        hAcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
          (by rw [hA0]; exact Metric.mem_ball_self hPtPos))
      have hMem4 : (fun u : (GenerationParam k × ℂ) × MPt => (u.1, Ainv (u.1, A u))) ⁻¹' UE ∈
          𝓝 ((p, ε), (0 : MPt)) :=
        hCompCont.preimage_mem_nhds (hUEopen.mem_nhds
          (by simpa [hA0, hAinv0] using hUmem))
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hMem1, hMem2, hMem3, hMem4] with u hu1 hu2 hu3 hu4
      exact ⟨hu1, hu2.2, hu3, hu4⟩
    obtain ⟨Uparam, Wx, _, hWxOpen, hKparamSub, h0Wx, hProdSub⟩ :=
      generalized_tube_lemma hKParam isCompact_singleton isOpen_interior hSubGood
    obtain ⟨r0, hr0pos, hr0sub⟩ := Metric.isOpen_iff.mp hWxOpen 0 (h0Wx rfl)
    refine ⟨min r0 B.D.pointRadius, lt_min hr0pos hPtPos, min_le_right _ _, ?_⟩
    intro p hp ε hε x hx
    have hxWx : x ∈ Wx := hr0sub (Metric.ball_subset_ball (min_le_left _ _) hx)
    have huGood : ((p, ε), x) ∈ Sgood :=
      interior_subset (hProdSub ⟨hKparamSub ⟨hp, hε⟩, hxWx⟩)
    have hyBall : storedEval (B.Y p ε) false x ∈ Metric.ball (0 : MPt) B.D.pointRadius := huGood.2.2.1
    refine ⟨hyBall, ?_⟩
    have hRight : storedEval (B.Y p ε) false (storedEval (B.Y p ε) true (storedEval (B.Y p ε) false x)) =
        storedEval (B.Y p ε) false x :=
      (hEvalRight p (hNear.2.1 hp) ε hε (storedEval (B.Y p ε) false x) hyBall).1
    have h1 := hLeftJE ((p, ε), storedEval (B.Y p ε) true (storedEval (B.Y p ε) false x))
      huGood.2.2.2
    have h2 := hLeftJE ((p, ε), x) huGood.1
    change JE ((p, ε), storedEval (B.Y p ε) false (storedEval (B.Y p ε) true (storedEval (B.Y p ε) false x))) =
      storedEval (B.Y p ε) true (storedEval (B.Y p ε) false x) at h1
    change JE ((p, ε), storedEval (B.Y p ε) false x) = x at h2
    rw [hRight] at h1
    exact h1.symm.trans h2
  exact ⟨hMoserLeft, hMoserRight, hEvalRight, hEvalLeft⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
