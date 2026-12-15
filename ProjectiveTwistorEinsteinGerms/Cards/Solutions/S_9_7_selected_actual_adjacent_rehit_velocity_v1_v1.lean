module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_actual_adjacent_rehit_velocity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_actual_adjacent_rehit_germs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_raw_rehit_velocity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_selected_normal_metric_frame_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_physical_rehit_pivot_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_spatial_jet_germ_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_partial_fderiv_apply
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology BigOperators

private theorem velocityFlatBaseContinuous (i : K5Chart) : Continuous (ft2RayBase i) := by
  apply continuous_pi
  intro b
  unfold ft2RayBase ft2Coord
  split_ifs <;> fun_prop

private theorem velocityFlatHitBase {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) (i : K5Chart) (z : P9Pt) :
    hitBase (P.physicalChart i) (generationFlatToPhysical z) = ft2RayBase i z := by
  have hpc : P.physicalChart i = (!i.2, !i.1) := hP.2.2.2.1 i
  funext ⟨a, b⟩
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [hitBase, generationFlatToPhysical, hpc, ft2RayBase, ft2Coord, p1Hat, p1Other]

private theorem frameDetAtHit {m : ℕ} {P : GenerationPresentation} {Λ : ℂ}
    {C : GenerationStage m} {D : GenerationDomains}
    {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow} {R : SourceStageReadout}
    (hT : IsFinitePhysicalRayTransport P Λ C D L A R) {i : K5Chart} {z : P9Pt}
    (hz : z ∈ C.chart i) :
    (A.frame 0 (hitBase (P.physicalChart i) (L.chartToPhysical 0 i z))).det ≠ 0 := by
  let x := hitBase (P.physicalChart i) (L.chartToPhysical 0 i z)
  have hc := (hT.2.2.2.2.2 i z hz).2.2.2.2.2.2.1.self_of_nhds
  have hx : x ∈ ball (0 : Point) A.chartRadius := by
    rw [mem_ball_zero_iff]
    exact hc.1
  have hNorm := (((hT.1.self_of_nhds.1).2.2.2.2.2.1).2 x hx).2.1
  have hη := congrArg Matrix.det metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one] at hη
  intro hZero
  have h := congrArg Matrix.det hNorm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hZero, zero_mul, zero_mul] at h
  rw [← h, zero_mul] at hη
  exact zero_ne_one hη

private theorem velocityPushCongruence (hDiff : T_9_7_spatial_jet_germ_congruence_v1)
    (hPartial : T_6_3_partial_fderiv_apply) (hComp : T_6_jet_multivariate_comp_congruent)
    (hCal : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) (χ χ' : ℂ × MPt → MPt) (X X' V V' : ℂ → MPt) (U : Set MPt)
    (hOpen : IsOpen U) (hx : X 0 ∈ U) (hx' : X' 0 = X 0)
    (hχ : ∀ x ∈ U, AnalyticAt ℂ χ (0,x) ∧ AnalyticAt ℂ χ' (0,x))
    (hMaps : ∀ x ∈ U, jetTruncVec N (fun ε => χ (ε,x)) =
      jetTruncVec N (fun ε => χ' (ε,x)))
    (hX : AnalyticAt ℂ X 0) (hX' : AnalyticAt ℂ X' 0)
    (hV : AnalyticAt ℂ V 0) (hV' : AnalyticAt ℂ V' 0)
    (hXEq : jetTruncVec N X = jetTruncVec N X')
    (hVEq : jetTruncVec N V = jetTruncVec N V') :
    jetTruncVec N (fun ε => fderiv ℂ (fun x => χ (ε,x)) (X ε) (V ε)) =
      jetTruncVec N (fun ε => fderiv ℂ (fun x => χ' (ε,x)) (X' ε) (V' ε)) := by
  let g := fun (f : ℂ × MPt → MPt) (a : Index) (u : ℂ × MPt) => f u a
  let b := fun j : Index => (Pi.single j (1 : ℂ) : MPt)
  let d := fun (f : ℂ × MPt → MPt) (a j : Index) (u : ℂ × MPt) =>
    fderiv ℂ (g f a) u ((0 : ℂ), b j)
  have hg {f : ℂ × MPt → MPt} {u : ℂ × MPt} (hf : AnalyticAt ℂ f u) (a : Index) :
      AnalyticAt ℂ (g f a) u :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).analyticAt _).comp hf
  have hd {f : ℂ × MPt → MPt} {u : ℂ × MPt} (hf : AnalyticAt ℂ f u) (a j : Index) :
      AnalyticAt ℂ (d f a j) u :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), b j)).analyticAt _).comp (hg hf a).fderiv
  have hBasis {f : ℂ × MPt → MPt} {u : ℂ × MPt} (hf : AnalyticAt ℂ f u) (a j : Index) :
      d f a j u = fderiv ℂ f u ((0 : ℂ), b j) a := by
    exact congrArg (fun K : ℂ × MPt →L[ℂ] ℂ => K ((0 : ℂ), b j))
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp u
        hf.differentiableAt.hasFDerivAt).fderiv)
  have hSumForm (f : ℂ × MPt → MPt) (F D : ℂ → MPt) (hF : AnalyticAt ℂ F 0)
      (hf : AnalyticAt ℂ f (0,F 0)) (a : Index) :
      (fun ε => fderiv ℂ (fun x => f (ε,x)) (F ε) (D ε) a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ j : Index, d f a j (ε,F ε) * D ε j := by
    have hPath : AnalyticAt ℂ (fun ε : ℂ => (ε,F ε)) 0 := analyticAt_id.prod hF
    filter_upwards [hPath.continuousAt.eventually hf.eventually_analyticAt] with ε he
    rw [hPartial f ε (F ε) he.differentiableAt]
    let B := fderiv ℂ f (ε,F ε)
    have hb : (0,D ε) = ∑ j : Index, D ε j • ((0 : ℂ), b j) := by
      ext
      · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
      · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, b, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change B (0,D ε) a = _
    rw [hb, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hBasis he]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hχX := hχ (X 0) hx
  have hχX' : AnalyticAt ℂ χ' (0,X' 0) := by
    rw [hx']
    exact hχX.2
  obtain ⟨_, hCong, _, _, _, _, hMul, _, _, hSum, _⟩ := hCal.1
  funext a
  refine (hCong N (hSumForm χ X V hX hχX.1 a)).trans
    (?_ : jetTrunc N (fun ε => ∑ j : Index, d χ a j (ε,X ε) * V ε j) = _)
  refine Eq.trans ?_ ((hCong N (hSumForm χ' X' V' hX' hχX' a)).symm)
  have hD (j : Index) : AnalyticAt ℂ (fun ε => d χ a j (ε,X ε)) 0 :=
    (hd hχX.1 a j).comp (f := fun ε : ℂ => (ε,X ε)) (analyticAt_id.prod hX)
  have hD' (j : Index) : AnalyticAt ℂ (fun ε => d χ' a j (ε,X' ε)) 0 :=
    (hd hχX' a j).comp (f := fun ε : ℂ => (ε,X' ε)) (analyticAt_id.prod hX')
  have hVj (j : Index) : AnalyticAt ℂ (fun ε => V ε j) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).analyticAt _).comp hV
  have hVj' (j : Index) : AnalyticAt ℂ (fun ε => V' ε j) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).analyticAt _).comp hV'
  refine (hSum N Finset.univ (fun j ε => d χ a j (ε,X ε) * V ε j)
    (fun j _ => (hD j).fun_mul (hVj j))).trans ?_
  refine Eq.trans ?_ (hSum N Finset.univ (fun j ε => d χ' a j (ε,X' ε) * V' ε j)
    (fun j _ => (hD' j).fun_mul (hVj' j))).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  have hDj : jetTrunc N (fun ε => d χ a j (ε,X ε)) =
      jetTrunc N (fun ε => d χ' a j (ε,X' ε)) := by
    refine hComp Index N (d χ a j) (d χ' a j) X X' hX hX'
      (hd hχX.1 a j) (hd hχX.2 a j) ?_ hXEq
    filter_upwards [hOpen.mem_nhds hx] with x hxU
    obtain ⟨hF,hG⟩ := hχ x hxU
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ U := hOpen.mem_nhds hxU
    exact hDiff MPt N (g χ a) (g χ' a) x (hg hF a) (hg hG a)
      (hNear.mono fun y hy => congrFun (hMaps y hy) a) (b j)
  exact (hMul N (hD j) (hVj j)).trans
    ((congrArg₂ (· * ·) hDj (congrFun hVEq j)).trans (hMul N (hD' j) (hVj' j)).symm)

private theorem adjacentAffineSlopeAtHit
    (hTrunc : T_6_jet_trunc_truncate) (hCal : T_5_ft14_step_jet_calculus_v1)
    (hComp : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {P : GenerationPresentation} {Λ : ℂ}
    {C : GenerationStage N} {C' : GenerationStage (N + 1)} {D D' : GenerationDomains}
    {R R' : SourceStageReadout} {L L' : FiniteSourceMetricLift} {A A' : FinitePhysicalRayFlow}
    (i : K5Chart) (z : P9Pt)
    (hR : IsSourceStageReadout C R) (hR' : IsSourceStageReadout C' R')
    (hT : IsFinitePhysicalRayTransport P Λ C D L A R)
    (hT' : IsFinitePhysicalRayTransport P Λ C' D' L' A' R')
    (hL : L.toRawSourceOpticalLift = R.lift) (hL' : L'.toRawSourceOpticalLift = R'.lift)
    (hz : z ∈ C.chart i) (hz' : z ∈ C'.chart i)
    (hDensity : ∀ x : MPt, restriction N (C'.density x) = C.density x)
    (hSpeed : AnalyticAt ℂ (fun ε => L.projectedVelocityScale ε i z) 0)
    (hSpeed' : AnalyticAt ℂ (fun ε => L'.projectedVelocityScale ε i z) 0)
    (hSpeeds : jetTrunc N (fun ε => L.projectedVelocityScale ε i z) =
      jetTrunc N (fun ε => L'.projectedVelocityScale ε i z)) :
    let X := fun ε => L.rayPoint ε i z (L.physicalHitTime ε i z)
    let X' := fun ε => L'.rayPoint ε i z (L'.physicalHitTime ε i z)
    AnalyticAt ℂ X 0 → AnalyticAt ℂ X' 0 → X' 0 = X 0 →
    X 0 ∈ ball (0 : MPt) R.pointRadius → X 0 ∈ ball (0 : MPt) R'.pointRadius →
    jetTruncVec N X = jetTruncVec N X' →
    jetTrunc N (fun ε => L.affineSlope ε i z) =
      jetTrunc N (fun ε => L'.affineSlope ε i z) := by
  intro X X' hX hX' hX₀ hx hx' hXX'
  let ρ := fun ε => R.lift.density ε (X ε)
  let ρ' := fun ε => R'.lift.density ε (X' ε)
  have hρ : AnalyticAt ℂ ρ 0 := ((hR.2.2.2.1 _ hx).1).comp (f := fun ε : ℂ => (ε,X ε)) (analyticAt_id.prod hX)
  have hρ' : AnalyticAt ℂ ρ' 0 := by
    have hx'' : X' 0 ∈ ball (0 : MPt) R'.pointRadius := by simpa only [hX₀] using hx'
    exact ((hR'.2.2.2.1 _ hx'').1).comp (f := fun ε : ℂ => (ε,X' ε)) (analyticAt_id.prod hX')
  have hRho : jetTrunc N ρ = jetTrunc N ρ' := by
    refine hComp Index N (fun w => R.lift.density w.1 w.2) (fun w => R'.lift.density w.1 w.2)
      X X' hX hX' (hR.2.2.2.1 _ hx).1 (hR'.2.2.2.1 _ hx').1 ?_ hXX'
    filter_upwards [isOpen_ball.mem_nhds hx, isOpen_ball.mem_nhds hx'] with x hx₁ hx₂
    calc
      _ = C.density x := (hR.2.2.1.2.2.2.1 x hx₁).1.symm
      _ = restriction N (C'.density x) := (hDensity x).symm
      _ = restriction N (jetTrunc (N+1) (fun ε => R'.lift.density ε x)) :=
        congrArg (restriction N) (hR'.2.2.1.2.2.2.1 x hx₂).1
      _ = _ := hTrunc N (N + 1) (Nat.le_succ N) _
  have hReadClock (M : FiniteSourceMetricLift) (Rₘ : SourceStageReadout)
      (he : M.toRawSourceOpticalLift = Rₘ.lift) :
      (fun ε => sourceRayDensity Rₘ.lift ε i z (M.physicalHitTime ε i z)) =
        fun ε => Rₘ.lift.density ε (M.rayPoint ε i z (M.physicalHitTime ε i z)) := by
    funext ε
    unfold sourceRayDensity
    rw [← congrArg (fun O : RawSourceOpticalLift => O.rayPoint ε i z (M.physicalHitTime ε i z)) he]
  have h₀ := (hT.2.2.2.2.2 i z hz).2.2.2.1
  have h₁ := (hT'.2.2.2.2.2 i z hz').2.2.2.1
  change _ = jetTrunc N (fun ε =>
    (fun v => sourceRayDensity R.lift v i z (L.physicalHitTime v i z)) ε ^ 2 *
      L.projectedVelocityScale ε i z) at h₀
  change _ = jetTrunc (N+1) (fun ε =>
    (fun v => sourceRayDensity R'.lift v i z (L'.physicalHitTime v i z)) ε ^ 2 *
      L'.projectedVelocityScale ε i z) at h₁
  rw [hReadClock L R hL] at h₀
  rw [hReadClock L' R' hL'] at h₁
  have cut (f : ℂ → ℂ) := hTrunc N (N + 1) (Nat.le_succ N) f
  have h₁N := (cut _).symm.trans ((congrArg (restriction N) h₁).trans (cut _))
  have hMul := hCal.1.2.2.2.2.2.2.1
  have hSq : jetTrunc N (fun ε => ρ ε ^ 2) = jetTrunc N (fun ε => ρ' ε ^ 2) := by
    rw [show (fun ε => ρ ε ^ 2) = (fun ε => ρ ε * ρ ε) from funext fun ε => pow_two (ρ ε),
      show (fun ε => ρ' ε ^ 2) = (fun ε => ρ' ε * ρ' ε) from funext fun ε => pow_two (ρ' ε),
      hMul N hρ hρ, hMul N hρ' hρ', hRho]
  exact h₀.trans ((hMul N (hρ.pow 2) hSpeed).trans
    ((congrArg₂ (· * ·) hSq hSpeeds).trans ((hMul N (hρ'.pow 2) hSpeed').symm.trans h₁N.symm)))

set_option maxHeartbeats 1000000 in
theorem S_9_7_selected_actual_adjacent_rehit_velocity_v1_v1
    (hBase : T_9_7_selected_actual_adjacent_rehit_germs_v1)
    (hRaw : T_9_7_adjacent_raw_rehit_velocity_v1)
    (hFrame : T_9_7_adjacent_selected_normal_metric_frame_v1)
    (hPivot : T_9_7_adjacent_physical_rehit_pivot_v1)
    (hDiff : T_9_7_spatial_jet_germ_congruence_v1)
    (hPartial : T_6_3_partial_fderiv_apply)
    (hComp : T_6_jet_multivariate_comp_congruent)
    (hTrunc : T_6_jet_trunc_truncate)
    (hCal : T_5_ft14_step_jet_calculus_v1) :
    T_9_7_selected_actual_adjacent_rehit_velocity_v1 := by
  intro k P a E₀ E U δ R F W J N p L L' A A' S S' Y Y' hP hRepair hA hCan hFR₀ hFR hE hNear
    hFull hp hW hJ hWit hWit' hRestr hDensity hχ hχ' hActual hActual' i z hz
  let Rₙ := E.readout N p
  let Rₛ := E.readout (N+1) p
  let D := F.domain N p
  let D' := F.domain (N+1) p
  let χ := fun w : ℂ × MPt => L.toNormal w.1 w.2
  let χ' := fun w : ℂ × MPt => L'.toNormal w.1 w.2
  let Uraw := ball (0 : MPt) Rₙ.pointRadius ∩ ball (0 : MPt) Rₛ.pointRadius
  let rDir := min Rₙ.directionRadius Rₛ.directionRadius
  have hp₀ := hFull.1.2.2 hp
  have hRead (m : ℕ) : IsSourceStageReadout (E.stage m p) (E.readout m p) :=
    (hFR.1.2 p hp₀ m).1.1.1
  have hC (m : ℕ) : IsFiniteContactStage (E.stage m p) := (hFR.1.1.1.2.2.2 p hp₀).1 m
  have hCore (m : ℕ) : z ∈ (E.stage m p).chart i := by
    obtain ⟨dₘ, rₘ, hdₘ, hrₘ, hTube⟩ := (hC m).1
    exact hTube i ⟨by simpa [hz.1.1] using hdₘ, by simpa [hz.1.2.1] using hdₘ,
      by simpa [hz.1.2.2] using hdₘ, hz.2.1.trans_lt hrₘ, hz.2.2.trans_lt hrₘ⟩
  have hInOpen (m : ℕ) : IsOpen ((E.stage m p).chart i) := by
    rw [← ((hC m).2.2.1 i).1]
    exact ((hC m).2.1 i i).1
  have hHit (j : K5Chart) (y : P9Pt) (hy : y ∈ (E.stage N p).chart j) :
      AnalyticAt ℂ (fun ε => L.physicalHitTime ε j y) 0 ∧ L.physicalHitTime 0 j y = 0 :=
    ⟨(hActual j y hy).2.2.1.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const), (hActual j y hy).2.1⟩
  have hHit' (j : K5Chart) (y : P9Pt) (hy : y ∈ (E.stage (N+1) p).chart j) :
      AnalyticAt ℂ (fun ε => L'.physicalHitTime ε j y) 0 ∧ L'.physicalHitTime 0 j y = 0 :=
    ⟨(hActual' j y hy).2.2.1.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const), (hActual' j y hy).2.1⟩
  obtain ⟨⟨r₀, hr₀, hMaps⟩, hBases⟩ := hBase P a E₀ E U δ R F W J N p L L' A A' S S' Y Y'
    hP hRepair hA hCan hFR₀ hFR hE hNear hFull hp hW hJ hWit hWit' hRestr hDensity hχ hχ' hHit hHit'
  obtain ⟨rF, hrF, hFrA, hFr⟩ := hFrame P a E F W J N p L L' A A' S S' Y Y'
    hP hW hJ hFull hp hWit hWit'
  let Unorm := ball (0 : MPt) r₀ ∩ {x : MPt | AnalyticAt ℂ χ (0,x) ∧ AnalyticAt ℂ χ' (0,x)}
  have hUnorm : IsOpen Unorm := isOpen_ball.inter
    (isOpen_iff_mem_nhds.mpr fun x hx => by
      have hLine : Continuous (fun x : MPt => ((0 : ℂ),x)) := continuous_const.prodMk continuous_id
      exact hLine.continuousAt.eventually
        (hx.1.eventually_analyticAt.and hx.2.eventually_analyticAt))
  have hFlatBase : ft2RayBase i z = 0 := by
    ext c
    simp [ft2RayBase, ft2Coord, hz.1.1, hz.1.2.1, hz.1.2.2]
  have hPositive (m : ℕ) : 0 < (E.readout m p).pointRadius := (hRead m).1
  have hPre : ∀ᶠ y in 𝓝 z,
      ft2RayBase i y ∈ Uraw ∧ ft2RayBase i y ∈ Unorm ∧ ft2RayBase i y ∈ ball (0 : MPt) rF := by
    have hAtZero : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ Uraw ∧ x ∈ Unorm ∧ x ∈ ball (0 : MPt) rF := by
      filter_upwards [ball_mem_nhds (0 : MPt) (hPositive N), ball_mem_nhds (0 : MPt) (hPositive (N+1)),
        hUnorm.mem_nhds (show (0 : MPt) ∈ Unorm from ⟨mem_ball_self hr₀,hχ,hχ'⟩),
        ball_mem_nhds (0 : MPt) hrF] with x h₁ h₂ h₃ h₄
      exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    have hAtFlat : ∀ᶠ x in 𝓝 (ft2RayBase i z), x ∈ Uraw ∧ x ∈ Unorm ∧ x ∈ ball (0 : MPt) rF := by
      rw [hFlatBase]
      exact hAtZero
    exact (velocityFlatBaseContinuous i).continuousAt.tendsto.eventually hAtFlat
  let q := fun y : P9Pt => (![y 2,y 4] : K5Dir)
  have hqCont : Continuous q := by
    apply continuous_pi
    intro c
    fin_cases c
    · exact continuous_apply (2 : Fin 5)
    · exact continuous_apply (4 : Fin 5)
  have hrDir : 1 < rDir := lt_min
    (hFR.1.2 p hp₀ N).1.1.1.2.1 (hFR.1.2 p hp₀ (N+1)).1.1.1.2.1
  have hqz : ‖q z‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro c
    fin_cases c
    · exact hz.2.1
    · exact hz.2.2
  have hNearQ : ∀ᶠ y in 𝓝 z, ‖q y‖ < rDir :=
    hqCont.norm.continuousAt.eventually_lt continuousAt_const (hqz.trans_lt hrDir)
  filter_upwards [(hInOpen N).mem_nhds (hCore N), (hInOpen (N+1)).mem_nhds (hCore (N+1)),
    hPre, hNearQ, hBases i z hz] with y hy hy' hpy hqy hPts
  let τ := fun (M : FiniteSourceMetricLift) ε => M.physicalHitTime ε i y
  let X := fun (M : FiniteSourceMetricLift) ε => M.rayPoint ε i y (τ M ε)
  let V := fun (M : FiniteSourceMetricLift) ε => deriv (M.rayPoint ε i y) (τ M ε)
  let w := fun (M : FiniteSourceMetricLift) ε => M.chartToPhysical ε i y
  let B := fun (M : FiniteSourceMetricLift) ε => hitBase (P.physicalChart i) (w M ε)
  let K := fun ε => A.frame ε (B L ε)
  let K' := fun ε => A'.frame ε (B L' ε)
  have hLift := hWit.1
  have hLift' := hWit'.1
  have hT := hWit.2.2.2.1
  have hT' := hWit'.2.2.2.1
  have hCutGraph : ∀ x ∈ Uraw, ∀ j : K5Chart, ∀ v : K5Dir, ‖v‖ < rDir →
      restriction N ((E.stage (N+1) p).graph j x v) = (E.stage N p).graph j x v := by
    intro x hx j v hv
    exact hRestr x hx.2 j v (mem_ball_zero_iff.mpr (hv.trans_le (min_le_right _ _)))
  obtain ⟨hX,hX',hV,hV',hQ,hQ',hVV'⟩ := hRaw P a E N p L L' i y hFR hp₀ hLift hLift'
    hCutGraph hDensity hy hy' hpy.1 hqy (hHit i y hy).1 (hHit' i y hy').1
    (hHit i y hy).2 (hHit' i y hy').2 hPts.1
  have hFlatSource {m : ℕ} (M : FiniteSourceMetricLift)
      (hM : M.toRawSourceOpticalLift = (E.readout m p).lift)
      (hym : y ∈ (E.stage m p).chart i) (hτ : τ M 0 = 0) :
      X M 0 = ft2RayBase i y := by
    change M.rayPoint 0 i y (τ M 0) = _
    rw [hτ]
    exact (congrArg (fun O : RawSourceOpticalLift => O.rayPoint 0 i y 0) hM).trans
      ((((hFR.2.2.2.2 p hp₀).2 m).2.2.2 i y hym).1)
  have hX₀ := hFlatSource L hLift hy (hHit i y hy).2
  have hX₀' := hFlatSource L' hLift' hy' (hHit' i y hy').2
  have hPush := velocityPushCongruence hDiff hPartial hComp hCal N χ χ' (X L) (X L') (V L) (V L')
    Unorm hUnorm (hX₀.symm ▸ hpy.2.1) (hX₀'.trans hX₀.symm) (fun _ hx => hx.2)
    (fun x hx => (hMaps x hx.1).2.2) hX hX' hV hV' hPts.1 hVV'
  obtain ⟨hwZero,_,_,hwJ,hSpeedJ⟩ := hActual i y hy
  obtain ⟨hwZero',_,_,hwJ',hSpeedJ'⟩ := hActual' i y hy'
  have hw : AnalyticAt ℂ (w L) 0 := hwJ.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)
  have hw' : AnalyticAt ℂ (w L') 0 := hwJ'.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)
  have hSpeed : AnalyticAt ℂ (fun ε => L.projectedVelocityScale ε i y) 0 :=
    hSpeedJ.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)
  have hSpeed' : AnalyticAt ℂ (fun ε => L'.projectedVelocityScale ε i y) 0 :=
    hSpeedJ'.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)
  have hBaseAnalytic (c : Bool × Bool) (v : ℂ → P9Pt) (hv : AnalyticAt ℂ v 0) :
      AnalyticAt ℂ (fun ε => hitBase c (v ε)) 0 := by
    apply AnalyticAt.pi
    intro b
    unfold hitBase
    split_ifs
    · exact analyticAt_const
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt _).comp hv
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt _).comp hv
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt _).comp hv
  have hB := hBaseAnalytic (P.physicalChart i) (w L) hw
  have hB' := hBaseAnalytic (P.physicalChart i) (w L') hw'
  have hB₀ : B L 0 = ft2RayBase i y :=
    (congrArg (hitBase (P.physicalChart i)) hwZero).trans (velocityFlatHitBase hP i y)
  have hB₀' : B L' 0 = ft2RayBase i y :=
    (congrArg (hitBase (P.physicalChart i)) hwZero').trans (velocityFlatHitBase hP i y)
  have hxFr : B L 0 ∈ ball (0 : Point) rF := hB₀.symm ▸ hpy.2.2
  have hxFr' : B L' 0 ∈ ball (0 : Point) rF := hB₀'.symm ▸ hpy.2.2
  have hFrA₀ (b c : Index) := (hFrA b c).2.2.1 (0,B L 0) ⟨mem_ball_self hrF,hxFr⟩
  have hFrA₁ (b c : Index) := (hFrA b c).2.2.2 (0,B L' 0) ⟨mem_ball_self hrF,hxFr'⟩
  have hK (b c : Index) : AnalyticAt ℂ (fun ε => K ε b c) 0 ∧
      AnalyticAt ℂ (fun ε => K' ε b c) 0 :=
    ⟨(hFrA₀ b c).comp (f := fun ε : ℂ => (ε,B L ε)) (analyticAt_id.prod hB), (hFrA₁ b c).comp (f := fun ε : ℂ => (ε,B L' ε)) (analyticAt_id.prod hB')⟩
  have hNearFrame : ∀ᶠ x in 𝓝 (B L 0), x ∈ ball (0 : Point) rF :=
    isOpen_ball.mem_nhds hxFr
  have hKK' (b c : Index) : jetTrunc N (fun ε => K ε b c) = jetTrunc N (fun ε => K' ε b c) :=
    hComp Index N (fun u => A.frame u.1 u.2 b c) (fun u => A'.frame u.1 u.2 b c) (B L) (B L')
      hB hB' (hFrA₀ b c) ((hFrA b c).2.2.2 (0,B L 0) ⟨mem_ball_self hrF,hxFr⟩)
      (hNearFrame.mono fun x hx => (hFr x hx b c).2) hPts.2
  obtain ⟨hWW',hSpeeds⟩ := hPivot N P (a.label p) (E.stage N p) (E.stage (N+1) p) D D' Rₙ Rₛ
    L L' A A' i y hT hT' hy hy' hw hw' hSpeed hSpeed' hK (frameDetAtHit hT hy) hKK' hPts.2 hPush
  have hSlope := adjacentAffineSlopeAtHit hTrunc hCal hComp i y (hRead N) (hRead (N+1))
    hT hT' hLift hLift' hy hy' hDensity hSpeed hSpeed' hSpeeds hX hX'
    (hX₀'.trans hX₀.symm) (by change X L 0 ∈ _; rw [hX₀]; exact hpy.1.1)
    (by change X L 0 ∈ _; rw [hX₀]; exact hpy.1.2) hPts.1
  exact ⟨hQ,hQ',hVV',hPush,hWW',hSpeeds,hSlope⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
