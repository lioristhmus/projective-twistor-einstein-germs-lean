module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_rehit_raw_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_moving_rehit_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_varying_incidence_contact_covector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_incidence_contact_jet_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter Matrix
open scoped Topology

private theorem rehitGraphAngularAnalytic (f : ℂ → MPt → K5Dir → ℂ)
    (p₀ : ℂ × MPt × K5Dir)
    (hf : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => f p.1 p.2.1 p.2.2) p₀) (s : Fin 2) :
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => fderiv ℂ (f p.1 p.2.1) p.2.2 (Pi.single s 1)) p₀ := by
  refine (((ContinuousLinearMap.apply ℂ ℂ
    ((0 : ℂ), (0 : MPt), (Pi.single s 1 : K5Dir))).analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hline : HasFDerivAt (fun q : K5Dir => (p.1, p.2.1, q))
      ((0 : K5Dir →L[ℂ] ℂ).prod
        ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir))) p.2.2 :=
    (hasFDerivAt_const p.1 p.2.2).prodMk
      ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2))
  exact (congrArg (fun D : K5Dir →L[ℂ] ℂ => D (Pi.single s 1))
    (hp.differentiableAt.hasFDerivAt.comp p.2.2 hline).fderiv).symm

private theorem rehitGraphPositionAnalytic (f : ℂ → MPt → K5Dir → ℂ)
    (p₀ : ℂ × MPt × K5Dir)
    (hf : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => f p.1 p.2.1 p.2.2) p₀) (v : MPt) :
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => fderiv ℂ (fun y => f p.1 y p.2.2) p.2.1 v) p₀ := by
  refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v, (0 : K5Dir))).analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hline : HasFDerivAt (fun y : MPt => (p.1, y, p.2.2))
      ((0 : MPt →L[ℂ] ℂ).prod
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir))) p.2.1 :=
    (hasFDerivAt_const p.1 p.2.1).prodMk
      ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1))
  exact (congrArg (fun D : MPt →L[ℂ] ℂ => D v)
    (hp.differentiableAt.hasFDerivAt.comp p.2.1 hline).fderiv).symm

private theorem rehitGraphJetAnalytic (g : ℂ → MPt → K5Dir → ℂ)
    {p : ℂ × MPt × K5Dir}
    (hg : AnalyticAt ℂ (fun b : ℂ × MPt × K5Dir => g b.1 b.2.1 b.2.2) p) (s : Fin 5) :
    AnalyticAt ℂ (fun b : ℂ × MPt × K5Dir => k5Jet1 (g b.1 b.2.1) b.2.2 s) p := by
  have hq (r : Fin 2) : AnalyticAt ℂ (fun b : ℂ × MPt × K5Dir => b.2.2 r) p := by
    let pr : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj r
    have hp : AnalyticAt ℂ (fun b : ℂ × MPt × K5Dir => b.2.2) p :=
      analyticAt_snd.comp analyticAt_snd
    exact (pr.analyticAt _).comp_of_eq hp rfl
  have hAng (r : Fin 2) := rehitGraphAngularAnalytic g p hg r
  fin_cases s
  · exact hg.fun_sub ((hq 0).fun_mul (hAng 0))
  · exact hAng 0
  · exact hq 0
  · exact (hAng 1).neg
  · exact hq 1

set_option maxHeartbeats 1000000 in
theorem S_9_7_stored_rehit_raw_contact_v1_v1
    (hMoving : T_9_7_stored_moving_rehit_incidence_v1)
    (hLegendre : T_9_7_varying_incidence_contact_covector_v1)
    (hJetForm : T_9_7_finite_incidence_contact_jet_v1)
    (hComp : T_6_jet_multivariate_comp_congruent)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_stored_rehit_raw_contact_v1 := by
  intro N C R L U hC hRead hAn hU hField i w hw v X
  let g := fun ε => R.lift.graph ε i
  let angle := fun z : P9Pt => (![z 2, z 4] : K5Dir)
  let J := fun p : ℂ × P9Pt => k5Jet1 (g p.1 (X p.1 p.2)) (angle p.2)
  have hAngle (z : P9Pt) : AnalyticAt ℂ angle z := by
    apply analyticAt_pi_iff.mpr
    intro s
    fin_cases s
    · exact (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5)).analyticAt z
    · exact (ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5)).analyticAt z
  have hX (z : P9Pt) (hz : z ∈ U i) : AnalyticAt ℂ (fun p : ℂ × P9Pt => X p.1 p.2) (0, z) := by
    obtain ⟨hDom, hτ0, _, hτ⟩ := hField i z hz
    have hRay := (hAn.2.2.2.2.1 i z (Or.inl (Or.inl ((hU i).2 hz)))).1
    have hL : AnalyticAt ℂ (fun p : ℂ × P9Pt => (p.1, p.2, L.physicalHitTime p.1 i p.2)) (0, z) :=
      analyticAt_fst.prod (analyticAt_snd.prod hτ)
    exact AnalyticAt.pi fun a => (hRay a).comp_of_eq hL (by simp [hτ0])
  have hSlice (z : P9Pt) (hz : z ∈ U i) :
      AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2) (0, X 0 z, angle z) := by
    obtain ⟨hDom, hτ0, hDir0, _⟩ := hField i z hz
    have h0 : (0 : ℂ) ∈ R.rayDomain i z := mem_of_mem_nhds hDom
    have h := (hAn.2.2.2.1 i z (Or.inl ((hU i).2 hz)) 0 h0).2.2.2.1
    simpa [X, angle, g, hτ0, hDir0] using h
  have hJ : AnalyticAt ℂ J (0, w) := by
    have hPr : AnalyticAt ℂ (fun p : ℂ × P9Pt => p.2) (0, w) := analyticAt_snd
    have hAngleW : AnalyticAt ℂ (fun p : ℂ × P9Pt => angle p.2) (0, w) :=
      (hAngle w).comp_of_eq hPr rfl
    have hInputs : AnalyticAt ℂ (fun p : ℂ × P9Pt => (p.1, X p.1 p.2, angle p.2)) (0, w) :=
      analyticAt_fst.prod ((hX w hw).prod hAngleW)
    exact AnalyticAt.pi fun s => (rehitGraphJetAnalytic g (hSlice w hw) s).comp_of_eq hInputs rfl
  obtain ⟨_, _, hConst, _, _, _, hMul, _, _, hSum, _⟩ := hCal.1
  have hAt (z : P9Pt) (hz : z ∈ U i) :
      let τ := fun ε => L.physicalHitTime ε i z
      let vel := fun ε => deriv (R.lift.rayPoint ε i z) (τ ε)
      (∀ s : Fin 5, jetTrunc N (fun ε => J (ε, z) s) = algebraMap ℂ (JetAlgebra N) (z s)) ∧
      ∀ u : MPt,
        jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (X ε z)) (vel ε) u) =
          jetTrunc N (fun ε => fderiv ℂ (fun y => g ε y (angle z)) (X ε z) u) := by
    intro τ vel
    obtain ⟨hDom, hτ0, hDir0, hτa⟩ := hField i z hz
    have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
    have hτ : AnalyticAt ℂ τ 0 := hτa.comp_of_eq hLine rfl
    have hp0 : (0 : ℂ) ∈ R.rayDomain i z := mem_of_mem_nhds hDom
    let q := fun ε : ℂ => ![(R.lift.rayDir ε i z (τ ε)).1, (R.lift.rayDir ε i z (τ ε)).2]
    have hq0 : q 0 = angle z := by simp [q, τ, hτ0, hDir0, angle]
    have hqa : AnalyticAt ℂ q 0 := by
      have hraw := (hAn.2.2.2.1 i z (Or.inl ((hU i).2 hz)) 0 hp0).2.1
      have htime : AnalyticAt ℂ (fun ε => (ε, τ ε)) 0 := analyticAt_id.prod hτ
      have hri : AnalyticAt ℂ (fun ε => R.lift.rayDir ε i z (τ ε)) 0 :=
        hraw.comp_of_eq htime (by
          rw [show τ 0 = 0 from hτ0])
      apply analyticAt_pi_iff.mpr
      intro s
      fin_cases s
      · exact analyticAt_fst.comp hri
      · exact analyticAt_snd.comp hri
    obtain ⟨hInc, hCov⟩ := hMoving N C R L hC hRead hAn i z ((hU i).2 hz) hDom hτ0 hτ
    have hqJet : jetTruncVec N q = jetTruncVec N (fun _ => angle z) := by
      funext s
      fin_cases s
      · exact (hInc 2).trans (hConst N (z 2)).symm
      · exact (hInc 4).trans (hConst N (z 4)).symm
    have hXLine : AnalyticAt ℂ (fun ε => X ε z) 0 := (hX z hz).comp_of_eq hLine rfl
    have hP : AnalyticAt ℂ (fun p : ℂ × K5Dir => p.1) (0, q 0) := analyticAt_fst
    have hXP : AnalyticAt ℂ (fun p : ℂ × K5Dir => X p.1 z) (0, q 0) :=
      hXLine.comp_of_eq hP rfl
    have hArg : AnalyticAt ℂ (fun p : ℂ × K5Dir => (p.1, X p.1 z, p.2)) (0, q 0) :=
      hP.prod (hXP.prod analyticAt_snd)
    have hG := hSlice z hz
    rw [← hq0] at hG
    have hMove (F : ℂ × K5Dir → ℂ) (ha : AnalyticAt ℂ F (0, q 0)) :=
      hComp (Fin 2) N F F q (fun _ => angle z) hqa analyticAt_const ha ha
        (Eventually.of_forall fun _ => rfl) hqJet
    refine ⟨fun s => ?_, fun u => ?_⟩
    · let F := fun p : ℂ × K5Dir => k5Jet1 (g p.1 (X p.1 z)) p.2 s
      have hF : AnalyticAt ℂ F (0, q 0) :=
        (rehitGraphJetAnalytic g hG s).comp_of_eq hArg rfl
      exact (hMove F hF).symm.trans (hInc s)
    · let F := fun p : ℂ × K5Dir => fderiv ℂ (fun y => g p.1 y p.2) (X p.1 z) u
      have hF : AnalyticAt ℂ F (0, q 0) :=
        (rehitGraphPositionAnalytic g _ hG u).comp_of_eq hArg rfl
      exact (hCov u).trans (hMove F hF)
  have hWindow : ∀ᶠ z in 𝓝 w, z ∈ U i := (hU i).1.mem_nhds hw
  have hForm := hJetForm N J w hJ (hWindow.mono fun z hz => (hAt z hz).1) v
  let u := fun ε => fderiv ℂ (X ε) w v
  let A := fun ε b => metricPair (R.lift.auxMetric ε (X ε w))
    (deriv (R.lift.rayPoint ε i w) (L.physicalHitTime ε i w)) (Pi.single b 1)
  let G := fun ε b => fderiv ℂ (fun y => g ε y (angle w)) (X ε w) (Pi.single b 1)
  -- The fixed-vector equality from hAt is linear in the direction.
  -- Apply it basiswise after analytic multiplication with the derivatives of X.
  have hWLine : AnalyticAt ℂ (fun ε : ℂ => (ε, w)) 0 := analyticAt_id.prod analyticAt_const
  have hXa := hX w hw
  have hXs : AnalyticAt ℂ (fun ε => X ε w) 0 := hXa.comp_of_eq hWLine rfl
  have hUa (b : Index) : AnalyticAt ℂ (fun ε => u ε b) 0 := by
    let pr : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj b
    let P := fun p : ℂ × P9Pt => X p.1 p.2 b
    have hP : AnalyticAt ℂ P (0, w) := (pr.analyticAt _).comp hXa
    have hD : AnalyticAt ℂ (fun p : ℂ × P9Pt => fderiv ℂ P p (0, v)) (0, w) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hP.fderiv
    refine (hD.comp_of_eq hWLine rfl).congr ?_
    filter_upwards [hWLine.continuousAt.eventually hXa.eventually_analyticAt] with ε hε
    have hMap : HasFDerivAt (fun z : P9Pt => (ε, z))
        ((0 : P9Pt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ P9Pt)) w :=
      (hasFDerivAt_const ε w).prodMk (hasFDerivAt_id w)
    have hDX := hε.differentiableAt.hasFDerivAt.comp w hMap
    have hDP := (pr.hasFDerivAt.comp (ε, w) hε.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (pr ∘ fun p : ℂ × P9Pt => X p.1 p.2) (ε, w) (0, v) = fderiv ℂ (X ε) w v b
    rw [hDP]
    exact (congrArg (fun LM : P9Pt →L[ℂ] MPt => LM v b) hDX.fderiv).symm
  have hGinput : AnalyticAt ℂ (fun ε => (ε, X ε w, angle w)) 0 :=
    analyticAt_id.prod (hXs.prod analyticAt_const)
  have hGa (b : Index) : AnalyticAt ℂ (fun ε => G ε b) 0 :=
    (rehitGraphPositionAnalytic g _ (hSlice w hw) (Pi.single b 1)).comp_of_eq hGinput rfl
  obtain ⟨hDom, hτ0, _, hτa⟩ := hField i w hw
  have h0 : (0 : ℂ) ∈ R.rayDomain i w := mem_of_mem_nhds hDom
  obtain ⟨hRay, _, _, _, hMA⟩ := hAn.2.2.2.1 i w (Or.inl ((hU i).2 hw)) 0 h0
  have hRayVec : AnalyticAt ℂ (fun x : ℂ × ℂ => R.lift.rayPoint x.1 i w x.2) (0, 0) :=
    AnalyticAt.pi hRay
  have hτw : AnalyticAt ℂ (fun ε => L.physicalHitTime ε i w) 0 := hτa.comp_of_eq hWLine rfl
  let K := fun ε : ℂ => (ε, L.physicalHitTime ε i w)
  have hK : AnalyticAt ℂ K 0 := analyticAt_id.prod hτw
  have hVa (b : Index) :
      AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i w) (L.physicalHitTime ε i w) b) 0 := by
    have hD : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R.lift.rayPoint p.1 i w · b) p.2) (K 0) := by
      rw [show K 0 = (0, 0) by simp [K, hτ0]]
      exact hCal.2.1.2.1 (hRay b)
    refine (hD.comp_of_eq hK rfl).congr ?_
    have hRV : AnalyticAt ℂ (fun x : ℂ × ℂ => R.lift.rayPoint x.1 i w x.2) (K 0) := by
      simpa [K, hτ0] using hRayVec
    filter_upwards [hK.continuousAt.eventually hRV.eventually_analyticAt] with ε hε
    have hL : AnalyticAt ℂ (fun t : ℂ => (ε, t)) (L.physicalHitTime ε i w) :=
      analyticAt_const.prod analyticAt_id
    exact ((ContinuousLinearMap.proj (R := ℂ) b).hasFDerivAt.comp_hasDerivAt _
      (hε.comp_of_eq hL rfl).differentiableAt.hasDerivAt).deriv
  have hAa (b : Index) : AnalyticAt ℂ (fun ε => A ε b) 0 := by
    have hM (a c : Index) :
        AnalyticAt ℂ (fun ε => R.lift.auxMetric ε (X ε w) a c) 0 := by
      have hbase : AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 a c) (0, X 0 w) :=
        by simpa only [X, hτ0] using hMA a c
      exact hbase.comp_of_eq (analyticAt_id.prod hXs) rfl
    unfold A metricPair dotProduct Matrix.mulVec
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ => (hVa a).fun_mul
      (Finset.analyticAt_fun_sum Finset.univ fun c _ => (hM a c).fun_mul analyticAt_const)
  have hLHS (ε : ℂ) :
      metricPair (R.lift.auxMetric ε (X ε w))
        (deriv (R.lift.rayPoint ε i w) (L.physicalHitTime ε i w)) (u ε) =
        ∑ b : Index, u ε b * A ε b := by
    simp only [A, metricPair, Matrix.mulVec_single_one]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.col_apply]
    ring
  have hRHS (ε : ℂ) : fderiv ℂ (fun y => g ε y (angle w)) (X ε w) (u ε) =
      ∑ b : Index, u ε b * G ε b := by
    have hExp : u ε = ∑ b : Index, (u ε b) • (Pi.single b (1 : ℂ) : MPt) := by
      funext a
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hExp, map_sum]
    exact Finset.sum_congr rfl fun b _ => by simp [G, smul_eq_mul]
  have hCG : (fun ε => k5Alpha (J (ε, w)) (fderiv ℂ (fun z => J (ε, z)) w v)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => fderiv ℂ (fun y => g ε y (angle w)) (X ε w) (u ε)) := by
    filter_upwards [hGinput.continuousAt.eventually (hSlice w hw).eventually_analyticAt,
      hWLine.continuousAt.eventually hXa.eventually_analyticAt,
      hWLine.continuousAt.eventually hJ.eventually_analyticAt] with ε hg hxe hje
    have hgLine : AnalyticAt ℂ (fun p : MPt × K5Dir => (ε, p.1, p.2)) (X ε w, angle w) :=
      analyticAt_const.prod analyticAt_id
    have hZLine : AnalyticAt ℂ (fun z : P9Pt => (ε, z)) w :=
      analyticAt_const.prod analyticAt_id
    exact hLegendre (g ε) (X ε) angle (fun z => J (ε, z)) w
      (hg.comp_of_eq hgLine rfl)
      (hxe.comp_of_eq hZLine rfl).differentiableAt (hAngle w).differentiableAt
      (hje.comp_of_eq hZLine rfl).differentiableAt (Eventually.of_forall fun _ => rfl) v
  have hAmG :
      jetTrunc N (fun ε => ∑ b : Index, u ε b * A ε b) =
        jetTrunc N (fun ε => ∑ b : Index, u ε b * G ε b) := by
    rw [hSum N Finset.univ (fun b ε => u ε b * A ε b) (fun b _ => (hUa b).fun_mul (hAa b)),
      hSum N Finset.univ (fun b ε => u ε b * G ε b) (fun b _ => (hUa b).fun_mul (hGa b))]
    apply Finset.sum_congr rfl
    intro b _
    rw [hMul N (hUa b) (hAa b), hMul N (hUa b) (hGa b)]
    rw [(hAt w hw).2 (Pi.single b 1)]
  have hCong := hCal.1.2.1
  have hREv : (fun ε => fderiv ℂ (fun y => g ε y (angle w)) (X ε w) (u ε)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => ∑ b : Index, u ε b * G ε b) := Eventually.of_forall hRHS
  calc
    _ = jetTrunc N (fun ε => ∑ b : Index, u ε b * A ε b) :=
      hCong N (Eventually.of_forall hLHS)
    _ = jetTrunc N (fun ε => ∑ b : Index, u ε b * G ε b) := hAmG
    _ = jetTrunc N (fun ε => k5Alpha (J (ε, w)) (fderiv ℂ (fun z => J (ε, z)) w v)) :=
      hCong N (hREv.symm.trans hCG.symm)
    _ = _ := hForm

end ProjectiveTwistorEinsteinGerms.Cards

end
