module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_actual_adjacent_vertex_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_finite_rehit_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_form_jet_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

private theorem adjacentInverseMoserSlotAtSky {k : ℕ}
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N))
    (p : GenerationParam k) (m : ℕ) (i : K5Chart) (z : P9Pt) (s : Fin 5)
    (f : ℂ × P9Pt → ℂ) (Y : ℂ → StoredRayTuple ℂ)
    (hDomain : HasCommonSkyBuffer (F.domain m p))
    (hFields : ∀ n a, ∀ v ∈ F.jointCore n a, v.1 ∈ F.nearby ∧ v.2 ∈ (F.domain n v.1).core a)
    (hReg : ∀ a, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 (F.domain m p)
      (fun _ => Y) a)
    (hRead : ∀ a x, x ∈ (F.domain m p).core a → F.X m p a x = jetTrunc m (fun ε => Y ε a x))
    (hExt : IsStoredJetExtension F B X) (hp : p ∈ storedJetComparisonBase F B)
    (hf : f = fun u : ℂ × P9Pt => Y u.1 (.moser i true s) u.2)
    (hz : CompactModelSky z) :
    AnalyticAt ℂ f (0, generationFlatToPhysical z) ∧
    ∀ᶠ y in 𝓝 (generationFlatToPhysical z),
      jetTrunc m (fun ε => f (ε,y)) =
        jetTrunc m (fun ε => B.Y p ε (.moser i true s) y) := by
  let a := StoredRayComponent.moser i true s
  let z₀ := generationFlatToPhysical z
  have hz₀ : z₀ ∈ StoredSkyCore a := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [z₀, generationFlatToPhysical, hz.1.2.2]
    · simp [z₀, generationFlatToPhysical, hz.1.2.1]
    · simp [z₀, generationFlatToPhysical, hz.1.1, hz.1.2.2]
    · simpa [z₀, generationFlatToPhysical] using hz.2.1
    · simpa [z₀, generationFlatToPhysical] using hz.2.2
  obtain ⟨V, hV, hCore, hContain, hMatch⟩ := hExt.1 m a
  have hCenter : (p,z₀) ∈ V := hCore ⟨hp,hz₀⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,parents⟩ := hDomain
  have hD₀ : z₀ ∈ (F.domain m p).core a := ((hFields m a) (p,z₀) (hContain hCenter).1).2
  have hSlice : ∀ᶠ w in 𝓝 z₀, (p,w) ∈ V :=
    (show ContinuousAt (fun w : P9Pt => (p,w)) z₀ from
      continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hV.mem_nhds hCenter)
  rw [hf]
  refine ⟨?_,?_⟩
  · exact ((hReg a) ((0 : GenerationParam 0), (0 : ℂ), z₀)
      ⟨mem_univ _, mem_closedBall_self le_rfl, (parents a).2.2.1 hD₀⟩).comp
      (f := fun u : ℂ × P9Pt => ((0 : GenerationParam 0), u)) (analyticAt_const.prod analyticAt_id)
  · filter_upwards [hSlice] with w hw
    have hmem := hContain hw
    exact (hRead a w (((hFields m a) (p,w) hmem.1).2)).symm.trans
      ((hMatch hw).symm.trans (hExt.2 m p hp a w hmem.2.2))

set_option maxHeartbeats 1000000 in
theorem S_9_7_selected_actual_adjacent_vertex_contact_v1_v1
    (hPhase : T_9_7_actual_finite_rehit_phase_v1)
    (hContact : T_9_7_contact_form_jet_congruence_v1)
    (hTrunc : T_6_jet_trunc_truncate)
    (hComp : T_6_jet_multivariate_comp_congruent)
    (hCal : T_5_ft14_step_jet_calculus_v1) :
    T_9_7_selected_actual_adjacent_vertex_contact_v1 := by
  intro k P a E F B X N p L L' A A' S S' Y Y' C D C' D' Z Z' c c'
    hFR hFull hExt hp hWit hWit' hActual hActual' hPhysical i z hz
  have hPhase₀ := hPhase P a E F N p L A S Y hFR hFull hp.1 hWit (by
    intro l x hx
    obtain ⟨hChart, hPoint, hTime0, _, hTime, hHit, hSlope, hScale, hNor,
      hNor0, hG, hM⟩ := hActual l x hx
    exact ⟨hChart, hPoint, hTime0, hTime, hHit, hSlope, hScale, hNor, hNor0, hG, hM⟩)
  have hPhase₁ := hPhase P a E F (N+1) p L' A' S' Y' hFR hFull hp.1 hWit' (by
    intro l x hx
    obtain ⟨hChart, hPoint, hTime0, _, hTime, hHit, hSlope, hScale, hNor,
      hNor0, hG, hM⟩ := hActual' l x hx
    exact ⟨hChart, hPoint, hTime0, hTime, hHit, hSlope, hScale, hNor, hNor0, hG, hM⟩)
  have hC (m : ℕ) : IsFiniteContactStage (E.stage m p) :=
    (hFR.1.1.1.2.2.2 p (hFull.1.2.2 hp.1)).1 m
  have hCore (m : ℕ) : z ∈ (E.stage m p).chart i := by
    obtain ⟨d, r, hd, hr, hTube⟩ := (hC m).1
    exact hTube i ⟨by simpa [hz.1.1] using hd, by simpa [hz.1.2.1] using hd,
      by simpa [hz.1.2.2] using hd, hz.2.1.trans_lt hr, hz.2.2.trans_lt hr⟩
  have hNear (m : ℕ) : ∀ᶠ y in 𝓝 z, y ∈ (E.stage m p).chart i := by
    have hOpen : IsOpen ((E.stage m p).chart i) := by
      rw [← ((hC m).2.2.1 i).1]
      exact ((hC m).2.1 i i).1
    exact hOpen.mem_nhds (hCore m)
  obtain ⟨_, _, _, _, _, _, _, hReg, _, _, hRead, _, _⟩ := hWit
  obtain ⟨_, _, _, _, _, _, _, hReg', _, _, hRead', _, _⟩ := hWit'
  let H := fun u : ℂ × P9Pt => L.chartToPhysical u.1 i u.2
  let H' := fun u : ℂ × P9Pt => L'.chartToPhysical u.1 i u.2
  let J := fun u : ℂ × P9Pt => (u.1,H u)
  let J' := fun u : ℂ × P9Pt => (u.1,H' u)
  let w₀ := generationFlatToPhysical z
  have hH₀ : H (0,z) = w₀ := (hActual i z (hCore N)).2.2.2.1
  have hH₀' : H' (0,z) = w₀ := (hActual' i z (hCore (N+1))).2.2.2.1
  have hHA : AnalyticAt ℂ H (0,z) := (hActual i z (hCore N)).2.2.2.2.2.1
  have hHA' : AnalyticAt ℂ H' (0,z) := (hActual' i z (hCore (N+1))).2.2.2.2.2.1
  have hEmbed : ContinuousAt (fun y : P9Pt => ((0 : ℂ), y)) z :=
    continuousAt_const.prodMk continuousAt_id
  have hJ := (analyticAt_fst.prod hHA).continuousAt.tendsto
  have hJ' := (analyticAt_fst.prod hHA').continuousAt.tendsto
  change Tendsto J _ (𝓝 (J (0,z))) at hJ
  change Tendsto J' _ (𝓝 (J' (0,z))) at hJ'
  rw [show J (0,z) = (0,w₀) from Prod.ext rfl hH₀] at hJ
  rw [show J' (0,z) = (0,w₀) from Prod.ext rfl hH₀'] at hJ'
  have hEqH₀ : ∀ᶠ y in 𝓝 z, H (0,y) = H' (0,y) := by
    filter_upwards [hNear N, hNear (N+1)] with y hy hy'
    exact ((hActual i y hy).2.2.2.1).trans ((hActual' i y hy').2.2.2.1).symm
  have cut (f : ℂ → ℂ) := hTrunc N (N + 1) (Nat.le_succ N) f
  have hContactPoint (s : Fin 5) : ∀ᶠ y in 𝓝 z,
      jetTrunc N (fun ε => Z i ε y s) = jetTrunc N (fun ε => Z' i ε y s) := by
    let f := fun u : ℂ × P9Pt => Y u.1 (.moser i true s) u.2
    let f' := fun u : ℂ × P9Pt => Y' u.1 (.moser i true s) u.2
    obtain ⟨hf, hJet⟩ := adjacentInverseMoserSlotAtSky F B X p N i z s f Y
      (hFull.2.2 N p hp.1).1 (fun n a => (hFull.2.1 n a).2.2) hReg hRead hExt hp rfl hz
    obtain ⟨hf', hJet'⟩ := adjacentInverseMoserSlotAtSky F B X p (N+1) i z s f' Y'
      (hFull.2.2 (N+1) p hp.1).1 (fun n a => (hFull.2.1 n a).2.2) hReg' hRead' hExt hp rfl hz
    have hJetEq : ∀ᶠ y in 𝓝 w₀,
        jetTrunc N (fun ε => f (ε,y)) = jetTrunc N (fun ε => f' (ε,y)) := by
      filter_upwards [hJet,hJet'] with y h₀ h₁
      exact h₀.trans ((cut _).symm.trans ((congrArg (restriction N) h₁.symm).trans (cut _)))
    have hMoveJet : ∀ᶠ y in 𝓝 z, ∀ᶠ w in 𝓝 (H (0,y)),
        jetTrunc N (fun ε => f (ε,w)) = jetTrunc N (fun ε => f' (ε,w)) :=
      hEmbed.tendsto.eventually (hJ.eventually (continuous_snd.continuousAt.tendsto.eventually
        hJetEq.eventually_nhds))
    filter_upwards [hEmbed.tendsto.eventually hHA.eventually_analyticAt,
      hEmbed.tendsto.eventually hHA'.eventually_analyticAt,
      hEmbed.tendsto.eventually (hJ.eventually hf.eventually_analyticAt),
      hEmbed.tendsto.eventually (hJ'.eventually hf'.eventually_analyticAt),
      hMoveJet, hPhysical i z hz, hEqH₀] with y hHy hHy' hfy hfy' hField hPts hZero
    exact hComp (Fin 5) N f f' (fun ε => H (ε,y)) (fun ε => H' (ε,y))
      (hHy.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)) (hHy'.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const))
      hfy (by rw [hZero]; exact hfy') hField hPts
  have hZE : ∀ᶠ y in 𝓝 z, jetTruncVec N (fun ε => Z i ε y) = jetTruncVec N (fun ε => Z' i ε y) :=
    (eventually_all.mpr hContactPoint).mono fun _ e => funext e
  filter_upwards [hZE.eventually_nhds,hZE,hNear N,hNear (N+1)] with y hGerm hPt hy hy'
  have hZ₀ := hPhase₀ i y hy
  have hZ₁ := hPhase₁ i y hy'
  have hLaw (v : P9Pt) : jetTrunc N (fun ε => k5Alpha (Z' i ε y) (fderiv ℂ (Z' i ε) y v)) =
      jetTrunc N (fun ε => c' i ε y) * algebraMap ℂ (JetAlgebra N) (k5Alpha y v) := by
    have h := congrArg (restriction N) (hZ₁.2.2.2.2.2.1 v)
    rw [map_mul] at h
    have hConst (a : ℂ) :
        (restriction N) (algebraMap ℂ (JetAlgebra (N+1)) a) = algebraMap ℂ (JetAlgebra N) a :=
      (restriction N).commutes a
    refine (cut _).symm.trans (h.trans ?_)
    rw [hConst]
    exact congrArg (· * algebraMap ℂ (JetAlgebra N) (k5Alpha y v)) (cut _)
  have hc := (hContact N (Z i) (Z' i) y hZ₀.1 hZ₁.1 hGerm).2 _ _ hZ₀.2.2.2.2.2.1 hLaw
  refine ⟨hPt,hc,?_⟩
  intro q _ hq
  let Φ := fun ε => f1ContactSymplect (Z i ε) (c i ε) q
  let Φ' := fun ε => f1ContactSymplect (Z' i ε) (c' i ε) q
  have cA : AnalyticAt ℂ (fun ε => c i ε y) 0 :=
    hZ₀.2.2.1.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)
  have cA' : AnalyticAt ℂ (fun ε => c' i ε y) 0 :=
    hZ₁.2.2.1.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)
  have hc₀ : c i 0 y = 1 := hZ₀.2.2.2.1
  have c₀ : c i 0 y ≠ 0 := hc₀.symm ▸ one_ne_zero
  have hc₁ : c' i 0 y = 1 := hZ₁.2.2.2.1
  have c₁ : c' i 0 y ≠ 0 := hc₁.symm ▸ one_ne_zero
  let t := fun ε => (c i ε y)⁻¹ * q.2 0
  let t' := fun ε => (c' i ε y)⁻¹ * q.2 0
  have ht : AnalyticAt ℂ t 0 := (cA.inv c₀).mul analyticAt_const
  have ht' : AnalyticAt ℂ t' 0 := (cA'.inv c₁).mul analyticAt_const
  have hMul := hCal.1.2.2.2.2.2.2.1
  have hInv := hCal.1.2.2.2.2.2.2.2.2.2.2.1
  have hI : jetTrunc N (fun ε => (c i ε y)⁻¹) =
      jetTrunc N (fun ε => (c' i ε y)⁻¹) := by
    let a := jetTrunc N (fun ε => c i ε y)
    let b := jetTrunc N (fun ε => (c i ε y)⁻¹)
    let b' := jetTrunc N (fun ε => (c' i ε y)⁻¹)
    have hLeft : b * a = 1 := (hInv N cA c₀).1
    have hRight : b' * a = 1 := by
      change b' * jetTrunc N (fun ε => c i ε y) = 1
      rw [hc]
      exact (hInv N cA' c₁).1
    calc
      b = b * 1 := (mul_one b).symm
      _ = b * (a * b') := by rw [mul_comm a b', hRight]
      _ = (b * a) * b' := (mul_assoc _ _ _).symm
      _ = b' := by rw [hLeft, one_mul]
  have htEq : jetTrunc N t = jetTrunc N t' :=
    (hMul N (cA.inv c₀) analyticAt_const).trans
      ((congrArg (· * jetTrunc N (fun _ => q.2 0)) hI).trans
        (hMul N (cA'.inv c₁) analyticAt_const).symm)
  have hZ (b : Fin 5) :
      AnalyticAt ℂ (fun ε => Z i ε y b) 0 ∧ AnalyticAt ℂ (fun ε => Z' i ε y b) 0 := by
    let pr : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj b
    exact ⟨(pr.analyticAt _).comp (hZ₀.1.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)),
      (pr.analyticAt _).comp (hZ₁.1.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const))⟩
  have hProduct (b : Fin 5) :
      jetTrunc N (fun ε => t ε * Z i ε y b) = jetTrunc N (fun ε => t' ε * Z' i ε y b) :=
    (hMul N ht (hZ b).1).trans ((congrArg₂ (· * ·) htEq (congrFun hPt b)).trans
      (hMul N ht' (hZ b).2).symm)
  have hCases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  refine ⟨?_,?_⟩
  · intro b
    rcases hCases b with rfl | rfl | rfl
    · simpa only [f1ContactSymplect, hq, f1ContactToPhase, Matrix.cons_val_zero, jetTruncVec] using congrFun hPt 0
    · simpa only [f1ContactSymplect, hq, f1ContactToPhase, Matrix.cons_val_one, Matrix.cons_val_zero, jetTruncVec] using congrFun hPt 1
    · simpa only [f1ContactSymplect, hq, f1ContactToPhase, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, jetTruncVec] using congrFun hPt 4
  · intro b
    rcases hCases b with rfl | rfl | rfl
    · simpa only [f1ContactSymplect, hq, f1ContactToPhase, t, t', Matrix.cons_val_zero] using htEq
    · simpa only [f1ContactSymplect, hq, f1ContactToPhase, t, t', Matrix.cons_val_one, Matrix.cons_val_zero] using hProduct 2
    · simpa only [f1ContactSymplect, hq, f1ContactToPhase, t, t', Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hProduct 3

end ProjectiveTwistorEinsteinGerms.Cards

end
