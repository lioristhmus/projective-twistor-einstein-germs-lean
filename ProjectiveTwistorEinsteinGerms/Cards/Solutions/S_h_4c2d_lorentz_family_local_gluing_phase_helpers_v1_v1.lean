module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_gluing_phase_helpers_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix
/-! ### Section 1: Local Phase, Conic-Tube, and Family Helpers -/
private lemma s34p_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)
private lemma s34p_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s34p_conjVec_invol p.1) (star_star p.2)
private lemma s34p_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_star.comp continuous_snd)
private lemma s34p_conjPhase_cont :
    Continuous (fun q : F1PhasePt => (conjVec q.1, conjVec q.2)) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_snd))
private lemma s34p_f1ConjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) :
    IsOpen (f1ConjPhaseSet U) := hU.preimage s34p_conjPhase_cont
private lemma s34p_f1ConjPhaseSet_conic {U : Set F1PhasePt} (hUc : f1IsConic U) :
    f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  have h1 := hUc (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)
  have h2 : conjVec (c • q.2) = star c • conjVec q.2 := funext fun i => by simp [conjVec]
  change (conjVec q.1, conjVec (c • q.2)) ∈ U; rwa [h2]
private lemma s34p_f1ConjPhaseSet_sector {U : Set F1PhasePt} (hUs : U ⊆ f1ConicSector) :
    f1ConjPhaseSet U ⊆ f1ConicSector := fun _ hq => star_ne_zero.mp (hUs hq)

private lemma s34p_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34p_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34p_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
        simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
        simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]

private lemma s34p_h2ConicTube_eq_lift (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s34p_p9ToH2_dist]

private lemma s34p_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34p_contactToPhase_scale (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, mul_assoc])

private lemma s34p_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s34p_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s34p_contactSymplect_hom (φ : P9Pt → P9Pt) (cF : P9Pt → ℂ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1ContactSymplect φ cF (q.1, c • q.2) = ((f1ContactSymplect φ cF q).1, c • (f1ContactSymplect φ cF q).2) := by
  dsimp only [f1ContactSymplect]
  rw [s34p_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34p_contactToPhase_scale]

private lemma s34p_opCompPhaseMap_hom {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, c • q.2) =
      ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  dsimp only [opCompPhaseMap]
  rw [s34p_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul, mul_left_comm, s34p_contactToPhase_scale]

private lemma s34p_conjPhaseMap_hom {Φ : F1PhasePt → F1PhasePt}
    (hHom : ∀ q, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (r : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    let s := Φ (conjVec r.1, conjVec (c • r.2))
    (conjVec s.1, conjVec s.2) =
      ((conjVec (Φ (conjVec r.1, conjVec r.2)).1), c • conjVec (Φ (conjVec r.1, conjVec r.2)).2) := by
  have h1 : conjVec (c • r.2) = star c • conjVec r.2 := funext fun i => by simp [conjVec]
  have h2 := hHom (conjVec r.1, conjVec r.2) (star c) (star_ne_zero.mpr hc)
  dsimp only at h2 ⊢; rw [h1, h2]
  exact Prod.ext rfl (funext fun i => by simp [conjVec])

private lemma s34p_contactSymplect_conj {ι : Type} (O_s : IndependentOperatorTuple ι) (a₁ a₂ : ι) (q : F1PhasePt) :
    f1ContactSymplect ((conjOpTuple O_s).phiY a₁ a₂) ((conjOpTuple O_s).cY a₁ a₂) q =
      (conjVec (f1ContactSymplect (O_s.phiY a₁ a₂) (O_s.cY a₁ a₂) (conjVec q.1, conjVec q.2)).1,
       conjVec (f1ContactSymplect (O_s.phiY a₁ a₂) (O_s.cY a₁ a₂) (conjVec q.1, conjVec q.2)).2) := by
  have hPC : f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
    funext l; fin_cases l <;> simp [f1PhaseToContact, conjVec]
  dsimp only [f1ContactSymplect, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine]
  rw [hPC]
  refine Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, conjVec])
    (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactToPhase, conjVec, star_mul']

private lemma s34p_contactToPhase_cont :
    Continuous (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 0) from (continuous_apply 0).comp continuous_fst
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 1) from (continuous_apply 1).comp continuous_fst
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 4) from (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · exact show Continuous (fun x : P9Pt × ℂ => x.2) from continuous_snd
    · exact show Continuous (fun x : P9Pt × ℂ => x.2 * x.1 2) from continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact show Continuous (fun x : P9Pt × ℂ => x.2 * x.1 3) from continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma s34p_phaseToContact_contOn :
    ContinuousOn f1PhaseToContact f1ConicSector := fun q hq =>
  continuousWithinAt_pi.mpr fun i => by
    fin_cases i
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.1 0) f1ConicSector q from
        ((continuous_apply 0).comp continuous_fst).continuousWithinAt
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.1 1) f1ConicSector q from
        ((continuous_apply 1).comp continuous_fst).continuousWithinAt
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.2 1 / z.2 0) f1ConicSector q from
        (((continuous_apply 1).comp continuous_snd).continuousWithinAt).div
          (((continuous_apply 0).comp continuous_snd).continuousWithinAt) hq
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.2 2 / z.2 0) f1ConicSector q from
        (((continuous_apply 2).comp continuous_snd).continuousWithinAt).div
          (((continuous_apply 0).comp continuous_snd).continuousWithinAt) hq
    · exact show ContinuousWithinAt (fun z : F1PhasePt => z.1 2) f1ConicSector q from
        ((continuous_apply 2).comp continuous_fst).continuousWithinAt

private lemma s34p_an_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {U : Set E} {f : E → Fin k → ℂ} (hf : ∀ i : Fin k, AnalyticOnNhd ℂ (fun x => f x i) U) :
    AnalyticOnNhd ℂ f U := by
  have hEq : f = fun x => ∑ i : Fin k, f x i • Pi.single i (1 : ℂ) := funext fun x => funext fun j => by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hEq]
  exact fun x hx => Finset.analyticAt_fun_sum Finset.univ fun i _ => (hf i x hx).smul analyticAt_const

private lemma s34p_an_apply {k : ℕ} (i : Fin k) :
    AnalyticOnNhd ℂ (fun v : Fin k → ℂ => v i) Set.univ :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticAt _

private lemma s34p_contactToPhase1_an :
    AnalyticOnNhd ℂ (fun y : P9Pt => f1ContactToPhase y 1) Set.univ := by
  have h1 : AnalyticOnNhd ℂ (fun y : P9Pt => (f1ContactToPhase y 1).1) Set.univ :=
    s34p_an_pi fun i => by
      fin_cases i
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => y 0) Set.univ from s34p_an_apply 0
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => y 1) Set.univ from s34p_an_apply 1
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => y 4) Set.univ from s34p_an_apply 4
  have h2 : AnalyticOnNhd ℂ (fun y : P9Pt => (f1ContactToPhase y 1).2) Set.univ :=
    s34p_an_pi fun i => by
      fin_cases i
      · exact show AnalyticOnNhd ℂ (fun _ : P9Pt => (1 : ℂ)) Set.univ from fun _ _ => analyticAt_const
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => 1 * y 2) Set.univ from fun x _ => analyticAt_const.mul (s34p_an_apply 2 x trivial)
      · exact show AnalyticOnNhd ℂ (fun y : P9Pt => 1 * y 3) Set.univ from fun x _ => analyticAt_const.mul (s34p_an_apply 3 x trivial)
  exact fun y hy => (h1 y hy).prod (h2 y hy)

private lemma s34p_phaseToContact_an : AnalyticOnNhd ℂ f1PhaseToContact f1ConicSector :=
  s34p_an_pi fun i q hq => by
    fin_cases i
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.1 0) q from (s34p_an_apply 0 q.1 trivial).comp analyticAt_fst
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.1 1) q from (s34p_an_apply 1 q.1 trivial).comp analyticAt_fst
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.2 1 / z.2 0) q from
        ((s34p_an_apply 1 q.2 trivial).comp analyticAt_snd).div ((s34p_an_apply 0 q.2 trivial).comp analyticAt_snd) hq
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.2 2 / z.2 0) q from
        ((s34p_an_apply 2 q.2 trivial).comp analyticAt_snd).div ((s34p_an_apply 0 q.2 trivial).comp analyticAt_snd) hq
    · exact show AnalyticAt ℂ (fun z : F1PhasePt => z.1 2) q from (s34p_an_apply 2 q.1 trivial).comp analyticAt_fst

private lemma s34p_h2ConicTube_open (y0 : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y0) r) := by
  rw [s34p_h2ConicTube_eq_lift, isOpen_iff_mem_nhds]
  intro q ⟨hqS, hqB⟩
  have hOpenS : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  exact Filter.inter_mem (hOpenS.mem_nhds hqS)
    (((s34p_phaseToContact_contOn q hqS).continuousAt (hOpenS.mem_nhds hqS)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hqB))

private lemma s34p_h2ConicTube_conic (y0 : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y0) r) := by
  rw [s34p_h2ConicTube_eq_lift]; intro q ⟨hqS, hqB⟩ c hc
  exact ⟨mul_ne_zero hc hqS, by rwa [s34p_phaseToContact_smul q hc]⟩

private lemma s34p_h2ConicTube_sub_sector (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r ⊆ f1ConicSector := by
  rw [s34p_h2ConicTube_eq_lift]; exact fun _ h => h.1

private lemma s34p_h2ConicTube_mem {y0 : P9Pt} {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ≠ 0) :
    f1ContactToPhase y0 t ∈ h2ConicTube (p9ToH2Pt y0) r := by
  rw [s34p_h2ConicTube_eq_lift]
  exact ⟨ht, by rw [s34p_phaseToContact_contactToPhase y0 ht]; exact Metric.mem_ball_self hr⟩

private lemma s34p_h2ConicTube_mono {y0 : P9Pt} {r1 r2 : ℝ} (h : r1 ≤ r2) :
    h2ConicTube (p9ToH2Pt y0) r1 ⊆ h2ConicTube (p9ToH2Pt y0) r2 := by
  rw [s34p_h2ConicTube_eq_lift, s34p_h2ConicTube_eq_lift]
  exact fun _ ⟨h1, h2⟩ => ⟨h1, Metric.ball_subset_ball h h2⟩

private lemma s34p_conic_tube_sub {S : Set F1PhasePt} {y0 : P9Pt}
    (hSo : IsOpen S) (hSc : f1IsConic S) (hMem : f1ContactToPhase y0 1 ∈ S) :
    ∃ r : ℝ, 0 < r ∧ h2ConicTube (p9ToH2Pt y0) r ⊆ S := by
  have hCont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    s34p_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp ((hSo.preimage hCont).mem_nhds hMem)
  refine ⟨r, hr, fun q hq => ?_⟩
  rw [s34p_h2ConicTube_eq_lift] at hq
  have h2 := hSc _ (hBall hq.2) (q.2 0) hq.1
  rwa [s34p_tube_eq hq.1] at h2

private lemma s34p_conic_tube_mapsTo {E : Type} [TopologicalSpace E]
    {Ω₀ : Set E} {p₀ : E} {U₀ T : Set F1PhasePt} {y0 : P9Pt}
    {Ψ : E × F1PhasePt → F1PhasePt}
    (hΩo : IsOpen Ω₀) (hp₀ : p₀ ∈ Ω₀)
    (hU₀o : IsOpen U₀) (hU₀c : f1IsConic U₀) (hy0 : f1ContactToPhase y0 1 ∈ U₀)
    (hTo : IsOpen T) (hTc : f1IsConic T)
    (hCont : ContinuousOn Ψ (Ω₀ ×ˢ U₀))
    (hHom : ∀ p ∈ Ω₀, ∀ q ∈ U₀, ∀ c : ℂ, c ≠ 0 → Ψ (p, (q.1, c • q.2)) = ((Ψ (p, q)).1, c • (Ψ (p, q)).2))
    (hAt : Ψ (p₀, f1ContactToPhase y0 1) ∈ T) :
    ∃ (Ω' : Set E) (r : ℝ), IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω₀ ∧ 0 < r ∧
      h2ConicTube (p9ToH2Pt y0) r ⊆ U₀ ∧
      ∀ p ∈ Ω', Set.MapsTo (fun q => Ψ (p, q)) (h2ConicTube (p9ToH2Pt y0) r) T := by
  obtain ⟨r0, hr0, hSub0⟩ := s34p_conic_tube_sub hU₀o hU₀c hy0
  have hOpen1 : IsOpen ((Ω₀ ×ˢ U₀) ∩ Ψ ⁻¹' T) := hCont.isOpen_inter_preimage (hΩo.prod hU₀o) hTo
  have hMapC : Continuous (fun x : E × P9Pt => (x.1, f1ContactToPhase x.2 1)) :=
    continuous_fst.prodMk (s34p_contactToPhase_cont.comp (continuous_snd.prodMk continuous_const))
  have hOpen2 : IsOpen ((fun x : E × P9Pt => (x.1, f1ContactToPhase x.2 1)) ⁻¹' ((Ω₀ ×ˢ U₀) ∩ Ψ ⁻¹' T)) :=
    hOpen1.preimage hMapC
  obtain ⟨Ω₁, V_y, hΩ₁o, hVyo, hp₀_Ω₁, hy0_Vy, hProdSub⟩ :=
    isOpen_prod_iff.mp hOpen2 p₀ y0 ⟨⟨hp₀, hy0⟩, hAt⟩
  obtain ⟨r1, hr1, hBall1⟩ := Metric.isOpen_iff.mp hVyo y0 hy0_Vy
  refine ⟨Ω₀ ∩ Ω₁, min r0 r1, hΩo.inter hΩ₁o, ⟨hp₀, hp₀_Ω₁⟩, Set.inter_subset_left, lt_min hr0 hr1,
    (s34p_h2ConicTube_mono (min_le_left r0 r1)).trans hSub0, fun p ⟨hpΩ, hp1⟩ q hq => ?_⟩
  rw [s34p_h2ConicTube_eq_lift] at hq
  have hMem : (p, f1PhaseToContact q) ∈ Ω₁ ×ˢ V_y :=
    ⟨hp1, hBall1 (Metric.ball_subset_ball (min_le_right r0 r1) hq.2)⟩
  have hProd := hProdSub hMem
  have hScaled := hTc _ hProd.2 (q.2 0) hq.1
  have hH := hHom p hpΩ (f1ContactToPhase (f1PhaseToContact q) 1) hProd.1.2 (q.2 0) hq.1
  have hEq : ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
    s34p_tube_eq hq.1
  rw [hEq] at hH
  dsimp only; rw [hH]; exact hScaled

private lemma s34p_unit_scale {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) 1 = (q.1, (q.2 0)⁻¹ • q.2) := by
  have h1 := congrArg (fun z : F1PhasePt => (z.1, (q.2 0)⁻¹ • z.2)) (s34p_tube_eq hq)
  dsimp only at h1
  rw [smul_smul, inv_mul_cancel₀ hq, one_smul] at h1
  exact h1

private lemma s34p_opToCal_conj {ι : Type} (O : IndependentOperatorTuple ι) :
    opToCalibratedAffine (conjOpTuple O) = conjCalibratedAffineTuple (opToCalibratedAffine O) := rfl

private lemma s34p_const_familyIsAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma s34p_eq_smul_of_phaseToContact_eq {r₁ r₂ : F1PhasePt}
    (hr₁ : r₁ ∈ f1ConicSector) (hr₂ : r₂ ∈ f1ConicSector)
    (hEq : f1PhaseToContact r₁ = f1PhaseToContact r₂) :
    ∃ c : ℂ, c ≠ 0 ∧ r₁ = (r₂.1, c • r₂.2) := by
  refine ⟨r₁.2 0 / r₂.2 0, div_ne_zero hr₁ hr₂, ?_⟩
  have h1 := s34p_tube_eq hr₁; have h2 := s34p_tube_eq hr₂; rw [hEq] at h1
  have h1' := congrArg Prod.fst h1; dsimp only at h1'
  have h2' := congrArg Prod.fst h2; dsimp only at h2'
  have hFst : r₁.1 = r₂.1 := h1'.symm.trans h2'
  refine Prod.ext hFst (funext fun i => ?_)
  have hi1 := congrFun (congrArg Prod.snd h1) i; have hi2 := congrFun (congrArg Prod.snd h2) i
  dsimp only [Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
  rw [← hi1, ← hi2, ← mul_assoc, div_mul_cancel₀ _ hr₂]

private lemma s34p_sheafLocal_mono {D_src D_tgt D_src' D_tgt' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (h1 : D_src' ⊆ D_src) (h2 : D_tgt' ⊆ D_tgt) :
    f1IsSheafLocalOpMap D_src' D_tgt' φ Φ :=
  fun Vs Vt hSo hSc hVs hTo hTc hVt hMap => hS Vs Vt hSo hSc (hVs.trans h1) hTo hTc (hVt.trans h2) hMap

private lemma s34p_contactForm_single0 (y : P9Pt) : p81ContactForm y (Pi.single 0 (1 : ℂ)) = 1 := by
  simp [p81ContactForm]

private lemma s34p_darboux_eq_of_contact_eq {y₁₀ : P9Pt} {r : ℝ}
    {Φ_L Φ_R : F1PhasePt → F1PhasePt}
    (hSecL : ∀ y ∈ Metric.ball y₁₀ r, Φ_L (f1ContactToPhase y 1) ∈ f1ConicSector)
    (hSecR : ∀ y ∈ Metric.ball y₁₀ r, Φ_R (f1ContactToPhase y 1) ∈ f1ConicSector)
    (hgEq : ∀ y ∈ Metric.ball y₁₀ r, f1PhaseToContact (Φ_L (f1ContactToPhase y 1)) = f1PhaseToContact (Φ_R (f1ContactToPhase y 1)))
    (hLocL : ∀ q ∈ h2ConicTube (p9ToH2Pt y₁₀) r,
      ∃ (rL : ℝ) (ΦL_c : P9Pt → P9Pt) (cL : P9Pt → ℂ), 0 < rL ∧
        (∀ v : P9Pt, p81ContactForm (ΦL_c (f1PhaseToContact q)) (fderiv ℂ ΦL_c (f1PhaseToContact q) v) =
          cL (f1PhaseToContact q) * p81ContactForm (f1PhaseToContact q) v) ∧
        ∀ z ∈ h2ConicTube (p9ToH2Pt (f1PhaseToContact q)) rL, Φ_L z = f1ContactSymplect ΦL_c cL z)
    (hLocR : ∀ q ∈ h2ConicTube (p9ToH2Pt y₁₀) r,
      ∃ (rR : ℝ) (ΦR_c : P9Pt → P9Pt) (cR : P9Pt → ℂ), 0 < rR ∧
        (∀ v : P9Pt, p81ContactForm (ΦR_c (f1PhaseToContact q)) (fderiv ℂ ΦR_c (f1PhaseToContact q) v) =
          cR (f1PhaseToContact q) * p81ContactForm (f1PhaseToContact q) v) ∧
        ∀ z ∈ h2ConicTube (p9ToH2Pt (f1PhaseToContact q)) rR, Φ_R z = f1ContactSymplect ΦR_c cR z) :
    ∀ q ∈ h2ConicTube (p9ToH2Pt y₁₀) r, Φ_L q = Φ_R q := by
  intro q hq
  let y' := f1PhaseToContact q
  have hq_lift : q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ Metric.ball y₁₀ r := by
    rwa [s34p_h2ConicTube_eq_lift] at hq
  obtain ⟨rL, ΦL_c, cL, hrL, hFormL, hEqL⟩ := hLocL q hq
  obtain ⟨rR, ΦR_c, cR, hrR, hFormR, hEqR⟩ := hLocR q hq
  have hEv_c : ΦL_c =ᶠ[𝓝 y'] ΦR_c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq_lift.2,
      Metric.ball_mem_nhds y' hrL, Metric.ball_mem_nhds y' hrR] with y hyB hyL hyR
    have hqL : f1ContactToPhase y 1 ∈ h2ConicTube (p9ToH2Pt y') rL := by
      rw [s34p_h2ConicTube_eq_lift]; exact ⟨one_ne_zero, by rwa [s34p_phaseToContact_contactToPhase _ one_ne_zero]⟩
    have hqR : f1ContactToPhase y 1 ∈ h2ConicTube (p9ToH2Pt y') rR := by
      rw [s34p_h2ConicTube_eq_lift]; exact ⟨one_ne_zero, by rwa [s34p_phaseToContact_contactToPhase _ one_ne_zero]⟩
    have h1 : f1PhaseToContact (Φ_L (f1ContactToPhase y 1)) = ΦL_c y := by
      have hneL : (cL y)⁻¹ * (f1ContactToPhase y 1).2 0 ≠ 0 := by
        have h := hSecL y hyB; rw [hEqL _ hqL] at h; dsimp only [f1ContactSymplect] at h
        rwa [s34p_phaseToContact_contactToPhase _ one_ne_zero] at h
      rw [hEqL _ hqL]; dsimp only [f1ContactSymplect]
      rw [s34p_phaseToContact_contactToPhase _ one_ne_zero, s34p_phaseToContact_contactToPhase _ hneL]
    have h2 : f1PhaseToContact (Φ_R (f1ContactToPhase y 1)) = ΦR_c y := by
      have hneR : (cR y)⁻¹ * (f1ContactToPhase y 1).2 0 ≠ 0 := by
        have h := hSecR y hyB; rw [hEqR _ hqR] at h; dsimp only [f1ContactSymplect] at h
        rwa [s34p_phaseToContact_contactToPhase _ one_ne_zero] at h
      rw [hEqR _ hqR]; dsimp only [f1ContactSymplect]
      rw [s34p_phaseToContact_contactToPhase _ one_ne_zero, s34p_phaseToContact_contactToPhase _ hneR]
    rw [← h1, ← h2]; exact hgEq y hyB
  have hVal_y' : ΦL_c y' = ΦR_c y' := hEv_c.self_of_nhds
  have hDer_y' : fderiv ℂ ΦL_c y' = fderiv ℂ ΦR_c y' := hEv_c.fderiv_eq
  have hcEq : cL y' = cR y' := by
    have h1 := hFormL (Pi.single 0 (1 : ℂ)); have h2 := hFormR (Pi.single 0 (1 : ℂ))
    rw [s34p_contactForm_single0, mul_one] at h1 h2
    rw [← h1, hVal_y', hDer_y', h2]
  have hq_inL : q ∈ h2ConicTube (p9ToH2Pt y') rL := by
    rw [s34p_h2ConicTube_eq_lift]; exact ⟨hq_lift.1, Metric.mem_ball_self hrL⟩
  have hq_inR : q ∈ h2ConicTube (p9ToH2Pt y') rR := by
    rw [s34p_h2ConicTube_eq_lift]; exact ⟨hq_lift.1, Metric.mem_ball_self hrR⟩
  rw [hEqL q hq_inL, hEqR q hq_inR]
  dsimp only [f1ContactSymplect, y']; rw [hVal_y', hcEq]

private lemma s34p_phase_eq_of_cocycle
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    {ι : Type} {n₁ n₂ : ℕ} {Lam : ℂ}
    {O_p Obar_p : IndependentOperatorTuple ι}
    {R1_p Rbar1_p : IndependentOperatorTuple (Fin n₁)}
    {R2_p Rbar2_p : IndependentOperatorTuple (Fin n₂)}
    {J_rev1_p : CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_rev2_p : CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {JOp1_p JOp2_p : F1ZSym → F1ZSym}
    {a₁ a₂ b₁ b₂ : ι} {i₁ j₁ : Fin n₁} {i₂ j₂ : Fin n₂}
    {y₁₀ yp : P9Pt} {r : ℝ}
    {V_1 V_2 V_3 V2_src : Set F1PhasePt}
    {W₁ W₂ : Set P9Pt}
    (hOp1 : IsIndependentOperatorObjectV2 Lam O_p)
    (hOpBar : IsIndependentOperatorObjectV2 Lam Obar_p)
    (hV1_o : IsOpen V_1) (hV1_c : f1IsConic V_1) (hV1_sec : V_1 ⊆ f1ConicSector)
    (hV2_o : IsOpen V_2) (hV2_c : f1IsConic V_2) (hV2_sec : V_2 ⊆ f1ConicSector)
    (hV3_o : IsOpen V_3) (hV3_c : f1IsConic V_3) (hV3_sec : V_3 ⊆ f1ConicSector)
    (hV2s_o : IsOpen V2_src) (hV2s_c : f1IsConic V2_src) (hV2s_sec : V2_src ⊆ f1ConicSector)
    (hDt1_sub : h2ConicTube (p9ToH2Pt y₁₀) r ⊆ opCompDtgt Rbar1_p R1_p J_rev1_p i₁ j₁)
    (hOOp1_sub : h2ConicTube (p9ToH2Pt y₁₀) r ⊆ O_p.OOp b₁ b₂)
    (hV1_U1 : V_1 ⊆ Rbar1_p.UOp i₁) (hV1_Oa : V_1 ⊆ Obar_p.OOp a₁ a₂)
    (hV2_Ua : V_2 ⊆ Obar_p.UOp a₂) (hV2s_U2 : V2_src ⊆ Rbar2_p.UOp i₂)
    (hV3_Ub2 : V_3 ⊆ O_p.UOp b₂)
    (hV3_Dt2 : V_3 ⊆ opCompDtgt Rbar2_p R2_p J_rev2_p i₂ j₂)
    (hMap_b : Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (h2ConicTube (p9ToH2Pt y₁₀) r) V_3)
    (hMap_J1 : Set.MapsTo (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁) (h2ConicTube (p9ToH2Pt y₁₀) r) V_1)
    (hMap_a : Set.MapsTo (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)) V_1 V_2)
    (hMap_J2 : Set.MapsTo (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂) V_3 V2_src)
    (hΦa_cont : ContinuousOn (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)) V_1)
    (hΦJ2_cont : ContinuousOn (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂) V_3)
    (hΦb_cont : ContinuousOn (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (h2ConicTube (p9ToH2Pt y₁₀) r))
    (hSL_J1 : f1IsSheafLocalOpMap (Rbar1_p.UOp i₁) (opCompDtgt Rbar1_p R1_p J_rev1_p i₁ j₁)
      JOp1_p (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁))
    (hSL_J2 : f1IsSheafLocalOpMap (Rbar2_p.UOp i₂) (opCompDtgt Rbar2_p R2_p J_rev2_p i₂ j₂)
      JOp2_p (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂))
    (hW1_o : IsOpen W₁) (hW2_o : IsOpen W₂)
    (hyp_ball : yp ∈ Metric.ball y₁₀ r)
    (hyp_W1 : yp ∈ W₁) (hyp_W2 : O_p.phiY b₁ b₂ yp ∈ W₂)
    (hCoc_p : ∀ y₁' : P9Pt, y₁' ∈ W₁ → y₁' ∈ O_p.OY b₁ b₂ → O_p.phiY b₁ b₂ y₁' ∈ W₂ →
      y₁' ∈ J_rev1_p.Vtgt j₁ → O_p.phiY b₁ b₂ y₁' ∈ J_rev2_p.Vtgt j₂ →
      AtlasInChart Rbar1_p.OY (J_rev1_p.fInv (j₁, y₁')) i₁ →
      AtlasInChart Rbar2_p.OY (J_rev2_p.fInv (j₂, O_p.phiY b₁ b₂ y₁')) i₂ →
      Obar_p.phiY a₁ a₂ (atlasCoord Rbar1_p.phiY (J_rev1_p.fInv (j₁, y₁')) i₁) =
        atlasCoord Rbar2_p.phiY (J_rev2_p.fInv (j₂, O_p.phiY b₁ b₂ y₁')) i₂) :
    ∀ q ∈ h2ConicTube (p9ToH2Pt y₁₀) r,
      f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂) (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁ q) =
        opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q) := by
  let U_loc := h2ConicTube (p9ToH2Pt y₁₀) r
  have hUloc_o : IsOpen U_loc := s34p_h2ConicTube_open y₁₀ r
  have hUloc_c : f1IsConic U_loc := s34p_h2ConicTube_conic y₁₀ r
  have hUloc_sec : U_loc ⊆ f1ConicSector := s34p_h2ConicTube_sub_sector y₁₀ r
  let Φ_L : F1PhasePt → F1PhasePt := fun q =>
    f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂) (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁ q)
  let Φ_R : F1PhasePt → F1PhasePt := fun q =>
    opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)
  let φ_L : F1ZSym → F1ZSym := fun A => JOp1_p (Obar_p.phiOp a₁ a₂ A)
  let φ_R : F1ZSym → F1ZSym := fun A => O_p.phiOp b₁ b₂ (JOp2_p A)
  have hSL_L : f1IsSheafLocalOpMap V_2 U_loc φ_L Φ_L :=
    hB2a.2.2.2.2.1 V_2 V_1 U_loc _ _ _ _ hV1_o hV1_c hΦa_cont
      (fun q _ c hc => s34p_contactSymplect_hom _ _ q hc) hMap_J1
      (s34p_sheafLocal_mono (hOpBar.2.1 a₁ a₂) hV2_Ua hV1_Oa)
      (s34p_sheafLocal_mono hSL_J1 hV1_U1 hDt1_sub)
  have hSL_R : f1IsSheafLocalOpMap V2_src U_loc φ_R Φ_R :=
    hB2a.2.2.2.2.1 V2_src V_3 U_loc _ _ _ _ hV3_o hV3_c hΦJ2_cont
      (fun q _ c hc => s34p_opCompPhaseMap_hom _ _ _ _ q hc) hMap_b
      (s34p_sheafLocal_mono hSL_J2 hV2s_U2 hV3_Dt2)
      (s34p_sheafLocal_mono (hOp1.2.1 b₁ b₂) hV3_Ub2 hOOp1_sub)
  have hDarb_L := hDarb.1 hV2_o hV2_c hV2_sec hUloc_o hUloc_c hUloc_sec
    (fun q hq => hMap_a (hMap_J1 hq))
    (fun q _ c hc => by rw [s34p_opCompPhaseMap_hom _ _ _ _ q hc, s34p_contactSymplect_hom _ _ _ hc])
    hSL_L
  have hDarb_R := hDarb.1 hV2s_o hV2s_c hV2s_sec hUloc_o hUloc_c hUloc_sec
    (fun q hq => hMap_J2 (hMap_b hq))
    (fun q _ c hc => by rw [s34p_contactSymplect_hom _ _ q hc, s34p_opCompPhaseMap_hom _ _ _ _ _ hc])
    hSL_R
  let gL : P9Pt → P9Pt := fun y => f1PhaseToContact (Φ_L (f1ContactToPhase y 1))
  let gR : P9Pt → P9Pt := fun y => f1PhaseToContact (Φ_R (f1ContactToPhase y 1))
  have hBall_lift : ∀ y ∈ Metric.ball y₁₀ r, f1ContactToPhase y 1 ∈ U_loc := fun y hy => by
    dsimp only [U_loc]; rw [s34p_h2ConicTube_eq_lift]
    exact ⟨one_ne_zero, by rwa [s34p_phaseToContact_contactToPhase _ one_ne_zero]⟩
  have hgL_an : AnalyticOnNhd ℂ gL (Metric.ball y₁₀ r) := fun y hy =>
    AnalyticAt.comp (g := f1PhaseToContact) (f := fun z => Φ_L (f1ContactToPhase z 1))
      (s34p_phaseToContact_an _ (hV2_sec (hMap_a (hMap_J1 (hBall_lift y hy)))))
      (AnalyticAt.comp (g := Φ_L) (f := fun z => f1ContactToPhase z 1)
        (hDarb_L.1 _ (hBall_lift y hy)) (s34p_contactToPhase1_an y trivial))
  have hgR_an : AnalyticOnNhd ℂ gR (Metric.ball y₁₀ r) := fun y hy =>
    AnalyticAt.comp (g := f1PhaseToContact) (f := fun z => Φ_R (f1ContactToPhase z 1))
      (s34p_phaseToContact_an _ (hV2s_sec (hMap_J2 (hMap_b (hBall_lift y hy)))))
      (AnalyticAt.comp (g := Φ_R) (f := fun z => f1ContactToPhase z 1)
        (hDarb_R.1 _ (hBall_lift y hy)) (s34p_contactToPhase1_an y trivial))
  have hPhi_b_pc : ∀ y ∈ Metric.ball y₁₀ r,
      f1PhaseToContact (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) (f1ContactToPhase y 1)) =
        O_p.phiY b₁ b₂ y := fun y hy => by
    have hSec : f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) (f1ContactToPhase y 1) ∈ f1ConicSector :=
      hV3_sec (hMap_b (hBall_lift y hy))
    dsimp only [f1ContactSymplect] at hSec ⊢
    rw [s34p_phaseToContact_contactToPhase _ one_ne_zero] at hSec ⊢
    exact s34p_phaseToContact_contactToPhase _ hSec
  have hPhi_b_cont_y : ContinuousOn
      (fun y => f1PhaseToContact (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) (f1ContactToPhase y 1)))
      (Metric.ball y₁₀ r) :=
    s34p_phaseToContact_contOn.comp
      (hΦb_cont.comp (s34p_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)).continuousOn hBall_lift)
      (fun y hy => hV3_sec (hMap_b (hBall_lift y hy)))
  have hEv_W1 : ∀ᶠ y in 𝓝 yp, y ∈ W₁ := hW1_o.mem_nhds hyp_W1
  have hEv_ball : ∀ᶠ y in 𝓝 yp, y ∈ Metric.ball y₁₀ r := Metric.isOpen_ball.mem_nhds hyp_ball
  have hEv_W2 : ∀ᶠ y in 𝓝 yp,
      f1PhaseToContact (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) (f1ContactToPhase y 1)) ∈ W₂ :=
    ((hPhi_b_cont_y yp hyp_ball).continuousAt (Metric.isOpen_ball.mem_nhds hyp_ball)).preimage_mem_nhds
      (hW2_o.mem_nhds (by rwa [hPhi_b_pc yp hyp_ball]))
  have hgEq_ball : Set.EqOn gL gR (Metric.ball y₁₀ r) :=
    hgL_an.eqOn_of_preconnected_of_eventuallyEq hgR_an (convex_ball y₁₀ r).isPreconnected hyp_ball <| by
      filter_upwards [hEv_ball, hEv_W1, hEv_W2] with y hyB hyW1 hyW2
      have hq_loc := hBall_lift y hyB; have hq_OOp := hOOp1_sub hq_loc
      have hy_OY : y ∈ O_p.OY b₁ b₂ := by
        have h := (hOp1.2.2.2.2.2.1 b₁ b₂).1 hq_OOp
        rwa [s34p_phaseToContact_contactToPhase _ one_ne_zero] at h
      have hDt1 := hDt1_sub hq_loc
      have hDt2 := hV3_Dt2 (hMap_b hq_loc)
      have hPCb := hPhi_b_pc y hyB
      have hC := hCoc_p y hyW1 hy_OY (hPCb ▸ hyW2)
        (by simpa only [s34p_phaseToContact_contactToPhase _ one_ne_zero] using hDt1.2.1)
        (by rw [← hPCb]; exact hDt2.2.1)
        (by simpa only [s34p_phaseToContact_contactToPhase _ one_ne_zero] using hDt1.2.2.1)
        (by rw [← hPCb]; exact hDt2.2.2.1)
      have hSecL : Φ_L (f1ContactToPhase y 1) ∈ f1ConicSector := hV2_sec (hMap_a (hMap_J1 hq_loc))
      have hSecJ1 : opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁ (f1ContactToPhase y 1) ∈ f1ConicSector :=
        hV1_sec (hMap_J1 hq_loc)
      have hSecR : Φ_R (f1ContactToPhase y 1) ∈ f1ConicSector := hV2s_sec (hMap_J2 (hMap_b hq_loc))
      have hJ1_pc : f1PhaseToContact (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁ (f1ContactToPhase y 1)) =
          atlasCoord Rbar1_p.phiY (J_rev1_p.fInv (j₁, y)) i₁ := by
        dsimp only [opCompPhaseMap] at hSecJ1 ⊢
        rw [s34p_phaseToContact_contactToPhase _ one_ne_zero] at hSecJ1 ⊢
        exact s34p_phaseToContact_contactToPhase _ hSecJ1
      have hL_val : gL y = Obar_p.phiY a₁ a₂ (atlasCoord Rbar1_p.phiY (J_rev1_p.fInv (j₁, y)) i₁) := by
        dsimp only [gL, Φ_L, f1ContactSymplect] at hSecL ⊢
        rw [hJ1_pc] at hSecL ⊢
        exact s34p_phaseToContact_contactToPhase _ hSecL
      have hR_val : gR y = atlasCoord Rbar2_p.phiY (J_rev2_p.fInv (j₂, O_p.phiY b₁ b₂ y)) i₂ := by
        dsimp only [gR, Φ_R, opCompPhaseMap] at hSecR ⊢
        rw [hPCb] at hSecR ⊢
        exact s34p_phaseToContact_contactToPhase _ hSecR
      rw [hL_val, hR_val]; exact hC
  exact s34p_darboux_eq_of_contact_eq
    (fun y hy => hV2_sec (hMap_a (hMap_J1 (hBall_lift y hy))))
    (fun y hy => hV2s_sec (hMap_J2 (hMap_b (hBall_lift y hy))))
    hgEq_ball
    (fun q hq => by
      obtain ⟨rL, ΦL_c, _, cL, hrL, _, _, _, _, hFormL, _, _, _, _, hEqL⟩ := hDarb_L.2 q hq
      exact ⟨rL, ΦL_c, cL, hrL, hFormL _ (Metric.mem_ball_self hrL), hEqL⟩)
    (fun q hq => by
      obtain ⟨rR, ΦR_c, _, cR, hrR, _, _, _, _, hFormR, _, _, _, _, hEqR⟩ := hDarb_R.2 q hq
      exact ⟨rR, ΦR_c, cR, hrR, hFormR _ (Metric.mem_ball_self hrR), hEqR⟩)

private lemma s34p_build_tubes {E : Type} [TopologicalSpace E]
    {Ω_0 : Set E} {p₀ : E} {V_3 V_2_init V_1_init U_0_init : Set F1PhasePt}
    {y₁₀ : P9Pt} {q₂ qbar₁ qbar₂ : F1PhasePt}
    {Φ_J2inv Φ_a Φ_J1 Φ_b : E → F1PhasePt → F1PhasePt}
    (hΩ0_o : IsOpen Ω_0) (hp₀_Ω0 : p₀ ∈ Ω_0)
    (hV3_o : IsOpen V_3) (hV3_c : f1IsConic V_3)
    (hV2i_o : IsOpen V_2_init) (hV2i_c : f1IsConic V_2_init)
    (hV1i_o : IsOpen V_1_init) (hV1i_c : f1IsConic V_1_init)
    (hU0i_o : IsOpen U_0_init) (hU0i_c : f1IsConic U_0_init)
    (hq2_V3 : q₂ ∈ V_3) (hq1b_V3 : Φ_b p₀ (f1ContactToPhase y₁₀ 1) ∈ V_3)
    (hqb2_V2i : qbar₂ ∈ V_2_init) (hqb2_sec : qbar₂ ∈ f1ConicSector)
    (hqb1_V1i : qbar₁ ∈ V_1_init) (hqb1_sec : qbar₁ ∈ f1ConicSector)
    (hq1_U0i : f1ContactToPhase y₁₀ 1 ∈ U_0_init)
    (hqb2_inv : Φ_J2inv p₀ qbar₂ = q₂)
    (hBase_a : ∃ c : ℂ, c ≠ 0 ∧ Φ_a p₀ qbar₁ = (qbar₂.1, c • qbar₂.2))
    (hqb1_eq : Φ_J1 p₀ (f1ContactToPhase y₁₀ 1) = qbar₁)
    (hJ2i_cont : ContinuousOn (fun x : E × F1PhasePt => Φ_J2inv x.1 x.2) (Ω_0 ×ˢ V_2_init))
    (hJ2i_hom : ∀ p ∈ Ω_0, ∀ q ∈ V_2_init, ∀ c : ℂ, c ≠ 0 →
      Φ_J2inv p (q.1, c • q.2) = ((Φ_J2inv p q).1, c • (Φ_J2inv p q).2))
    (hA_cont : ContinuousOn (fun x : E × F1PhasePt => Φ_a x.1 x.2) (Ω_0 ×ˢ V_1_init))
    (hA_hom : ∀ p ∈ Ω_0, ∀ q ∈ V_1_init, ∀ c : ℂ, c ≠ 0 →
      Φ_a p (q.1, c • q.2) = ((Φ_a p q).1, c • (Φ_a p q).2))
    (hJ1_cont : ContinuousOn (fun x : E × F1PhasePt => Φ_J1 x.1 x.2) (Ω_0 ×ˢ U_0_init))
    (hJ1_hom : ∀ p ∈ Ω_0, ∀ q ∈ U_0_init, ∀ c : ℂ, c ≠ 0 →
      Φ_J1 p (q.1, c • q.2) = ((Φ_J1 p q).1, c • (Φ_J1 p q).2))
    (hB_cont : ContinuousOn (fun x : E × F1PhasePt => Φ_b x.1 x.2) (Ω_0 ×ˢ U_0_init))
    (hB_hom : ∀ p ∈ Ω_0, ∀ q ∈ U_0_init, ∀ c : ℂ, c ≠ 0 →
      Φ_b p (q.1, c • q.2) = ((Φ_b p q).1, c • (Φ_b p q).2)) :
    ∃ (Ω_D : Set E) (r : ℝ) (V_1 V_2 : Set F1PhasePt),
      IsOpen Ω_D ∧ p₀ ∈ Ω_D ∧ Ω_D ⊆ Ω_0 ∧ 0 < r ∧
      IsOpen V_1 ∧ f1IsConic V_1 ∧ V_1 ⊆ V_1_init ∧
      IsOpen V_2 ∧ f1IsConic V_2 ∧ V_2 ⊆ V_2_init ∧
      h2ConicTube (p9ToH2Pt y₁₀) r ⊆ U_0_init ∧
      (∀ p ∈ Ω_D, Set.MapsTo (Φ_b p) (h2ConicTube (p9ToH2Pt y₁₀) r) V_3) ∧
      (∀ p ∈ Ω_D, Set.MapsTo (Φ_J1 p) (h2ConicTube (p9ToH2Pt y₁₀) r) V_1) ∧
      (∀ p ∈ Ω_D, Set.MapsTo (Φ_a p) V_1 V_2) ∧
      (∀ p ∈ Ω_D, Set.MapsTo (Φ_J2inv p) V_2 V_3) := by
  let y₂_bar : P9Pt := f1PhaseToContact qbar₂
  have hy2b_V2i : f1ContactToPhase y₂_bar 1 ∈ V_2_init := by
    rw [s34p_unit_scale hqb2_sec]; exact hV2i_c qbar₂ hqb2_V2i (qbar₂.2 0)⁻¹ (inv_ne_zero hqb2_sec)
  have hy2b_maps : Φ_J2inv p₀ (f1ContactToPhase y₂_bar 1) ∈ V_3 := by
    rw [s34p_unit_scale hqb2_sec, hJ2i_hom p₀ hp₀_Ω0 qbar₂ hqb2_V2i _ (inv_ne_zero hqb2_sec), hqb2_inv]
    exact hV3_c q₂ hq2_V3 _ (inv_ne_zero hqb2_sec)
  obtain ⟨Ω_A, r_2, hΩA_o, hp₀_ΩA, hΩA_sub, hr_2, hV2_sub, hΦJ2inv_map⟩ :=
    s34p_conic_tube_mapsTo hΩ0_o hp₀_Ω0 hV2i_o hV2i_c hy2b_V2i hV3_o hV3_c hJ2i_cont hJ2i_hom hy2b_maps
  let V_2 : Set F1PhasePt := h2ConicTube (p9ToH2Pt y₂_bar) r_2
  have hV2_o : IsOpen V_2 := s34p_h2ConicTube_open y₂_bar r_2
  have hV2_c : f1IsConic V_2 := s34p_h2ConicTube_conic y₂_bar r_2
  have hqb2_V2 : qbar₂ ∈ V_2 := by
    dsimp only [V_2]; rw [s34p_h2ConicTube_eq_lift]; exact ⟨hqb2_sec, Metric.mem_ball_self hr_2⟩
  let y₁_bar : P9Pt := f1PhaseToContact qbar₁
  have hy1b_V1i : f1ContactToPhase y₁_bar 1 ∈ V_1_init := by
    rw [s34p_unit_scale hqb1_sec]; exact hV1i_c qbar₁ hqb1_V1i _ (inv_ne_zero hqb1_sec)
  have hy1b_maps : Φ_a p₀ (f1ContactToPhase y₁_bar 1) ∈ V_2 := by
    rw [s34p_unit_scale hqb1_sec, hA_hom p₀ hp₀_Ω0 qbar₁ hqb1_V1i _ (inv_ne_zero hqb1_sec)]
    rcases hBase_a with ⟨c, hc, hEa⟩
    rw [hEa]; exact hV2_c _ (hV2_c qbar₂ hqb2_V2 c hc) _ (inv_ne_zero hqb1_sec)
  obtain ⟨Ω_B, r_1, hΩB_o, hp₀_ΩB, hΩB_sub, hr_1, hV1_sub, hΦa_map⟩ :=
    s34p_conic_tube_mapsTo hΩA_o hp₀_ΩA hV1i_o hV1i_c hy1b_V1i hV2_o hV2_c
      (hA_cont.mono (Set.prod_mono_left hΩA_sub)) (fun p hp => hA_hom p (hΩA_sub hp)) hy1b_maps
  let V_1 : Set F1PhasePt := h2ConicTube (p9ToH2Pt y₁_bar) r_1
  have hV1_o : IsOpen V_1 := s34p_h2ConicTube_open y₁_bar r_1
  have hV1_c : f1IsConic V_1 := s34p_h2ConicTube_conic y₁_bar r_1
  have hqb1_V1 : Φ_J1 p₀ (f1ContactToPhase y₁₀ 1) ∈ V_1 := by
    rw [hqb1_eq]; dsimp only [V_1]; rw [s34p_h2ConicTube_eq_lift]; exact ⟨hqb1_sec, Metric.mem_ball_self hr_1⟩
  obtain ⟨Ω_C, r_C, hΩC_o, hp₀_ΩC, hΩC_sub, hr_C, hUC_sub, hΦJ1_map_loc⟩ :=
    s34p_conic_tube_mapsTo hΩB_o hp₀_ΩB hU0i_o hU0i_c hq1_U0i hV1_o hV1_c
      (hJ1_cont.mono (Set.prod_mono_left (hΩB_sub.trans hΩA_sub)))
      (fun p hp => hJ1_hom p (hΩA_sub (hΩB_sub hp))) hqb1_V1
  obtain ⟨Ω_D, r, hΩD_o, hp₀_ΩD, hΩD_sub, hr, hUloc_subC, hΦb_map_loc⟩ :=
    s34p_conic_tube_mapsTo hΩC_o hp₀_ΩC (s34p_h2ConicTube_open y₁₀ r_C) (s34p_h2ConicTube_conic y₁₀ r_C)
      (s34p_h2ConicTube_mem hr_C one_ne_zero) hV3_o hV3_c
      (hB_cont.mono (Set.prod_mono (hΩC_sub.trans (hΩB_sub.trans hΩA_sub)) hUC_sub))
      (fun p hp q hq => hB_hom p (hΩA_sub (hΩB_sub (hΩC_sub hp))) q (hUC_sub hq)) hq1b_V3
  exact ⟨Ω_D, r, V_1, V_2, hΩD_o, hp₀_ΩD, hΩD_sub.trans (hΩC_sub.trans (hΩB_sub.trans hΩA_sub)), hr,
    hV1_o, hV1_c, hV1_sub, hV2_o, hV2_c, hV2_sub, hUloc_subC.trans hUC_sub,
    hΦb_map_loc,
    fun p hp q hq => hΦJ1_map_loc p (hΩD_sub hp) (hUloc_subC hq),
    fun p hp => hΦa_map p (hΩC_sub (hΩD_sub hp)),
    fun p hp => hΦJ2inv_map p (hΩB_sub (hΩC_sub (hΩD_sub hp)))⟩

private lemma s34p_out_families
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {k : ℕ} {ι : Type} {n₁ n₂ : ℕ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {JOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym}
    {JOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym}
    {phiInv_b1 : H1PassiveParameterV1 k → F1ZSym → F1ZSym}
    {a₁ a₂ : ι} {i₁ : Fin n₁} {j₂ : Fin n₂}
    {Ω_loc Ω_j1 Ω_j2b Ω_b1 Ω_b2 : Set (H1PassiveParameterV1 k)}
    {U_loc V_1 V_2 V_3 V1_src V1_tgt U_tgt_b1 U_rev_b1 V2b_src V2b_tgt U_src_b2 U_tgt_b2 : Set F1PhasePt}
    {Φ_J1 ΦInv_b Φ_a Φ_J2_bar Φ_J2inv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt}
    (hΩloc_o : IsOpen Ω_loc)
    (hΩ_j1 : Ω_loc ⊆ Ω_j1) (hΩ_j2b : h4ConjParamV1 ⁻¹' Ω_loc ⊆ Ω_j2b)
    (hΩ_b1 : Ω_loc ⊆ Ω_b1) (hΩ_b2 : h4ConjParamV1 ⁻¹' Ω_loc ⊆ Ω_b2)
    (hUloc_o : IsOpen U_loc) (hUloc_c : f1IsConic U_loc) (hUloc_V1t : U_loc ⊆ V1_tgt)
    (hV1_o : IsOpen V_1) (hV1_c : f1IsConic V_1) (hV1_V1s : V_1 ⊆ V1_src) (hV1_Utb2 : V_1 ⊆ f1ConjPhaseSet U_tgt_b2)
    (hV2_o : IsOpen V_2) (hV2_c : f1IsConic V_2) (hV2_V2bt : V_2 ⊆ f1ConjPhaseSet V2b_tgt) (hV2_Usb2 : V_2 ⊆ f1ConjPhaseSet U_src_b2)
    (hV3_o : IsOpen V_3) (hV3_c : f1IsConic V_3) (hV3_Urb1 : V_3 ⊆ U_rev_b1) (hV3_V2bs : V_3 ⊆ f1ConjPhaseSet V2b_src)
    (hUtb1_o : IsOpen U_tgt_b1) (hUtb1_c : f1IsConic U_tgt_b1)
    (hMap_InvB : ∀ p ∈ Ω_loc, Set.MapsTo (ΦInv_b p) V_3 U_tgt_b1)
    (hMap_J1 : ∀ p ∈ Ω_loc, Set.MapsTo (Φ_J1 p) U_loc V_1)
    (hMap_a : ∀ p ∈ Ω_loc, Set.MapsTo (Φ_a p) V_1 V_2)
    (hMap_J2i : ∀ p ∈ Ω_loc, Set.MapsTo (Φ_J2inv p) V_2 V_3)
    (hΦJ2i_def : ∀ p r, Φ_J2inv p r = let s := Φ_J2_bar (h4ConjParamV1 p) (conjVec r.1, conjVec r.2); (conjVec s.1, conjVec s.2))
    (hΦa_def : ∀ p q, Φ_a p q = f1ContactSymplect ((h4ConjParamOpV1 O p).phiY a₁ a₂) ((h4ConjParamOpV1 O p).cY a₁ a₂) q)
    (hB1_invAn : ∀ (Ω' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω' → Ω' ⊆ Ω_b1 → IsOpen W_src → f1IsConic W_src → W_src ⊆ U_tgt_b1 →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_rev_b1 →
      (∀ p ∈ Ω', Set.MapsTo (ΦInv_b p) W_tgt W_src) →
      f4FamilyIsAnalytic m Ω' W_src P → f4FamilyIsAnalytic m Ω' W_tgt (fun p => phiInv_b1 p (P p)))
    (hJOp2b_fam : ∀ (Ω' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω' → Ω' ⊆ Ω_j2b → IsOpen W_src → f1IsConic W_src → W_src ⊆ V2b_src →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ V2b_tgt →
      (∀ pb ∈ Ω', Set.MapsTo (Φ_J2_bar pb) W_tgt W_src) →
      f4FamilyIsAnalytic m Ω' W_src P → f4FamilyIsAnalytic m Ω' W_tgt (fun pb => JOp₂_bar pb j₂ (P pb)))
    (hB2_an : ∀ (Ω' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω' → Ω' ⊆ Ω_b2 → IsOpen W_src → f1IsConic W_src → W_src ⊆ U_src_b2 →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_tgt_b2 →
      (∀ pb ∈ Ω', Set.MapsTo (f1ContactSymplect ((O pb.1 pb.2).phiY a₁ a₂) ((O pb.1 pb.2).cY a₁ a₂)) W_tgt W_src) →
      f4FamilyIsAnalytic m Ω' W_src P → f4FamilyIsAnalytic m Ω' W_tgt (fun pb => (O pb.1 pb.2).phiOp a₁ a₂ (P pb)))
    (hJOp1_fam : ∀ (Ω' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω' → Ω' ⊆ Ω_j1 → IsOpen W_src → f1IsConic W_src → W_src ⊆ V1_src →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ V1_tgt →
      (∀ p ∈ Ω', Set.MapsTo (Φ_J1 p) W_tgt W_src) →
      f4FamilyIsAnalytic m Ω' W_src P → f4FamilyIsAnalytic m Ω' W_tgt (fun p => JOp₁ p i₁ (P p))) :
    (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_loc V_3 (fun p => phiInv_b1 p (f1ZCoordY c))) ∧
    (∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_3) P →
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) (fun pb => JOp₂_bar pb j₂ (P pb))) ∧
    (∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) P →
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_1) (fun pb => (O pb.1 pb.2).phiOp a₁ a₂ (P pb))) ∧
    (∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 Ω_loc V_1 P →
      f4FamilyIsAnalytic 0 Ω_loc U_loc (fun p => JOp₁ p i₁ (P p))) := by
  have hΩlb_o : IsOpen (h4ConjParamV1 ⁻¹' Ω_loc) := hΩloc_o.preimage s34p_h4ConjParam_cont
  refine ⟨fun c => hB1_invAn Ω_loc U_tgt_b1 V_3 0 (fun _ => f1ZCoordY c) hΩloc_o hΩ_b1
      hUtb1_o hUtb1_c subset_rfl hV3_o hV3_c hV3_Urb1 hMap_InvB
      (s34p_const_familyIsAnalytic hΩloc_o ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_tgt_b1 hUtb1_o hUtb1_c).2.1 c)),
    fun P hP => hJOp2b_fam (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_3) (f1ConjPhaseSet V_2) 0 P
      hΩlb_o hΩ_j2b (s34p_f1ConjPhaseSet_open hV3_o) (s34p_f1ConjPhaseSet_conic hV3_c)
      (fun q hq => by have h := hV3_V2bs hq; change (conjVec (conjVec q.1), conjVec (conjVec q.2)) ∈ V2b_src at h; rwa [s34p_conjVec_invol, s34p_conjVec_invol] at h)
      (s34p_f1ConjPhaseSet_open hV2_o) (s34p_f1ConjPhaseSet_conic hV2_c)
      (fun q hq => by have h := hV2_V2bt hq; change (conjVec (conjVec q.1), conjVec (conjVec q.2)) ∈ V2b_tgt at h; rwa [s34p_conjVec_invol, s34p_conjVec_invol] at h)
      (fun pb hpb q hq => by
        have hM := hMap_J2i (h4ConjParamV1 pb) hpb (by change (conjVec q.1, conjVec q.2) ∈ V_2; exact hq)
        rw [hΦJ2i_def] at hM; simp only [s34p_h4ConjParam_invol, s34p_conjVec_invol] at hM; exact hM) hP,
    fun P hP => hB2_an (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) (f1ConjPhaseSet V_1) 0 P
      hΩlb_o hΩ_b2 (s34p_f1ConjPhaseSet_open hV2_o) (s34p_f1ConjPhaseSet_conic hV2_c)
      (fun q hq => by have h := hV2_Usb2 hq; change (conjVec (conjVec q.1), conjVec (conjVec q.2)) ∈ U_src_b2 at h; rwa [s34p_conjVec_invol, s34p_conjVec_invol] at h)
      (s34p_f1ConjPhaseSet_open hV1_o) (s34p_f1ConjPhaseSet_conic hV1_c)
      (fun q hq => by have h := hV1_Utb2 hq; change (conjVec (conjVec q.1), conjVec (conjVec q.2)) ∈ U_tgt_b2 at h; rwa [s34p_conjVec_invol, s34p_conjVec_invol] at h)
      (fun pb hpb q hq => by
        have hM := hMap_a (h4ConjParamV1 pb) hpb (by change (conjVec q.1, conjVec q.2) ∈ V_1; exact hq)
        rw [hΦa_def, h4ConjParamOpV1, s34p_contactSymplect_conj] at hM
        simp only [s34p_h4ConjParam_invol, s34p_conjVec_invol] at hM; exact hM) hP,
    fun P hP => hJOp1_fam Ω_loc V_1 U_loc 0 P hΩloc_o hΩ_j1 hV1_o hV1_c hV1_V1s hUloc_o hUloc_c hUloc_V1t hMap_J1 hP⟩

theorem S_h_4c2d_lorentz_family_local_gluing_phase_helpers_v1_v1
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1) :
    T_h_4c2d_lorentz_family_local_gluing_phase_helpers_v1 :=
  ⟨s34p_phase_eq_of_cocycle hB2a hDarb, s34p_build_tubes, s34p_out_families hB2a⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
