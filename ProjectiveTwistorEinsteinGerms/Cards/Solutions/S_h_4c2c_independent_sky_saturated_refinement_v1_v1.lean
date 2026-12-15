module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_sky_saturated_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_sky_closed_star_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_prescribed_calibrated_refinement_operator_lift_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma phase_contact_recovers {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma contact_phase_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma transition_of_phase_lift {ι : Type} (C : CalibratedAffineTuple ι) {Lam : ℂ}
    (hC : IsCalibratedAffineObject Lam C) {a b : ι} {q : F1PhasePt}
    (ht : q ∈ f1ConicSector) (hqab : f1PhaseToContact q ∈ C.O a b) :
    let z := f1ContactSymplect (C.phi a b) (C.c a b) q
    z ∈ f1ConicSector ∧
    f1PhaseToContact z = C.phi a b (f1PhaseToContact q) := by
  have hAt := hC.1.1
  have hCon := hC.1.2.1
  have hc : C.c a b (f1PhaseToContact q) ≠ 0 := by
    intro h0
    have h := hCon.1.2.2 a b a _ hqab (hAt.2.2.2.2.1 _ _ hqab)
    rw [h0, mul_zero, hCon.1.2.1 a _ ((hAt.2.1 a b).2 hqab)] at h
    exact one_ne_zero h.symm
  have hu : (C.c a b (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) ht
  refine ⟨?_, contact_phase_recovers _ hu⟩
  exact hu

private lemma overlap_after_transition {ι : Type} (C : CalibratedAffineTuple ι) {Lam : ℂ}
    (hC : IsCalibratedAffineObject Lam C) {a b c : ι} {y : P9Pt}
    (hab : y ∈ C.O a b) (hac : y ∈ C.O a c) :
    C.phi a b y ∈ C.O b c := by
  have hAt := hC.1.1
  have hba := hAt.2.2.2.2.1 a b hab
  have hinv := hAt.2.2.2.2.2.1 a b y hab
  exact (hAt.2.2.2.2.2.2.1 b a c _ hba (by rwa [hinv])).1

/-- Reserve all original parents, and lift the same calibrated geometry with
the exact restriction formulas. Classical contact composition identifies the
successive overlap tests with the simultaneous contact overlap tests. -/
theorem S_h_4c2c_independent_sky_saturated_refinement_v1_v1
    (hStar : T_h_4c2c_independent_sky_closed_star_phase_parents_v1)
    (hLift : T_h_4c2c_prescribed_calibrated_refinement_operator_lift_v1) :
    T_h_4c2c_independent_sky_saturated_refinement_v1 := by
  classical
  intro Lam ι _ O V hO hV
  obtain ⟨n, R, ref, center, rad, hTo, hFrom, hR, hFin, hBalls, hToBase, hFromBase,
    hToCal, hFromCal, hIdOld, hIdNew, hWindows⟩ := hStar Lam ι O V hO hV
  let C := opToCalibratedAffine R
  have hC : IsCalibratedAffineObject Lam C := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 R.UY R.OY R.phiY := hC.1.1
  obtain ⟨hCharts, hOvs, _, _, hSky, _, hCoord, hAlpha, _, _, _, _, _, _, _, _, he, hb, _, _⟩ := hFin
  have hRefC : h4IsCalibratedAffineFiniteRefinement (opToCalibratedAffine O) C ref :=
    ⟨fun a => (hCharts a).2.1, fun a b => (hOvs a b).1, hCoord, hAlpha, hSky, he, hb⟩
  obtain ⟨W, hW, hWopen, hMod, _⟩ := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPatch : ∀ x ∈ W, ∀ (i j : Bool) (z : ℂ × ℂ), ∃ a : Fin n,
      let τ := O.modPatch (ref a)
      (i ≠ τ.1 → z.1 ≠ 0) ∧ (j ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart C.O (C.Q x τ.1 τ.2 (p1p1Coord (i, j) τ z)) a := by
    intro x hx i j z
    obtain ⟨a, ha⟩ := (hMod x hx).2.2.2.1 i j z
    refine ⟨a, ?_⟩
    rw [← (hCharts a).1]
    exact ha
  obtain ⟨L, hAff, hL, hFinL, hU, hD, hT, hQ, hOps, hAssoc, _, hAct, hTau⟩ :=
    hLift O C ref W hO hC hRefC hW hWopen hPatch
  have hChart : L.UY = R.UY := congrArg CalibratedAffineTuple.U hAff
  have hOv : L.OY = R.OY := congrArg CalibratedAffineTuple.O hAff
  have hBall : ∀ a, R.UY a ⊆ Metric.closedBall (center a) (rad a) := fun a => by
    rw [(hBalls a).2.1]
    exact Metric.ball_subset_closedBall
  have hSelf : ∀ a, (R.OY a a).Nonempty := fun a => by
    rw [(hAt.2.2.1 a).1, (hBalls a).2.1]
    exact ⟨center a, Metric.mem_ball_self (hBalls a).1⟩
  have origU : ∀ a (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q ∈ R.UY a →
      q ∈ O.UOp (ref a) := by
    intro a q hq hy
    obtain ⟨s, t, z, h1, _, _, _⟩ := hWindows a
    rw [← phase_contact_recovers hq]
    exact (h1 a (hSelf a)).2.2 _ (hBall a hy) _ hq
  have origD : ∀ a b (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q ∈ R.OY a b →
      q ∈ O.OOp (ref a) (ref b) := by
    intro a b q hq hy
    obtain ⟨s, t, z, _, h2, _, _⟩ := hWindows a
    rw [← phase_contact_recovers hq]
    exact h2 a b (hSelf a) ⟨_, hy⟩ _ (hBall a ((hAt.2.1 a b).2 hy)) _ hq
  have origT : ∀ a b c (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q ∈ R.OY a b →
      f1PhaseToContact q ∈ R.OY a c → q ∈ O.O3Op (ref a) (ref b) (ref c) := by
    intro a b c q hq hb' hc'
    obtain ⟨s, t, z, _, _, h3, _⟩ := hWindows a
    rw [← phase_contact_recovers hq]
    exact h3 a b c (hSelf a) ⟨_, hb'⟩ ⟨_, hc'⟩ _ (hBall a ((hAt.2.1 a b).2 hb')) _ hq
  have origQ : ∀ a b c d (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q ∈ R.OY a b →
      f1PhaseToContact q ∈ R.OY a c → f1PhaseToContact q ∈ R.OY a d →
      q ∈ O.O4Op (ref a) (ref b) (ref c) (ref d) := by
    intro a b c d q hq hb' hc' hd'
    obtain ⟨s, t, z, _, _, _, h4⟩ := hWindows a
    rw [← phase_contact_recovers hq]
    exact h4 a b c d (hSelf a) ⟨_, hb'⟩ ⟨_, hc'⟩ ⟨_, hd'⟩ _
      (hBall a ((hAt.2.1 a b).2 hb')) _ hq
  let lift := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
  have hu : ∀ a, L.UOp a = lift (R.UY a) := by
    intro a
    rw [hU a]
    ext q
    exact ⟨fun h => ⟨(hO.2.2.2.2.1 (ref a)).1 h.1, h.2⟩, fun h => ⟨origU a q h.1 h.2, h.2⟩⟩
  have hd : ∀ a b, L.OOp a b = lift (R.OY a b) := by
    intro a b
    rw [hD a b]
    ext q
    exact ⟨fun h => ⟨(hO.2.2.2.2.1 (ref a)).1 ((hO.1.2.1 (ref a) (ref b)).2.2 h.1), h.2⟩,
      fun h => ⟨origD a b q h.1 h.2, h.2⟩⟩
  have ht : ∀ a b c, L.O3Op a b c = lift (R.OY a b ∩ R.OY a c) := by
    intro a b c
    rw [hT a b c, hd a b, hd a c, hd b c]
    ext q
    constructor
    · intro h
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.2.2⟩
    · intro h
      have hz := transition_of_phase_lift C hC h.1 h.2.1
      have hb_c := overlap_after_transition C hC h.2.1 h.2.2
      refine ⟨origT a b c q h.1 h.2.1 h.2.2, ⟨h.1, h.2.1⟩, ⟨hz.1, ?_⟩, ⟨h.1, h.2.2⟩⟩
      rwa [hz.2]
  have hq : ∀ a b c d, L.O4Op a b c d = lift (R.OY a b ∩ R.OY a c ∩ R.OY a d) := by
    intro a b c d
    rw [hQ a b c d, ht a b c, ht a c d, ht a b d, ht b c d]
    ext q
    constructor
    · intro h
      exact ⟨h.2.1.1, ⟨h.2.1.2.1, h.2.1.2.2⟩, h.2.2.1.2.2⟩
    · intro h
      obtain ⟨hs, ⟨hAb, hAc⟩, hAd⟩ := h
      have hz := transition_of_phase_lift C hC hs hAb
      have hBc := overlap_after_transition C hC hAb hAc
      have hBd := overlap_after_transition C hC hAb hAd
      refine ⟨origQ a b c d q hs hAb hAc hAd,
        ⟨hs, hAb, hAc⟩, ⟨hs, hAc, hAd⟩, ⟨hs, hAb, hAd⟩, ⟨hz.1, ?_⟩⟩
      rw [hz.2]
      exact ⟨hBc, hBd⟩
  refine ⟨n, L, ref, center, rad, hTo, hFrom, hL, hFinL, ?_, hToBase, hFromBase,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hOps, hAssoc, hAct, hTau, ?_⟩
  · simpa only [hChart] using hBalls
  · simpa only [hAff] using hToCal
  · simpa only [hAff] using hFromCal
  · simpa only [hAff] using hIdOld
  · simpa only [hAff] using hIdNew
  · simpa only [hChart] using hu
  · simpa only [hOv] using hd
  · simpa only [hOv] using ht
  · simpa only [hOv] using hq
  · intro a
    obtain ⟨s, t, z, h1, _, _, _⟩ := hWindows a
    refine ⟨s, t, z, fun b hb' => ?_⟩
    rw [hOv] at hb'
    exact ⟨(h1 b hb').1, (h1 b hb').2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
