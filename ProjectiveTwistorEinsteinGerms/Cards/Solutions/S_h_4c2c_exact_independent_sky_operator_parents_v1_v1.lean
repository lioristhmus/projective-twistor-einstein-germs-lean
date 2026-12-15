module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_independent_sky_operator_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_fixed_sky_closed_star_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma phase_one_continuous : Continuous (fun x : P9Pt => f1ContactToPhase x 1) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 4
  · fin_cases i
    · exact continuous_const
    · change Continuous (fun x : P9Pt => (1 : ℂ) * x 2)
      exact continuous_const.mul (continuous_apply 2)
    · change Continuous (fun x : P9Pt => (1 : ℂ) * x 3)
      exact continuous_const.mul (continuous_apply 3)

private lemma phase_of_one_mem {U : Set F1PhasePt} (hU : f1IsConic U)
    (x : P9Pt) {u : ℂ} (hu : u ≠ 0) (hx : f1ContactToPhase x 1 ∈ U) :
    f1ContactToPhase x u ∈ U := by
  have heq : ((f1ContactToPhase x 1).1, u • (f1ContactToPhase x 1).2) =
      f1ContactToPhase x u := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
  rw [← heq]
  exact hU _ hx u hu

private lemma same_incident_labels {ι : Type} (O : IndependentOperatorTuple ι)
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY) (P : ι × P9Pt) (i j : ι)
    (hi : AtlasInChart O.OY P i) :
    atlasCoord O.phiY P i ∈ O.OY i j ↔ AtlasInChart O.OY P j := by
  change O.phiY P.1 i P.2 ∈ O.OY i j ↔ P.2 ∈ O.OY P.1 j
  change P.2 ∈ O.OY P.1 i at hi
  have hComp := hAt.2.2.2.2.2.2.1
  constructor
  · intro hij
    exact (hComp _ _ _ _ hi hij).1
  · intro hj
    have hback := hAt.2.2.2.2.1 P.1 i hi
    have hround := hAt.2.2.2.2.2.1 P.1 i P.2 hi
    have hbackj : O.phiY i P.1 (O.phiY P.1 i P.2) ∈ O.OY P.1 j := by
      rw [hround]
      exact hj
    exact (hComp i P.1 j _ hback hbackj).1

private def reservedContact {ι : Type} (O : IndependentOperatorTuple ι)
    (V : ι → P9Pt → Set P9Pt) (i : ι) (x : P9Pt) : Set P9Pt :=
  let K := {j : ι // x ∈ O.OY i j}
  let L := fun y : P9Pt => f1ContactToPhase y 1
  (((V i x ∩ L ⁻¹' O.UOp i) ∩ (⋂ j : K, L ⁻¹' O.OOp i j.1)) ∩
    (⋂ j : K, ⋂ k : K, L ⁻¹' O.O3Op i j.1 k.1)) ∩
    (⋂ j : K, ⋂ k : K, ⋂ l : K, L ⁻¹' O.O4Op i j.1 k.1 l.1)

private lemma reservedContact_open {ι : Type} [Fintype ι] (O : IndependentOperatorTuple ι)
    (hQ : f1IsStructuredQuantization O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
      (opClassicalSymbolMap O.phiY O.cY))
    (V : ι → P9Pt → Set P9Pt) (i : ι) (x : P9Pt) (hV : IsOpen (V i x)) :
    IsOpen (reservedContact O V i x) := by
  classical
  unfold reservedContact
  refine IsOpen.inter (IsOpen.inter (IsOpen.inter (hV.inter ?_) ?_) ?_) ?_
  · exact (hQ.1 i).1.preimage phase_one_continuous
  · exact isOpen_iInter_of_finite fun j => (hQ.2.1 i j.1).1.preimage phase_one_continuous
  · exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
      (hQ.2.2.1 i j.1 k.1).1.preimage phase_one_continuous
  · exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun l => (hQ.2.2.2.1 i j.1 k.1 l.1).1.preimage phase_one_continuous

private lemma reservedContact_center {ι : Type} (O : IndependentOperatorTuple ι) {Lam : ℂ}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (V : ι → P9Pt → Set P9Pt) (i : ι) (s t : Bool) (z : ℂ × ℂ)
    (hi : AtlasInChart O.OY (O.Q 0 s t z) i) :
    let x := atlasCoord O.phiY (O.Q 0 s t z) i
    x ∈ V i x → x ∈ reservedContact O V i x := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨W, hW, _, hCov⟩, _, _, _, hCal, _, _⟩ := hO
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have h := hCov 0 (mem_of_mem_nhds hW) s t z 1 one_ne_zero
  intro x hx
  have active := same_incident_labels O hAt (O.Q 0 s t z) i
  refine ⟨⟨⟨⟨hx, h.1 i hi⟩, ?_⟩, ?_⟩, ?_⟩
  · exact mem_iInter.mpr fun j => h.2.1 i j.1 hi ((active j.1 hi).1 j.2)
  · exact mem_iInter.mpr fun j => mem_iInter.mpr fun k =>
      h.2.2.1 i j.1 k.1 hi ((active j.1 hi).1 j.2) ((active k.1 hi).1 k.2)
  · exact mem_iInter.mpr fun j => mem_iInter.mpr fun k => mem_iInter.mpr fun l =>
      h.2.2.2 i j.1 k.1 l.1 hi
        ((active j.1 hi).1 j.2) ((active k.1 hi).1 k.2) ((active l.1 hi).1 l.2)

private def reservedRadius {ι : Type} (O : IndependentOperatorTuple ι)
    (V : ι → P9Pt → Set P9Pt) (i : ι) (x : P9Pt) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ reservedContact O V i x
    then h.choose else 0

private lemma reservedRadius_spec {ι : Type} [Fintype ι]
    (O : IndependentOperatorTuple ι) {Lam : ℂ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (V : ι → P9Pt → Set P9Pt)
    (i : ι) (s t : Bool) (z : ℂ × ℂ) (hi : AtlasInChart O.OY (O.Q 0 s t z) i) :
    let x := atlasCoord O.phiY (O.Q 0 s t z) i
    IsOpen (V i x) → x ∈ V i x →
    0 < reservedRadius O V i x ∧ Metric.ball x (reservedRadius O V i x) ⊆ reservedContact O V i x := by
  classical
  intro x ho hx
  have hex := Metric.isOpen_iff.mp (reservedContact_open O hO.1 V i x ho) x
    (reservedContact_center O hO V i s t z hi hx)
  rw [reservedRadius, dite_eq_left hex]
  exact hex.choose_spec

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

theorem S_h_4c2c_exact_independent_sky_operator_parents_v1_v1
    (hCover : T_h_4c2c_exact_fixed_sky_closed_star_cover_v1)
    (hRestrict : T_h_4c2c_exact_chosen_operator_restriction_v1) :
    T_h_4c2c_exact_independent_sky_operator_parents_v1 := by
  classical
  intro Lam n O V hO hV
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W,hW,_,hMod,_⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRad := fun i s t z hi =>
    reservedRadius_spec O hO V i s t z hi (hV i s t z hi).1 (hV i s t z hi).2
  obtain ⟨m,ref,center,rad,hBalls,_,hCov,hStar⟩ :=
    hCover Lam n (opToCalibratedAffine O) O.modPatch W (reservedRadius O V) hCal hW
      (fun x hx => (hMod x hx).2.2.2.1) (fun i s t z hi => (hRad i s t z hi).1)
  let U := fun a : Fin m => Metric.ball (center a) (rad a)
  let B := fun a : Fin m => Metric.closedBall (center a) (rad a)
  obtain ⟨Q,hOY,hD,hT,hQ,hC',aOp,cOp,hAct,hTau⟩ :=
    hRestrict Lam (Fin n) m O ref U hO
      (fun _ => Metric.isOpen_ball)
      (fun a => Metric.ball_subset_closedBall.trans (hBalls a).2) hCov
  let R := Q.object
  let C := opToCalibratedAffine R
  have hC : IsCalibratedAffineObject Lam C :=
    Q.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 R.UY R.OY R.phiY := hC.1.1
  have hSelf : ∀ a, (R.OY a a).Nonempty := fun a => by
    rw [(hAt.2.2.1 a).1, Q.chart]
    exact ⟨center a, Metric.mem_ball_self (hBalls a).1⟩
  have hAnchor : ∀ a, ∃ (s t : Bool) (z : ℂ × ℂ), ∀ b, (R.OY a b).Nonempty →
      AtlasInChart O.OY (O.Q 0 s t z) (ref b) ∧
      B b ⊆ reservedContact O V (ref b) (atlasCoord O.phiY (O.Q 0 s t z) (ref b)) := by
    intro a
    obtain ⟨s,t,z,hs⟩ := hStar a
    refine ⟨s,t,z,fun b hb => ?_⟩
    obtain ⟨y,hy⟩ := hb
    rw [hOY a b] at hy
    have hh := hs b ⟨y,hy.2.1,hy.1,hy.2.2⟩
    exact ⟨hh.1, hh.2.trans (hRad (ref b) s t z hh.1).2⟩
  have toBall : ∀ a b {y}, y ∈ R.OY a b → y ∈ B a := by
    intro a b y hy
    apply Metric.ball_subset_closedBall
    have hx := (hAt.2.1 a b).2 hy
    rwa [Q.chart] at hx
  have active : ∀ {s t z} {a b}, AtlasInChart O.OY (O.Q 0 s t z) (ref a) →
      AtlasInChart O.OY (O.Q 0 s t z) (ref b) →
      atlasCoord O.phiY (O.Q 0 s t z) (ref a) ∈ O.OY (ref a) (ref b) :=
    fun ha hb => (same_incident_labels O hCal.1.1 _ _ _ ha).2 hb
  have origU : ∀ a (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q ∈ U a →
      q ∈ O.UOp (ref a) := by
    intro a q hq hy
    obtain ⟨s,t,z,hW⟩ := hAnchor a
    have hx := (hW a (hSelf a)).2 (Metric.ball_subset_closedBall hy)
    rw [← phase_contact_recovers hq]
    exact phase_of_one_mem (hO.1.1 _).2 _ hq hx.1.1.1.2
  have origD : ∀ a b (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q ∈ R.OY a b →
      q ∈ O.OOp (ref a) (ref b) := by
    intro a b q hq hy
    obtain ⟨s,t,z,hW⟩ := hAnchor a
    have ha := hW a (hSelf a)
    have hb := hW b ⟨_,hy⟩
    have hx := ha.2 (toBall a b hy)
    rw [← phase_contact_recovers hq]
    exact phase_of_one_mem (hO.1.2.1 _ _).2.1 _ hq
      (mem_iInter.mp hx.1.1.2 ⟨ref b, active ha.1 hb.1⟩)
  have origT : ∀ a b c (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q ∈ R.OY a b →
      f1PhaseToContact q ∈ R.OY a c → q ∈ O.O3Op (ref a) (ref b) (ref c) := by
    intro a b c q hq hb hc
    obtain ⟨s,t,z,hW⟩ := hAnchor a
    have ha := hW a (hSelf a)
    have hB := hW b ⟨_,hb⟩
    have hC' := hW c ⟨_,hc⟩
    have hx := ha.2 (toBall a b hb)
    rw [← phase_contact_recovers hq]
    exact phase_of_one_mem (hO.1.2.2.1 _ _ _).2.1 _ hq
      (mem_iInter.mp (mem_iInter.mp hx.1.2 ⟨ref b, active ha.1 hB.1⟩)
        ⟨ref c, active ha.1 hC'.1⟩)
  have origQ : ∀ a b c d (q : F1PhasePt), q ∈ f1ConicSector → f1PhaseToContact q ∈ R.OY a b →
      f1PhaseToContact q ∈ R.OY a c → f1PhaseToContact q ∈ R.OY a d →
      q ∈ O.O4Op (ref a) (ref b) (ref c) (ref d) := by
    intro a b c d q hq hb hc hd
    obtain ⟨s,t,z,hW⟩ := hAnchor a
    have ha := hW a (hSelf a)
    have hB := hW b ⟨_,hb⟩
    have hC' := hW c ⟨_,hc⟩
    have hD' := hW d ⟨_,hd⟩
    have hx := ha.2 (toBall a b hb)
    rw [← phase_contact_recovers hq]
    exact phase_of_one_mem (hO.1.2.2.2.1 _ _ _ _).2.1 _ hq
      (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx.2 ⟨ref b, active ha.1 hB.1⟩)
        ⟨ref c, active ha.1 hC'.1⟩) ⟨ref d, active ha.1 hD'.1⟩)
  let lift := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
  have hu : ∀ a, R.UOp a = lift (U a) := by
    intro a
    rw [Q.phase a]
    ext q
    exact ⟨fun h => ⟨(hO.2.2.2.2.1 (ref a)).1 h.1, h.2⟩, fun h => ⟨origU a q h.1 h.2, h.2⟩⟩
  have hd : ∀ a b, R.OOp a b = lift (R.OY a b) := by
    intro a b
    rw [hD a b]
    ext q
    exact ⟨fun h => ⟨(hO.2.2.2.2.1 (ref a)).1 ((hO.1.2.1 (ref a) (ref b)).2.2 h.1), h.2⟩,
      fun h => ⟨origD a b q h.1 h.2, h.2⟩⟩
  have ht : ∀ a b c, R.O3Op a b c = lift (R.OY a b ∩ R.OY a c) := by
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
      change f1PhaseToContact (f1ContactSymplect (C.phi a b) (C.c a b) q) ∈ R.OY b c
      rwa [hz.2]
  have hq : ∀ a b c d, R.O4Op a b c d = lift (R.OY a b ∩ R.OY a c ∩ R.OY a d) := by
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
      change f1PhaseToContact (f1ContactSymplect (C.phi a b) (C.c a b) q) ∈ R.OY b c ∩ R.OY b d
      rw [hz.2]
      exact ⟨hBc, hBd⟩
  refine ⟨m,ref,center,rad,Q,hBalls,hOY,hu,hd,ht,hq,hC',aOp,cOp,hAct,hTau,?_⟩
  intro a
  obtain ⟨s,t,z,ha⟩ := hAnchor a
  exact ⟨s,t,z,fun b hb => ⟨(ha b hb).1,fun y hy => ((ha b hb).2 hy).1.1.1.1⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
