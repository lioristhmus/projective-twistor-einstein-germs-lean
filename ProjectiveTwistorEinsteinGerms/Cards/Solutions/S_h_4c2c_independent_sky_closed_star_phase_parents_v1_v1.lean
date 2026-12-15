module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_sky_closed_star_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1b_op_refinement_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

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

/-- Choose the radii using the actual sky coverage before choosing the closed
stars. Conicity then recovers the complete phase domains over those balls. -/
theorem S_h_4c2c_independent_sky_closed_star_phase_parents_v1_v1
    (hRefine : T_h_4c1b_op_refinement_v1) : T_h_4c2c_independent_sky_closed_star_phase_parents_v1 := by
  classical
  intro Lam ι _ O V hO hV
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hRad := fun i s t z hi =>
    reservedRadius_spec O hO V i s t z hi (hV i s t z hi).1 (hV i s t z hi).2
  obtain ⟨n, R, ref, center, rad, hTo, hFrom, hR, hFin, _, hBall, hStar, hToBase, hFromBase,
    hToCal, hFromCal, hIdOld, hIdNew⟩ := hRefine.1 Lam ι O (reservedRadius O V) hO
      (fun i s t z hi => (hRad i s t z hi).1)
  refine ⟨n, R, ref, center, rad, hTo, hFrom, hR, hFin, hBall, hToBase, hFromBase, hToCal,
    hFromCal, hIdOld, hIdNew, ?_⟩
  intro a
  obtain ⟨s, t, z, hS⟩ := hStar a
  refine ⟨s, t, z, ?_⟩
  let P := O.Q 0 s t z
  let x := fun b => atlasCoord O.phiY P (ref b)
  let B := fun b => Metric.closedBall (center b) (rad b)
  have hB : ∀ b, (R.OY a b).Nonempty → B b ⊆ reservedContact O V (ref b) (x b) := by
    intro b hb
    exact (hS b hb).2.trans (hRad (ref b) s t z (hS b hb).1).2
  have hLabel : ∀ b c, (R.OY a b).Nonempty → (R.OY a c).Nonempty →
      x b ∈ O.OY (ref b) (ref c) := by
    intro b c hb hc
    exact (same_incident_labels O hAt P (ref b) (ref c) (hS b hb).1).2 (hS c hc).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    refine ⟨(hS b hb).1, fun y hy => (hB b hb hy).1.1.1.1, ?_⟩
    intro y hy u hu
    exact phase_of_one_mem (hO.1.1 (ref b)).2 y hu (hB b hb hy).1.1.1.2
  · intro b c hb hc y hy u hu
    refine phase_of_one_mem (hO.1.2.1 (ref b) (ref c)).2.1 y hu ?_
    exact mem_iInter.mp (hB b hb hy).1.1.2 ⟨ref c, hLabel b c hb hc⟩
  · intro b c d hb hc hd y hy u hu
    refine phase_of_one_mem (hO.1.2.2.1 (ref b) (ref c) (ref d)).2.1 y hu ?_
    exact mem_iInter.mp (mem_iInter.mp (hB b hb hy).1.2 ⟨ref c, hLabel b c hb hc⟩)
      ⟨ref d, hLabel b d hb hd⟩
  · intro b c d e hb hc hd he y hy u hu
    refine phase_of_one_mem (hO.1.2.2.2.1 (ref b) (ref c) (ref d) (ref e)).2.1 y hu ?_
    exact mem_iInter.mp
      (mem_iInter.mp (mem_iInter.mp (hB b hb hy).2 ⟨ref c, hLabel b c hb hc⟩)
        ⟨ref d, hLabel b d hb hd⟩) ⟨ref e, hLabel b e hb he⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
