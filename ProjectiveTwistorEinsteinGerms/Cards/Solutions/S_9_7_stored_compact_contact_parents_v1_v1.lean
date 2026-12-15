module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_compact_contact_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_relative_contact_window_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

theorem S_9_7_stored_compact_contact_parents_v1_v1
    (hCore : T_9_7_compact_model_chart_core_v1)
    (hWindow : T_9_7_stored_relative_contact_window_v1) : T_9_7_stored_compact_contact_parents_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB R hR hRT A c
  let Q := closedBall (0 : ℂ) R
  let C := fun i j : K5Chart => {z : P9Pt | CompactModelSkyOverlap i j z}
  let Read := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) (z : P9Pt) =>
    let S := B.ray p t
    let w := A i j ((p, t), z)
    z ∈ S.2.1 i j ∧ S.2.2.1 i j z = w ∧ S.2.2.2.2.1 i j z = c i j ((p, t), z) ∧
    w ∈ S.2.1 j i ∧ A j i ((p, t), w) = z ∧ c j i ((p, t), w) * c i j ((p, t), z) = 1 ∧
    (CompactModelSkyOverlap i j z → w = k5Transition i j z)
  let Rect := fun (i j : K5Chart) (L : Set (GenerationParam k)) (U : Set P9Pt) =>
    IsOpen L ∧ IsOpen U ∧ L ⊆ B.nearby ∧
    AnalyticOnNhd ℂ (A i j) ((L ×ˢ Q) ×ˢ U) ∧ AnalyticOnNhd ℂ (c i j) ((L ×ˢ Q) ×ˢ U) ∧
    (∀ p ∈ L, EqOn (fun z => A i j ((p, 0), z)) (k5Transition i j) U ∧
      EqOn (fun z => c i j ((p, 0), z)) (k5Multiplier i j) U) ∧
    ∀ p ∈ L, ∀ t ∈ Q, ∀ z ∈ U, Read i j p t z
  let Good (i j : K5Chart) : Set (GenerationParam k × P9Pt) :=
    {x | ∃ L U, Rect i j L U ∧ x.1 ∈ L ∧ x.2 ∈ U}
  have hGood (i j : K5Chart) : IsOpen (Good i j) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro ⟨p, z⟩ ⟨L, U, hr, hp, hz⟩
    exact Filter.mem_of_superset ((hr.1.prod hr.2.1).mem_nhds (show (p, z) ∈ L ×ˢ U from ⟨hp, hz⟩))
      (fun _ hx => ⟨L, U, hr, hx.1, hx.2⟩)
  let R' := (R + B.Tc) / 2
  have hRR' : R < R' := by dsimp [R']; linarith
  have hR'T : R' < B.Tc := by dsimp [R']; linarith
  have hGoodCore (i j : K5Chart) : a.retained ×ˢ C i j ⊆ Good i j := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    obtain ⟨L, U, U', V, V', hL, hpL, hLB, hU, _, _, _, hzU', _, hU'U, _,
      hA, _, hc, _, hZero, hRead⟩ :=
      hWindow P a W B ℓ ℓMax K Cc hP hW hB p (hB.1.1.2.1 hp) R' (hR.trans hRR') hR'T i j z hz
    refine ⟨L, U, ?_, hpL, hU'U hzU'⟩
    have hTimeInc : Q ⊆ Metric.ball (0 : ℂ) R' := closedBall_subset_ball hRR'
    have hs := Set.prod_mono (Set.prod_mono (show L ⊆ L from Subset.rfl) hTimeInc)
      (show U ⊆ U from Subset.rfl)
    refine ⟨hL, hU, hLB, hA.mono hs, hc.mono hs, ?_, ?_⟩
    · intro p hp
      exact ⟨(hZero p hp).1, (hZero p hp).2.1⟩
    · intro p hp t ht y hy
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (hRead p hp t (closedBall_subset_closedBall hRR'.le ht)).2.1 y hy
      refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
      intro hyc
      have hRadius : 1 < B.D.directionRadius := hB.1.2.1.2.1
      have hModel (x : P9Pt) (hx : CompactModelSky x) : ModelSkyIn B.D x :=
        ⟨hx.1, hx.2.1.trans_lt hRadius, hx.2.2.trans_lt hRadius⟩
      have hyModel : ModelSkyOverlap B.D i j y :=
        ⟨hModel y hyc.1, hyc.2.1, hModel (k5Transition i j y) hyc.2.2⟩
      have hAt := hB.1.2.2.2.2.2.2.2.2 p (hLB hp) t (closedBall_subset_closedBall hRT.le ht)
      have hCen := hAt.2.2.2.2.2.2.1
      exact h2.symm.trans (hCen.2.2.2.2.2.2 i j y hyModel).2
  have hProduct (i j : K5Chart) : ∃ L U, IsOpen L ∧ IsOpen U ∧ a.retained ⊆ L ∧ C i j ⊆ U ∧
      L ×ˢ U ⊆ Good i j := generalized_tube_lemma ha.2.1 (hCore.1 i j) (hGood i j) (hGoodCore i j)
  choose Ω O hΩ hO hRet hSky hProd using hProduct
  let L := B.nearby ∩ ⋂ i : K5Chart, ⋂ j : K5Chart, Ω i j
  have hL : IsOpen L := hB.1.1.1.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hΩ i))
  have hRetL : a.retained ⊆ L := fun p hp =>
    ⟨hB.1.1.2.1 hp, mem_iInter.mpr fun i => mem_iInter.mpr fun j => hRet i j hp⟩
  have hMem (i j : K5Chart) {p : GenerationParam k} (hp : p ∈ L) {z : P9Pt} (hz : z ∈ O i j) :
      (p, z) ∈ Good i j := hProd i j ⟨mem_iInter.mp (mem_iInter.mp hp.2 i) j, hz⟩
  refine ⟨L, O, hL, hRetL, inter_subset_left, fun i j => ?_⟩
  refine ⟨hO i j, hSky i j, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨p, t⟩, z⟩ ⟨⟨hp, ht⟩, hz⟩
    obtain ⟨L', U, hr, hp', hz'⟩ := hMem i j hp hz
    exact hr.2.2.2.1 ((p, t), z) ⟨⟨hp', ht⟩, hz'⟩
  · rintro ⟨⟨p, t⟩, z⟩ ⟨⟨hp, ht⟩, hz⟩
    obtain ⟨L', U, hr, hp', hz'⟩ := hMem i j hp hz
    exact hr.2.2.2.2.1 ((p, t), z) ⟨⟨hp', ht⟩, hz'⟩
  · intro p hp
    constructor <;> intro z hz <;> obtain ⟨L', U, hr, hp', hz'⟩ := hMem i j hp hz
    · exact (hr.2.2.2.2.2.1 p hp').1 hz'
    · exact (hr.2.2.2.2.2.1 p hp').2 hz'
  · intro p hp t ht z hz
    obtain ⟨L', U, hr, hp', hz'⟩ := hMem i j hp hz
    exact hr.2.2.2.2.2.2 p hp' t ht z hz'

end ProjectiveTwistorEinsteinGerms.Cards

end
