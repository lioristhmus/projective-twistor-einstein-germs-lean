module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_central_sky_core_v1
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

private lemma h4c1_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (w : ℂ × ℂ),
      ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' w := by
  have h1 : ∀ (a : Bool) (ζ : ℂ), ∃ (a' : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧ P1Same a ζ a' ξ := fun a ζ => by
    by_cases h : ‖ζ‖ ≤ 1
    · exact ⟨a, ζ, h, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at h
      have hne : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
      refine ⟨!a, ζ⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hne, rfl⟩⟩
      rw [norm_inv, inv_le_one_iff₀]; exact Or.inr h.le
  obtain ⟨ab1', w1, hw1, hs1⟩ := h1 ab1 z.1
  obtain ⟨ab2', w2, hw2, hs2⟩ := h1 ab2 z.2
  exact ⟨ab1', ab2', (w1, w2), hw1, hw2, hs1, hs2⟩



private lemma h4c1_atlas_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩


private lemma h4c1_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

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


private lemma model_vector {z : P9Pt} (hz : CompactModelSky z) : ![0, 0, z 2, 0, z 4] = z := by
  have h0 := hz.1.1
  have h1 := hz.1.2.1
  have h3 := hz.1.2.2
  funext i
  fin_cases i <;> simp [h0, h1, h3]

theorem S_9_7_stored_central_sky_core_v1_v1 : T_9_7_stored_central_sky_core_v1 := by
  intro Lam C hC hModel
  have hAtlas := hC.1.1
  have hSky := hC.1.2.2.2.self_of_nhds
  have hPoint (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) :
      AtlasSame C.O C.phi (C.Q 0 i.2 i.1 (z 2, z 4)) (i, z) := by
    obtain ⟨hIn, hEq⟩ := hModel i (z 2, z 4) hz.2.1 hz.2.2
    exact ⟨hIn, hEq.trans (model_vector hz)⟩
  refine ⟨isCompact_compactModelSky, ?_, ?_, ?_⟩
  · intro i z hz
    have h := h4c1_atlas_same_symm hAtlas (hPoint i z hz)
    exact (hAtlas.2.1 i _).2 h.1
  · intro a b q
    obtain ⟨a', b', w, hw1, hw2, hSame⟩ := h4c1_p1p1_unit_rep a b q
    let i : K5Chart := (b', a')
    obtain ⟨hi, he⟩ := hModel i w hw1 hw2
    have h := h4c1_atlas_same_trans hAtlas (hSky.1 a b q a' b' w hSame)
      (show AtlasSame C.O C.phi (C.Q 0 a' b' w) (i, ![0, 0, w.1, 0, w.2]) from ⟨hi, he⟩)
    have he' : atlasCoord C.phi (C.Q 0 a b q) i = ![0, 0, w.1, 0, w.2] := h.2
    exact ⟨i, h.1, by rw [he']; exact ⟨⟨rfl, rfl, rfl⟩, hw1, hw2⟩⟩
  · intro i j z hz hzO hw
    let w := C.phi i j z
    have hstep : AtlasSame C.O C.phi (i, z) (j, w) := ⟨hzO, rfl⟩
    have h := h4c1_atlas_same_trans hAtlas (hPoint i z hz)
      (h4c1_atlas_same_trans hAtlas hstep (h4c1_atlas_same_symm hAtlas (hPoint j w hw)))
    have hModelSame := hSky.2.1.1 i.2 i.1 (z 2, z 4) j.2 j.1 (w 2, w 4) h
    have hz2 : i.2 ≠ j.2 → z 2 ≠ 0 := fun hn => hModelSame.1.elim (fun h' => (hn h'.1).elim) (fun h' => h'.2.1)
    have hz4 : i.1 ≠ j.1 → z 4 ≠ 0 := fun hn => hModelSame.2.elim (fun h' => (hn h'.1).elim) (fun h' => h'.2.1)
    have hw2 : w 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
      rcases hModelSame.1 with ⟨he, hv⟩ | ⟨hne, _, hv⟩
      · simpa [he] using hv.symm
      · simpa [hne] using hv
    have hw4 : w 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
      rcases hModelSame.2 with ⟨he, hv⟩ | ⟨hne, _, hv⟩
      · simpa [he] using hv.symm
      · simpa [hne] using hv
    have hz0 := hz.1.1
    have hz1 := hz.1.2.1
    have hz3 := hz.1.2.2
    have hflat : k5Transition i j z = w := by
      have hwv : ![0, 0, w 2, 0, w 4] = w := model_vector hw
      refine Eq.trans ?_ hwv
      rw [hw2, hw4]
      unfold k5Transition
      split_ifs <;> funext r <;> fin_cases r <;>
        simp [k5FlipPi, k5FlipKappa, hz0, hz1, hz3]
    exact ⟨hz, ⟨hz4, hz2⟩, by rw [hflat]; exact hw⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
