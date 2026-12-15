module

public import Mathlib.Topology.MetricSpace.Thickening
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_path_buffer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_mixed_phase_parent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

theorem S_9_7_stored_mixed_phase_parent_v1_v1
    (hFlat : T_5_flat_charts_cocycle) (hPath : T_9_7_stored_f4_path_buffer_v1) :
    T_9_7_stored_mixed_phase_parent_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hR A tube C V hV
  obtain ⟨Ω₀, O, hΩ₀, hRet₀, hΩB, _, hZero, hPaths⟩ :=
    hPath P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hR
  let A₀ := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
  have hOne (i j : K5Chart) :
      ∃ (G : Set (GenerationParam k)) (U : Set P9Pt),
        IsOpen G ∧ a.retained ⊆ G ∧ G ⊆ Ω₀ ∧ IsOpen U ∧ C i j ⊆ U ∧ U ⊆ V i j ∧
        ∀ p ∈ G, ∀ s ∈ closedBall (0 : ℂ) Rs, ∀ ε ∈ closedBall (0 : ℂ) Re,
        ∀ σ ∈ Icc (0 : ℝ) 1, ∀ q ∈ tube U,
          A j i p (s * ε) (A i j p 0 (A j i p 0 (A i j p (((1 - σ : ℝ) : ℂ) * s * ε) q))) ∈
            tube (V i j) := by
    let J : Set K5Chart := {i, j, j, j}
    let C₀ := {z : P9Pt | CompactModelSky z ∧ ∀ v : J, CompactModelSkyOverlap i v.1 z}
    have hCore : C₀ = C i j := by
      ext z
      constructor
      · intro hz
        exact hz.2 ⟨j, by simp [J]⟩
      · intro hz
        refine ⟨hz.1, ?_⟩
        intro v
        have hv : v.1 = i ∨ v.1 = j := by simpa [J] using v.2
        rcases hv with hi | hj
        · rw [hi]
          exact ⟨hz.1, (hFlat.1 i z).1, (hFlat.1 i z).2.1.symm ▸ hz.1⟩
        · rw [hj]
          change CompactModelSkyOverlap i j z at hz
          exact hz
    let V₀ : K5Chart → Set P9Pt := fun v => if v = i then V i j else univ
    have hV₀ : ∀ v ∈ J, IsOpen (V₀ v) ∧ MapsTo (k5Transition i v) C₀ (V₀ v) := by
      intro v _
      by_cases h : v = i
      · subst v
        refine ⟨by simpa [V₀] using (hV i j).1, ?_⟩
        intro z hz
        simpa [V₀, (hFlat.1 i z).2.1] using (hV i j).2 (hCore ▸ hz)
      · simp [V₀, h]
    obtain ⟨G, δ, hG, hRetG, hGΩ, hδ, hMixed⟩ := hPaths i j j j V₀ hV₀
    let U := V i j ∩ thickening δ (C i j)
    refine ⟨G, U, hG, hRetG, hGΩ, (hV i j).1.inter isOpen_thickening,
      fun z hz => ⟨(hV i j).2 hz, self_subset_thickening hδ _ hz⟩, inter_subset_left, ?_⟩
    intro p hp s hs ε he σ hσ q hq
    have hq' : q ∈ tube (cthickening δ C₀) :=
      ⟨hq.1, hCore.symm ▸ thickening_subset_cthickening δ (C i j) hq.2.2⟩
    let q₁ := A i j p (((1 - σ : ℝ) : ℂ) * s * ε) q
    let q₂ := A₀ j i q₁
    have h := hMixed p hp s hs ε he σ hσ q hq'
    have hOne := hZero j i p (hGΩ hp) h.2.2.2.2.2.2.2.1.1
    have hTwo := hZero i j p (hGΩ hp) h.2.2.2.2.2.2.2.2.1.1
    change A j i p 0 q₁ = A₀ j i q₁ at hOne
    change A i j p 0 q₂ = A₀ i j q₂ at hTwo
    have hEnd := h.2.2.2.2.2.2.2.2.2.2
    change A j i p (s * ε) (A₀ i j q₂) ∈ tube (V₀ i) at hEnd
    rw [show V₀ i = V i j by simp [V₀]] at hEnd
    change A j i p (s * ε) (A i j p 0 (A j i p 0 q₁)) ∈ tube (V i j)
    rw [hOne]
    change A j i p (s * ε) (A i j p 0 q₂) ∈ tube (V i j)
    rw [hTwo]
    exact hEnd
  choose G U hG hRetG hGΩ hOpen hCore hSub hMixed using hOne
  let Ω := Ω₀ ∩ ⋂ i : K5Chart, ⋂ j : K5Chart, G i j
  refine ⟨Ω, U, hΩ₀.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hG i)),
    fun p hp => ⟨hRet₀ hp, mem_iInter.mpr fun i => mem_iInter.mpr fun j => hRetG i j hp⟩,
    inter_subset_left.trans hΩB, ?_⟩
  intro i j
  exact ⟨hOpen i j, hCore i j, hSub i j,
    fun p hp => hMixed i j p (mem_iInter.mp (mem_iInter.mp hp.2 i) j)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
