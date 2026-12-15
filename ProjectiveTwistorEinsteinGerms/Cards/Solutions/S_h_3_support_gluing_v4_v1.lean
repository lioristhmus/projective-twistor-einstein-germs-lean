module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_support_gluing_v4

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology TopologicalSpace

/-- Select representatives on the quotient away from the origin and use the
given central representatives at the origin. On the entire germ, including
the origin, the given overlap equalities make the choice invisible. -/
theorem S_h_3_support_gluing_v4_v1 : T_h_3_support_gluing_v4 := by
  classical
  intro ι I seed W A q cover center good
  choose pick inside using cover
  let Q (t : MPt) (a b : Bool) (z : ℂ × ℂ) :=
    if t = 0 then seed.sky a b z
    else (A (pick (skySpinChart a b z)),q t (pick (skySpinChart a b z)) (skySpinChart a b z))
  have zero : Q 0 = seed.sky := by funext a b z; simp [Q]
  have read : ∀ᶠ t in 𝓝 (0 : MPt), ∀ i a b z, skySpinChart a b z ∈ W i →
      AtlasInChart seed.O (Q t a b z) (A i) ∧
      atlasCoord seed.phi (Q t a b z) (A i) = q t i (skySpinChart a b z) := by
    filter_upwards [good] with t ht
    intro i a b z hz
    by_cases h : t = 0
    · rw [h, zero]
      exact ⟨(center i a b z hz).1, (center i a b z hz).2.symm⟩
    · simp only [Q, ite_eq_right h]
      exact ht.2 _ i _ (inside _) hz
  have germ (t : MPt) (ht : ∀ᶠ t' in 𝓝 t, ∀ i a b z, skySpinChart a b z ∈ W i →
      AtlasInChart seed.O (Q t' a b z) (A i) ∧
      atlasCoord seed.phi (Q t' a b z) (A i) = q t' i (skySpinChart a b z))
      (i : I) (a b : Bool) (z : ℂ × ℂ) (hz : skySpinChart a b z ∈ W i) :
      ∀ᶠ p in 𝓝 (t,z), AtlasInChart seed.O (Q p.1 a b p.2) (A i) ∧
        atlasCoord seed.phi (Q p.1 a b p.2) (A i) = q p.1 i (skySpinChart a b p.2) := by
    have inside' : ∀ᶠ w in 𝓝 z, skySpinChart a b w ∈ W i := (W i).isOpen a b |>.mem_nhds hz
    filter_upwards [continuousAt_fst.tendsto.eventually ht,
      continuousAt_snd.tendsto.eventually inside'] with p hp hp'
    exact hp i a b p.2 hp'
  refine ⟨Q, zero, ?_, ?_, read, ?_⟩
  · have joint : ∀ᶠ t in 𝓝 (0 : MPt), ∀ a b z,
        ∃ j, IsAtlasHolAt seed.O seed.phi (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2) (t,z) j := by
      filter_upwards [good, eventually_eventually_nhds.mpr read] with t ht hr
      intro a b z
      have hv := germ t hr _ a b z (inside _)
      exact ⟨_, hv.mono fun _ h => h.1,
        (ht.1 _ a b z (inside _)).congr_of_eventuallyEq (hv.mono fun _ h => h.2)⟩
    exact ⟨_, joint, fun a b y hy => hy.1 a b y.2⟩
  · filter_upwards [good] with t ht
    by_cases h : t = 0
    · rw [h, zero]; exact seed.compatible
    intro a b z a' b' z' he
    have eq : skySpinChart a b z = skySpinChart a' b' z' :=
      Quotient.sound (s := skySpinSetoid) he
    simp only [Q, ite_eq_right h, eq]
    exact ht.2 _ _ _ (inside _) (inside _)
  · intro i a b z hz
    refine ⟨germ 0 read i a b z hz, ?_⟩
    intro v
    have e : (fun t => atlasCoord seed.phi (Q t a b z) (A i)) =ᶠ[𝓝 (0 : MPt)]
        fun t => q t i (skySpinChart a b z) := read.mono fun _ h => (h i a b z hz).2
    unfold skyKod
    rw [e.fderiv_eq, (read.self_of_nhds i a b z hz).2]

end ProjectiveTwistorEinsteinGerms.Cards
