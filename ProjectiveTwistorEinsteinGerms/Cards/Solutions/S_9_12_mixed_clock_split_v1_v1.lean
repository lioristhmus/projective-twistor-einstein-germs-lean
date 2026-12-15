module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_clock_split_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_cousin_global
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_refined_section_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Express each disc in both affine coordinates. Split the cocycle on this
cover and use the vanishing of degree minus one sections on each fiber. -/
theorem S_9_12_mixed_clock_split_v1_v1
    (hcousin : T_4_2_sky_p1_cousin_global)
    (hzero : T_4_2_sky_p1_refined_section_zero)
    (hosgood : T_holo_osgood) : T_9_12_mixed_clock_split_v1 := by
  intro E _ _ _ P R F U A hP hR hF
  let X := {v : ℂ | v ≠ 0 ∧ v⁻¹ ∈ U}
  let V (s i : Bool) := if s = i then U else X
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hX : IsOpen X := by
    have hR0 := zero_lt_one.trans hR
    have e : X = {v : ℂ | R⁻¹ < ‖v‖} := by
      ext v
      change (v ≠ 0 ∧ ‖v⁻¹‖ < R) ↔ R⁻¹ < ‖v‖
      rw [norm_inv]
      constructor
      · exact fun h => (inv_lt_comm₀ (norm_pos_iff.mpr h.1) hR0).mp h.2
      · intro h
        have hv := (inv_pos.mpr hR0).trans h
        exact ⟨norm_pos_iff.mp hv, (inv_lt_comm₀ hv hR0).mpr h⟩
    rw [e]
    exact isOpen_lt continuous_const continuous_norm
  have hV (s i : Bool) : IsOpen (V s i) := by
    unfold V
    split
    · exact hU
    · exact hX
  have hcover (s : Bool) (v : ℂ) : ∃ i, v ∈ V s i := by
    by_cases hv : ‖v‖ < R
    · exact ⟨s, by simpa only [V, ite_eq_left rfl] using (show v ∈ U from hv)⟩
    have h := hR.trans_le (le_of_not_gt hv)
    have hx : v ∈ X := ⟨norm_pos_iff.mp (zero_lt_one.trans h), by
      change ‖v⁻¹‖ < R
      rw [norm_inv]
      exact (inv_lt_one_of_one_lt₀ h).trans hR⟩
    exact ⟨!s, by cases s <;> exact hx⟩
  have hcoord (i : Bool) (v : ℂ) (hv : v ≠ 0) : v ∈ V false i ↔ v⁻¹ ∈ V true i := by
    cases i
    · change v ∈ U ↔ v⁻¹ ≠ 0 ∧ (v⁻¹)⁻¹ ∈ U
      rw [inv_inv, and_iff_right (inv_ne_zero hv)]
    · change (v ≠ 0 ∧ v⁻¹ ∈ U) ↔ v⁻¹ ∈ U
      exact and_iff_right hv
  -- The cocycle is a formal difference. Its off-diagonal values are
  -- holomorphic on the overlap, with no extension of F to a pole.
  let W (s i : Bool) := P ×ˢ V s i
  let B (s : Bool) (p : E × ℂ) := if s then p.2⁻¹ * F (p.1,p.2⁻¹) else F p
  let b (s i : Bool) (p : E × ℂ) := if i then B s p else 0
  let c (s i j : Bool) (p : E × ℂ) := b s j p - b s i p
  have hB (s : Bool) : DifferentiableOn ℂ (B s) (P ×ˢ A) := by
    cases s
    · exact hF
    have hi : DifferentiableOn ℂ (fun p : E × ℂ => p.2⁻¹) (P ×ˢ A) := by
      have hn (p : E × ℂ) (hp : p ∈ P ×ˢ A) : p.2 ≠ 0 := hp.2.1
      simpa [Pi.inv_def] using differentiableOn_snd.inv hn
    have hm : Set.MapsTo (fun p : E × ℂ => (p.1,p.2⁻¹)) (P ×ˢ A) (P ×ˢ A) :=
      fun p hp => ⟨hp.1, inv_ne_zero hp.2.1, hp.2.2.2, by
        change (p.2⁻¹)⁻¹ ∈ U
        rw [inv_inv]
        exact hp.2.2.1⟩
    exact hi.fun_mul (hF.comp (differentiableOn_fst.prodMk hi) hm)
  have hc (s i j : Bool) : DifferentiableOn ℂ (c s i j) (W s i ∩ W s j) := by
    by_cases hij : i = j
    · subst j
      simp only [c, sub_self]
      exact differentiableOn_const _
    have sub : W s i ∩ W s j ⊆ P ×ˢ A := by
      intro p hp
      have hx : p.2 ∈ U ∩ X := by
        have he : p.2 ∈ V s i ∩ V s j := ⟨hp.1.2, hp.2.2⟩
        cases s <;> cases i <;> cases j <;> first | contradiction | exact he | exact ⟨he.2, he.1⟩
      exact ⟨hp.1.1, hx.2.1, hx.1, hx.2.2⟩
    have hb (k : Bool) : DifferentiableOn ℂ (b s k) (W s i ∩ W s j) := by
      cases k
      · exact differentiableOn_const _
      · exact (hB s).mono sub
    exact (hb j).fun_sub (hb i)
  have htr (i j : Bool) (t : E) (v : ℂ) (hv : v ≠ 0)
      (_ : (t,v) ∈ W false i) (_ : (t,v) ∈ W false j) :
      c false i j (t,v) = v⁻¹ * c true i j (t,v⁻¹) := by
    have hb (k : Bool) : b false k (t,v) = v⁻¹ * b true k (t,v⁻¹) := by
      cases k
      · exact (mul_zero _).symm
      · change F (t,v) = v⁻¹ * ((v⁻¹)⁻¹ * F (t,(v⁻¹)⁻¹))
        rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
    unfold c
    rw [mul_sub, hb i, hb j]
  obtain ⟨d, hd⟩ := hcousin E Bool P W c hP (fun s i => hP.prod (hV s i))
    (fun i _ v hv => and_congr_right fun _ => hcoord i v hv)
    (fun s _ ht v => (hcover s v).imp fun _ hi => ⟨ht, hi⟩) hc
    (fun _ _ _ _ _ _ => by unfold c; rw [add_comm, sub_add_sub_cancel]) htr
  let g (i : Bool) := d i i
  have hg (i : Bool) : DifferentiableOn ℂ (g i) (P ×ˢ U) := by
    apply (hd.holo i i).mono
    intro p hp
    exact ⟨⟨hp.1, by simpa only [V, ite_eq_left rfl] using hp.2⟩, hp.1, Set.mem_univ _⟩
  have hsplit (t : E) (ht : t ∈ P) (v : ℂ) (hv : v ∈ A) :
      v⁻¹ * g true (t,v⁻¹) - g false (t,v) = F (t,v) := by
    have hx : (t,v) ∈ W false true := ⟨ht, hv.1, hv.2.2⟩
    have e := hd.delta false false true (t,v)
      ⟨⟨⟨ht, hv.2.1⟩, hx⟩, ht, Set.mem_univ v⟩
    change F (t,v) - 0 = d false true (t,v) - d false false (t,v) at e
    rw [sub_zero, hd.transition true t v ht hv.1 hx] at e
    exact e.symm
  refine ⟨g, fun i => hosgood _ _ _ (hP.prod hU) (hg i), hsplit, ?_⟩
  intro t ht h hh heq
  let f (i : Bool) (v : ℂ) := h i v - g i (t,v)
  have hf (i : Bool) : DifferentiableOn ℂ (f i) U := by
    have hinc : DifferentiableOn ℂ (fun v : ℂ => (t,v)) U :=
      (differentiableOn_const t).prodMk differentiableOn_id
    exact (hh i).fun_sub ((hg i).comp hinc (fun _ hv => ⟨ht, hv⟩))
  have hglue (v : ℂ) (hv : v ∈ A) : f false v = v⁻¹ * f true v⁻¹ := by
    unfold f
    linear_combination hsplit t ht v hv - heq v hv
  -- Read the difference of the two splittings in either frame, including
  -- the part of each disc outside the other one.
  let r (s i : Bool) (v : ℂ) := if s = i then f i v else v⁻¹ * f i v⁻¹
  have hr (s i : Bool) : DifferentiableOn ℂ (r s i) (V s i) := by
    by_cases e : s = i
    · simpa only [V, r, ite_eq_left e] using hf i
    simp only [V, r, ite_eq_right e]
    have hi : DifferentiableOn ℂ (fun v : ℂ => v⁻¹) X := by
      have hn (v : ℂ) (hv : v ∈ X) : v ≠ 0 := hv.1
      simpa [Pi.inv_def] using differentiableOn_id.inv hn
    exact hi.fun_mul ((hf i).comp hi (fun _ hv => hv.2))
  have he (s : Bool) (v : ℂ) (h0 : v ∈ V s false) (h1 : v ∈ V s true) :
      r s false v = r s true v := by
    cases s
    · exact hglue v ⟨h1.1, h0, h1.2⟩
    · have e := hglue v⁻¹ ⟨inv_ne_zero h0.1, h0.2, by rw [inv_inv]; exact h1⟩
      change v⁻¹ * f false v⁻¹ = f true v
      rw [e, inv_inv, ← mul_assoc, inv_mul_cancel₀ h0.1, one_mul]
  have agree (s i j : Bool) (v : ℂ) (hv : v ∈ V s i ∩ V s j) :
      r s i v = r s j v := by
    cases i <;> cases j
    · rfl
    · exact he s v hv.1 hv.2
    · exact (he s v hv.2 hv.1).symm
    · rfl
  have trans (i : Bool) (v : ℂ) (hv : v ≠ 0) (_ : v ∈ V false i) :
      r false i v = v⁻¹ * r true i v⁻¹ := by
    cases i
    · change f false v = v⁻¹ * ((v⁻¹)⁻¹ * f false (v⁻¹)⁻¹)
      rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
    · rfl
  intro i v hv
  have hm : v ∈ V i i := by simpa only [V, ite_eq_left rfl] using hv
  have hz := hzero Bool V r hV hcover hcoord hr agree trans i i v hm
  simpa only [r, ite_eq_left rfl, f, sub_eq_zero] using hz

end ProjectiveTwistorEinsteinGerms.Cards
