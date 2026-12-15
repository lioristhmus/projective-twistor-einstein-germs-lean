module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_cousin_global
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_cousin_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_refined_section_zero
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

private theorem primitive_agree_at (h0 : T_4_2_sky_p1_refined_section_zero)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P Q : Set E}
    {W : Bool → ι → Set (E × ℂ)} {c : Bool → ι → ι → E × ℂ → ℂ}
    {A B : Bool → ι → E × ℂ → ℂ}
    (han : P1MinusOneCousinPrimitive P W c A) (hbn : P1MinusOneCousinPrimitive Q W c B)
    (hW : ∀ s i, IsOpen (W s i))
    (hcoord : ∀ i (t : E) (z : ℂ), z ≠ 0 → ((t,z) ∈ W false i ↔ (t,z⁻¹) ∈ W true i))
    (t : E) (htP : t ∈ P) (htQ : t ∈ Q) (hcover : ∀ s (z : ℂ), ∃ i, (t,z) ∈ W s i) :
    ∀ s i (z : ℂ), (t,z) ∈ W s i → A s i (t,z) = B s i (t,z) := by
  let U (s : Bool) (i : ι) : Set ℂ := {z | (t,z) ∈ W s i}
  let g (s : Bool) (i : ι) (z : ℂ) := A s i (t,z) - B s i (t,z)
  have hU (s : Bool) (i : ι) : IsOpen (U s i) :=
    (hW s i).preimage (continuous_const.prodMk continuous_id)
  have slice (s : Bool) (i : ι) : DifferentiableOn ℂ (fun z : ℂ => (t,z)) (U s i) :=
    (differentiableOn_const t).prodMk differentiableOn_id
  have hg (s : Bool) (i : ι) : DifferentiableOn ℂ (g s i) (U s i) :=
    ((han.holo s i).comp (slice s i) (fun z h => ⟨h, htP, Set.mem_univ z⟩)).fun_sub
      ((hbn.holo s i).comp (slice s i) (fun z h => ⟨h, htQ, Set.mem_univ z⟩))
  have local_eq (s : Bool) (i j : ι) (z : ℂ) (hz : z ∈ U s i ∩ U s j) : g s i z = g s j z := by
    have ha := han.delta s i j (t,z) ⟨hz, htP, Set.mem_univ z⟩
    have hb := hbn.delta s i j (t,z) ⟨hz, htQ, Set.mem_univ z⟩
    dsimp [g]
    linear_combination ha - hb
  have trans (i : ι) (z : ℂ) (hz : z ≠ 0) (hm : z ∈ U false i) :
      g false i z = z⁻¹ * g true i z⁻¹ := by
    dsimp [g]
    rw [han.transition i t z htP hz hm, hbn.transition i t z htQ hz hm, mul_sub]
  exact fun s i z hz => sub_eq_zero.mp
    (h0 ι U g hU hcover (fun i z hz => hcoord i t z hz) hg local_eq trans s i z hz)

theorem S_4_2_sky_p1_cousin_global_v1 (hloc : T_4_2_sky_p1_cousin_local)
    (hzero : T_4_2_sky_p1_refined_section_zero) : T_4_2_sky_p1_cousin_global := by
  classical
  intro E _ _ _ ι P W c hP hW hcoord hcover hc hsum htrans
  have near (t : P) : ∃ (r : ℝ) (d : Bool → ι → E × ℂ → ℂ), 0 < r ∧
      P1MinusOneCousinPrimitive (Metric.ball t.val r) W c d :=
    hloc E ι W c t.val hW hcoord (fun s => hcover s t.val t.property) hc hsum htrans
  choose r d hr hd using near
  let A (s : Bool) (i : ι) (p : E × ℂ) := if ht : p.1 ∈ P then d ⟨p.1, ht⟩ s i p else 0
  have local_eq (t : P) (s : Bool) (i : ι) (p : E × ℂ)
      (hp : p ∈ W s i) (ht : p.1 ∈ P) (hx : p.1 ∈ Metric.ball t.val (r t)) :
      A s i p = d t s i p := by
    rw [show A s i p = d ⟨p.1, ht⟩ s i p from dite_eq_left ht]
    exact primitive_agree_at hzero (hd ⟨p.1, ht⟩) (hd t) hW hcoord p.1
      (Metric.mem_ball_self (hr ⟨p.1, ht⟩)) hx (fun s => hcover s p.1 ht) s i p.2 hp
  refine ⟨A, ⟨?_, ?_, ?_⟩⟩
  · intro s i p hp
    let t : P := ⟨p.1, hp.2.1⟩
    have n := ((hW s i).inter (hP.prod isOpen_univ)).mem_nhds hp
    have n' := ((hW s i).inter (Metric.isOpen_ball.prod isOpen_univ)).mem_nhds
      (show p ∈ W s i ∩ (Metric.ball t.val (r t) ×ˢ Set.univ) from
        ⟨hp.1, Metric.mem_ball_self (hr t), Set.mem_univ p.2⟩)
    have heq : A s i =ᶠ[𝓝 p] d t s i := by
      filter_upwards [n, n'] with q hq hq'
      exact local_eq t s i q hq.1 hq.2.1 hq'.2.1
    exact ((((hd t).holo s i).differentiableAt n').congr_of_eventuallyEq heq).differentiableWithinAt
  · intro s i j p hp
    let t : P := ⟨p.1, hp.2.1⟩
    simpa only [A, dite_eq_left hp.2.1] using
      (hd t).delta s i j p ⟨hp.1, Metric.mem_ball_self (hr t), Set.mem_univ p.2⟩
  · intro i t z ht hz hw
    let t' : P := ⟨t, ht⟩
    simpa only [A, dite_eq_left ht] using
      (hd t').transition i t z (Metric.mem_ball_self (hr t')) hz hw

end ProjectiveTwistorEinsteinGerms.Cards
