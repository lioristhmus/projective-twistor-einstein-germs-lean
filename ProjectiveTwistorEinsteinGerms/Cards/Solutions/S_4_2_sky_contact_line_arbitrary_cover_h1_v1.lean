module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_contact_line_arbitrary_cover_h1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_cousin_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_refined_section_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_cousin_normalized
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem solve_base (hloc : T_4_2_sky_p1_one_cousin_local)
    (ι : Type) (U : Bool → ι → Set ℂ) (e : Bool → ι → ι → ℂ → ℂ)
    (hU : ∀ s i, IsOpen (U s i)) (hcover : ∀ s t, ∃ i, t ∈ U s i)
    (hcoord : ∀ i (t : ℂ), t ≠ 0 → (t ∈ U false i ↔ t⁻¹ ∈ U true i))
    (he : ∀ s i j, DifferentiableOn ℂ (e s i j) (U s i ∩ U s j))
    (hsum : ∀ s i j k, ∀ t ∈ U s i ∩ U s j ∩ U s k, e s i j t + e s j k t = e s i k t)
    (htrans : ∀ i j (t : ℂ), t ≠ 0 → t ∈ U false i → t ∈ U false j →
      e false i j t = t * e true i j t⁻¹) :
    ∃ v : Bool → ι → ℂ → ℂ,
      (∀ s i, DifferentiableOn ℂ (v s i) (U s i)) ∧
      (∀ s i j, ∀ t ∈ U s i ∩ U s j, e s i j t = v s j t - v s i t) ∧
      (∀ i (t : ℂ), t ≠ 0 → t ∈ U false i → v false i t = t * v true i t⁻¹) := by
  let W (s : Bool) (i : ι) : Set (ℂ × ℂ) := {p | p.2 ∈ U s i}
  let c (s : Bool) (i j : ι) (p : ℂ × ℂ) := e s i j p.2
  obtain ⟨r, d, hr, hd⟩ := hloc ℂ ι W c 0 (fun s i => (hU s i).preimage continuous_snd)
    (fun i _ t ht => hcoord i t ht) hcover
    (fun s i j => (he s i j).comp differentiableOn_snd (fun _ hp => hp))
    (fun s i j k p hp => hsum s i j k p.2 hp) (fun i j _ t ht hi hj => htrans i j t ht hi hj)
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  refine ⟨fun s i t => d s i (0,t), ?_, ?_, ?_⟩
  · intro s i
    exact (hd.holo s i).comp ((differentiableOn_const 0).prodMk differentiableOn_id)
      (fun t ht => ⟨ht, hzero, Set.mem_univ t⟩)
  · intro s i j t ht
    exact hd.delta s i j (0,t) ⟨ht, hzero, Set.mem_univ t⟩
  · intro i t ht hi
    exact hd.transition i 0 t hzero ht hi

theorem S_4_2_sky_contact_line_arbitrary_cover_h1_v1 (hloc : T_4_2_sky_p1_one_cousin_local)
    (hzero : T_4_2_sky_p1_one_refined_section_zero)
    (hnorm : T_4_2_sky_p1_one_cousin_normalized) : T_4_2_sky_contact_line_arbitrary_cover_h1 := by
  classical
  intro ι W c hW hcover hcoordZ hcoordT hc hsum htransZ htransT
  let U (s u : Bool) (i : ι) : Set ℂ := {t | (t,0) ∈ W u s i}
  let e (s u : Bool) (i j : ι) (t : ℂ) := c u s i j (t,0)
  have origin_solution (s : Bool) := solve_base hloc ι (U s) (e s)
    (fun u i => (hW u s i).preimage (continuous_id.prodMk continuous_const))
    (fun u t => hcover u s t 0) (fun i t h => hcoordT s i t 0 h)
    (fun u i j => (hc u s i j).comp (differentiableOn_id.prodMk (differentiableOn_const 0)) (fun _ h => h))
    (fun u i j k t h => hsum u s i j k (t,0) h)
    (fun i j t ht hi hj => htransT s i j t 0 ht hi hj)
  choose v hv hδv hvT using origin_solution
  have entire_solution (u : Bool) := hnorm ι (W u) (c u) (fun s => v s u)
    (hW u) (hcoordZ u) (hcover u) (hc u) (hsum u) (htransZ u)
    (fun s i => hv s u i) (fun s i j t hi hj => hδv s u i j t ⟨hi, hj⟩)
  choose d hd hval using entire_solution
  have holo (u s : Bool) (i : ι) : DifferentiableOn ℂ (d u s i) (W u s i) :=
    ((hd u).holo s i).mono (fun p hp => ⟨hp, Set.mem_univ p.1, Set.mem_univ p.2⟩)
  have delta (u s : Bool) (i j : ι) (p : ℂ × ℂ) (hp : p ∈ W u s i ∩ W u s j) :
      c u s i j p = d u s j p - d u s i p :=
    (hd u).delta s i j p ⟨hp, Set.mem_univ p.1, Set.mem_univ p.2⟩
  have transZ (u : Bool) (i : ι) (t z : ℂ) (hz : z ≠ 0) (hp : (t,z) ∈ W u false i) :
      d u false i (t,z) = z * d u true i (t,z⁻¹) :=
    (hd u).transition i t z (Set.mem_univ t) hz hp
  refine ⟨d, holo, delta, transZ, ?_⟩
  intro s i t z ht hp
  let V (s : Bool) (i : ι) : Set ℂ := {w | (t,w) ∈ W false s i}
  let g (s : Bool) (i : ι) (w : ℂ) := d false s i (t,w) - t * d true s i (t⁻¹,w)
  have hV (s : Bool) (i : ι) : IsOpen (V s i) :=
    (hW false s i).preimage (continuous_const.prodMk continuous_id)
  have hg (s : Bool) (i : ι) : DifferentiableOn ℂ (g s i) (V s i) := by
    have dn : DifferentiableOn ℂ (fun w : ℂ => d false s i (t,w)) (V s i) :=
      (holo false s i).comp ((differentiableOn_const t).prodMk differentiableOn_id) (fun _ hw => hw)
    have ds : DifferentiableOn ℂ (fun w : ℂ => d true s i (t⁻¹,w)) (V s i) :=
      (holo true s i).comp ((differentiableOn_const t⁻¹).prodMk differentiableOn_id)
        (fun w hw => (hcoordT s i t w ht).mp hw)
    exact dn.fun_sub ((differentiableOn_const t).fun_mul ds)
  have local_eq (s : Bool) (i j : ι) (w : ℂ) (hw : w ∈ V s i ∩ V s j) :
      g s i w = g s j w := by
    have dn := delta false s i j (t,w) ⟨hw.1, hw.2⟩
    have ds := delta true s i j (t⁻¹,w)
      ⟨(hcoordT s i t w ht).mp hw.1, (hcoordT s j t w ht).mp hw.2⟩
    have he := htransT s i j t w ht hw.1 hw.2
    dsimp [g]
    linear_combination dn - t * ds - he
  have tw (i : ι) (w : ℂ) (hw : w ≠ 0) (hi : w ∈ V false i) :
      g false i w = w * g true i w⁻¹ := by
    dsimp [g]
    rw [transZ false i t w hw hi, transZ true i t⁻¹ w hw ((hcoordT false i t w ht).mp hi)]
    ring
  have at_zero (s : Bool) (i : ι) (hi : (0 : ℂ) ∈ V s i) : g s i 0 = 0 := by
    dsimp [g]
    rw [hval false s i t hi, hval true s i t⁻¹ ((hcoordT s i t 0 ht).mp hi), hvT s i t ht hi, sub_self]
  exact sub_eq_zero.mp <| hzero ι V g hV (fun s w => hcover false s t w)
    (fun i w hw => hcoordZ false i t w hw) hg local_eq tw at_zero s i z hp

end ProjectiveTwistorEinsteinGerms.Cards
