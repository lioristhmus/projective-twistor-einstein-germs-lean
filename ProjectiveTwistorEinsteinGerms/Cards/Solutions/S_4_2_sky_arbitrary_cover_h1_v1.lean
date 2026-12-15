module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_arbitrary_cover_h1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_cousin_global
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_refined_section_zero
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem solve_second_negative (hglobal : T_4_2_sky_p1_cousin_global)
    (hzero : T_4_2_sky_p1_refined_section_zero) (ι : Type) (a : ℤ)
    (W : Bool → Bool → ι → Set (ℂ × ℂ)) (c : Bool → Bool → ι → ι → ℂ × ℂ → ℂ)
    (hW : ∀ u s i, IsOpen (W u s i))
    (hcover : ∀ u s (t z : ℂ), ∃ i, (t,z) ∈ W u s i)
    (hcoordZ : ∀ u i (t z : ℂ), z ≠ 0 → ((t,z) ∈ W u false i ↔ (t,z⁻¹) ∈ W u true i))
    (hcoordT : ∀ s i (t z : ℂ), t ≠ 0 → ((t,z) ∈ W false s i ↔ (t⁻¹,z) ∈ W true s i))
    (hc : ∀ u s i j, DifferentiableOn ℂ (c u s i j) (W u s i ∩ W u s j))
    (hsum : ∀ u s i j k, ∀ p ∈ W u s i ∩ W u s j ∩ W u s k,
      c u s i j p + c u s j k p = c u s i k p)
    (htransZ : ∀ u i j (t z : ℂ), z ≠ 0 → (t,z) ∈ W u false i → (t,z) ∈ W u false j →
      c u false i j (t,z) = z⁻¹ * c u true i j (t,z⁻¹))
    (htransT : ∀ s i j (t z : ℂ), t ≠ 0 → (t,z) ∈ W false s i → (t,z) ∈ W false s j →
      c false s i j (t,z) = t ^ a * c true s i j (t⁻¹,z)) :
    ∃ d : Bool → Bool → ι → ℂ × ℂ → ℂ,
      (∀ u s i, DifferentiableOn ℂ (d u s i) (W u s i)) ∧
      (∀ u s i j, ∀ p ∈ W u s i ∩ W u s j, c u s i j p = d u s j p - d u s i p) ∧
      (∀ u i (t z : ℂ), z ≠ 0 → (t,z) ∈ W u false i →
        d u false i (t,z) = z⁻¹ * d u true i (t,z⁻¹)) ∧
      (∀ s i (t z : ℂ), t ≠ 0 → (t,z) ∈ W false s i →
        d false s i (t,z) = t ^ a * d true s i (t⁻¹,z)) := by
  classical
  have exists_d (u : Bool) := hglobal ℂ ι Set.univ (W u) (c u) isOpen_univ (hW u) (hcoordZ u)
    (fun s t _ => hcover u s t) (hc u) (hsum u) (htransZ u)
  choose d hd using exists_d
  have holo (u s : Bool) (i : ι) : DifferentiableOn ℂ (d u s i) (W u s i) :=
    ((hd u).holo s i).mono (fun p hp => ⟨hp, Set.mem_univ p.1, Set.mem_univ p.2⟩)
  have delta (u s : Bool) (i j : ι) (p : ℂ × ℂ) (hp : p ∈ W u s i ∩ W u s j) :
      c u s i j p = d u s j p - d u s i p :=
    (hd u).delta s i j p ⟨hp, Set.mem_univ p.1, Set.mem_univ p.2⟩
  have transZ (u : Bool) (i : ι) (t z : ℂ) (hz : z ≠ 0) (hp : (t,z) ∈ W u false i) :
      d u false i (t,z) = z⁻¹ * d u true i (t,z⁻¹) :=
    (hd u).transition i t z (Set.mem_univ t) hz hp
  refine ⟨d, holo, delta, transZ, ?_⟩
  intro s i t z ht hp
  let U (s : Bool) (i : ι) : Set ℂ := {w | (t,w) ∈ W false s i}
  let g (s : Bool) (i : ι) (w : ℂ) := d false s i (t,w) - t ^ a * d true s i (t⁻¹,w)
  have hU (s : Bool) (i : ι) : IsOpen (U s i) :=
    (hW false s i).preimage (continuous_const.prodMk continuous_id)
  have hg (s : Bool) (i : ι) : DifferentiableOn ℂ (g s i) (U s i) := by
    have dn : DifferentiableOn ℂ (fun w : ℂ => d false s i (t,w)) (U s i) :=
      (holo false s i).comp ((differentiableOn_const t).prodMk differentiableOn_id) (fun _ hw => hw)
    have ds : DifferentiableOn ℂ (fun w : ℂ => d true s i (t⁻¹,w)) (U s i) :=
      (holo true s i).comp ((differentiableOn_const t⁻¹).prodMk differentiableOn_id)
        (fun w hw => (hcoordT s i t w ht).mp hw)
    exact dn.fun_sub ((differentiableOn_const (t ^ a)).fun_mul ds)
  have local_eq (s : Bool) (i j : ι) (w : ℂ) (hw : w ∈ U s i ∩ U s j) :
      g s i w = g s j w := by
    have dn := delta false s i j (t,w) ⟨hw.1, hw.2⟩
    have ds := delta true s i j (t⁻¹,w)
      ⟨(hcoordT s i t w ht).mp hw.1, (hcoordT s j t w ht).mp hw.2⟩
    have he := htransT s i j t w ht hw.1 hw.2
    dsimp [g]
    linear_combination dn - t ^ a * ds - he
  have tw (i : ι) (w : ℂ) (hw : w ≠ 0) (hi : w ∈ U false i) :
      g false i w = w⁻¹ * g true i w⁻¹ := by
    dsimp [g]
    rw [transZ false i t w hw hi, transZ true i t⁻¹ w hw ((hcoordT false i t w ht).mp hi)]
    ring
  exact sub_eq_zero.mp <| hzero ι U g hU (fun s w => hcover false s t w)
    (fun i w hw => hcoordZ false i t w hw) hg local_eq tw s i z hp

theorem S_4_2_sky_arbitrary_cover_h1_v1 (hglobal : T_4_2_sky_p1_cousin_global)
    (hzero : T_4_2_sky_p1_refined_section_zero) : T_4_2_sky_arbitrary_cover_h1 := by
  intro ι a b W c hdeg hW hcover hcoordZ hcoordT hc hsum htransZ htransT
  rcases hdeg with h | h
  · subst a
    let W' (u s : Bool) (i : ι) : Set (ℂ × ℂ) := {p | (p.2,p.1) ∈ W s u i}
    let c' (u s : Bool) (i j : ι) (p : ℂ × ℂ) := c s u i j (p.2,p.1)
    have sw (V : Set (ℂ × ℂ)) : DifferentiableOn ℂ (fun p : ℂ × ℂ => (p.2,p.1)) V :=
      differentiableOn_snd.prodMk differentiableOn_fst
    obtain ⟨d, hd, hdd, hdZ, hdT⟩ := solve_second_negative hglobal hzero ι b W' c'
      (fun u s i => (hW s u i).preimage (continuous_snd.prodMk continuous_fst))
      (fun u s t z => hcover s u z t)
      (fun u i t z hz => hcoordT u i z t hz)
      (fun s i t z ht => hcoordZ s i z t ht)
      (fun u s i j => (hc s u i j).comp (sw _) (fun _ hp => hp))
      (fun u s i j k p hp => hsum s u i j k (p.2,p.1) hp)
      (fun u i j t z hz hp hq => by
        simpa only [c', zpow_neg_one] using htransT u i j z t hz hp hq)
      (fun s i j t z ht hp hq => htransZ s i j z t ht hp hq)
    refine ⟨fun u s i p => d s u i (p.2,p.1), ?_, ?_, ?_, ?_⟩
    · exact fun u s i => (hd s u i).comp (sw _) (fun p hp => hp)
    · exact fun u s i j p hp => hdd s u i j (p.2,p.1) hp
    · exact fun u i t z hz hp => hdT u i z t hz hp
    · intro s i t z ht hp
      simpa only [zpow_neg_one] using hdZ s i z t ht hp
  · subst b
    have htransZ' : ∀ u i j (t z : ℂ), z ≠ 0 → (t,z) ∈ W u false i → (t,z) ∈ W u false j →
        c u false i j (t,z) = z⁻¹ * c u true i j (t,z⁻¹) := by
      simpa only [zpow_neg_one] using htransZ
    simpa only [zpow_neg_one] using solve_second_negative hglobal hzero ι a W c
      hW hcover hcoordZ hcoordT hc hsum htransZ' htransT

end ProjectiveTwistorEinsteinGerms.Cards
