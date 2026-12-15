module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_cousin_normalized
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_cousin_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_refined_section_zero
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

private theorem normalize_primitive {ι : Type}
    (W : Bool → ι → Set (ℂ × ℂ)) (c : Bool → ι → ι → ℂ × ℂ → ℂ)
    (v : Bool → ι → ℂ → ℂ) (x : ℂ) (r : ℝ) (raw : Bool → ι → ℂ × ℂ → ℂ)
    (hr : 0 < r) (hraw : P1DegreeOneCousinPrimitive (Metric.ball x r) W c raw)
    (hW : ∀ s i, IsOpen (W s i)) (hcover : ∀ s, ∃ i, (x,0) ∈ W s i)
    (hv : ∀ s i, DifferentiableOn ℂ (v s i) {t | (t,0) ∈ W s i})
    (hδv : ∀ s i j (t : ℂ), (t,0) ∈ W s i → (t,0) ∈ W s j →
      c s i j (t,0) = v s j t - v s i t) :
    ∃ (P : Set ℂ) (d : Bool → ι → ℂ × ℂ → ℂ), IsOpen P ∧ x ∈ P ∧
      P1DegreeOneCousinPrimitive P W c d ∧
      ∀ s i (t : ℂ), t ∈ P → (t,0) ∈ W s i → d s i (t,0) = v s i t := by
  classical
  let j (s : Bool) := (hcover s).choose
  let U (s : Bool) : Set ℂ := {t | (t,0) ∈ W s (j s)}
  let P := Metric.ball x r ∩ (U false ∩ U true)
  have openU (s : Bool) : IsOpen (U s) :=
    (hW s (j s)).preimage (continuous_id.prodMk continuous_const)
  have hP : IsOpen P := Metric.isOpen_ball.inter ((openU false).inter (openU true))
  have hx : x ∈ P := ⟨Metric.mem_ball_self hr, (hcover false).choose_spec, (hcover true).choose_spec⟩
  have hj (s : Bool) (t : ℂ) (ht : t ∈ P) : (t,0) ∈ W s (j s) := by
    cases s
    · exact ht.2.1
    · exact ht.2.2
  let b (s : Bool) (t : ℂ) := raw s (j s) (t,0) - v s (j s) t
  have hb (s : Bool) : DifferentiableOn ℂ (b s) P :=
    ((hraw.holo s (j s)).comp (differentiableOn_id.prodMk (differentiableOn_const 0))
      (fun t ht => ⟨hj s t ht, ht.1, Set.mem_univ 0⟩)).fun_sub ((hv s (j s)).mono (hj s))
  let corr (s : Bool) (p : ℂ × ℂ) := b s p.1 + p.2 * b (!s) p.1
  let d (s : Bool) (i : ι) (p : ℂ × ℂ) := raw s i p - corr s p
  have incl : P ×ˢ (Set.univ : Set ℂ) ⊆ Metric.ball x r ×ˢ Set.univ :=
    fun _ h => ⟨h.1.1, h.2⟩
  refine ⟨P, d, hP, hx, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s i
    have hf (k : Bool) : DifferentiableOn ℂ (fun p : ℂ × ℂ => b k p.1) (W s i ∩ (P ×ˢ Set.univ)) :=
      (hb k).comp differentiableOn_fst (fun _ h => h.2.1)
    exact ((hraw.holo s i).mono (Set.inter_subset_inter subset_rfl incl)).fun_sub
      ((hf s).fun_add (differentiableOn_snd.fun_mul (hf (!s))))
  · intro s i k p hp
    have eq := hraw.delta s i k p ⟨hp.1, incl hp.2⟩
    dsimp [d]
    linear_combination eq
  · intro i t z ht hz hi
    have direct : corr false (t,z) = z * corr true (t,z⁻¹) := by
      change b false t + z * b true t = z * (b true t + z⁻¹ * b false t)
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hz, one_mul, add_comm]
    change raw false i (t,z) - corr false (t,z) =
      z * (raw true i (t,z⁻¹) - corr true (t,z⁻¹))
    rw [hraw.transition i t z ht.1 hz hi, direct, mul_sub]
  · intro s i t ht hi
    have eq1 := hraw.delta s (j s) i (t,0) ⟨⟨hj s t ht, hi⟩, ht.1, Set.mem_univ 0⟩
    have eq2 := hδv s (j s) i t (hj s t ht) hi
    simp only [d, corr, b, zero_mul, add_zero]
    linear_combination eq2 - eq1

private theorem normalized_agree (hzero : T_4_2_sky_p1_one_refined_section_zero)
    {ι : Type} {P Q : Set ℂ} {W : Bool → ι → Set (ℂ × ℂ)}
    {c : Bool → ι → ι → ℂ × ℂ → ℂ} {A B : Bool → ι → ℂ × ℂ → ℂ}
    (hA : P1DegreeOneCousinPrimitive P W c A) (hB : P1DegreeOneCousinPrimitive Q W c B)
    (hW : ∀ s i, IsOpen (W s i))
    (hcoord : ∀ i (t z : ℂ), z ≠ 0 → ((t,z) ∈ W false i ↔ (t,z⁻¹) ∈ W true i))
    (t : ℂ) (htP : t ∈ P) (htQ : t ∈ Q)
    (hcover : ∀ s (z : ℂ), ∃ i, (t,z) ∈ W s i)
    (hval : ∀ s i, (t,0) ∈ W s i → A s i (t,0) = B s i (t,0)) :
    ∀ s i (z : ℂ), (t,z) ∈ W s i → A s i (t,z) = B s i (t,z) := by
  let U (s : Bool) (i : ι) : Set ℂ := {z | (t,z) ∈ W s i}
  let g (s : Bool) (i : ι) (z : ℂ) := A s i (t,z) - B s i (t,z)
  have hU (s : Bool) (i : ι) : IsOpen (U s i) :=
    (hW s i).preimage (continuous_const.prodMk continuous_id)
  have slice (s : Bool) (i : ι) : DifferentiableOn ℂ (fun z : ℂ => (t,z)) (U s i) :=
    (differentiableOn_const t).prodMk differentiableOn_id
  have hg (s : Bool) (i : ι) : DifferentiableOn ℂ (g s i) (U s i) :=
    ((hA.holo s i).comp (slice s i) (fun z h => ⟨h, htP, Set.mem_univ z⟩)).fun_sub
      ((hB.holo s i).comp (slice s i) (fun z h => ⟨h, htQ, Set.mem_univ z⟩))
  have local_eq (s : Bool) (i j : ι) (z : ℂ) (hz : z ∈ U s i ∩ U s j) : g s i z = g s j z := by
    have ha := hA.delta s i j (t,z) ⟨hz, htP, Set.mem_univ z⟩
    have hb := hB.delta s i j (t,z) ⟨hz, htQ, Set.mem_univ z⟩
    dsimp [g]
    linear_combination ha - hb
  have trans (i : ι) (z : ℂ) (hz : z ≠ 0) (hm : z ∈ U false i) :
      g false i z = z * g true i z⁻¹ := by
    dsimp [g]
    rw [hA.transition i t z htP hz hm, hB.transition i t z htQ hz hm, mul_sub]
  have at_zero (s : Bool) (i : ι) (hi : (0 : ℂ) ∈ U s i) : g s i 0 = 0 :=
    sub_eq_zero.mpr (hval s i hi)
  exact fun s i z hz => sub_eq_zero.mp
    (hzero ι U g hU hcover (fun i z hz => hcoord i t z hz) hg local_eq trans at_zero s i z hz)

theorem S_4_2_sky_p1_one_cousin_normalized_v1 (hloc : T_4_2_sky_p1_one_cousin_local)
    (hzero : T_4_2_sky_p1_one_refined_section_zero) : T_4_2_sky_p1_one_cousin_normalized := by
  classical
  intro ι W c v hW hcoord hcover hc hsum htrans hv hδv
  have near (x : ℂ) : ∃ (P : Set ℂ) (d : Bool → ι → ℂ × ℂ → ℂ), IsOpen P ∧ x ∈ P ∧
      P1DegreeOneCousinPrimitive P W c d ∧
      ∀ s i (t : ℂ), t ∈ P → (t,0) ∈ W s i → d s i (t,0) = v s i t := by
    obtain ⟨r, raw, hr, hraw⟩ := hloc ℂ ι W c x hW hcoord (fun s => hcover s x) hc hsum htrans
    exact normalize_primitive W c v x r raw hr hraw hW (fun s => hcover s x 0) hv hδv
  choose U A hU hself hA hval using near
  let d (s : Bool) (i : ι) (p : ℂ × ℂ) := A p.1 s i p
  have nearby_eq (x : ℂ) (s : Bool) (i : ι) (p : ℂ × ℂ)
      (hp : p ∈ W s i) (hx : p.1 ∈ U x) : d s i p = A x s i p :=
    normalized_agree hzero (hA p.1) (hA x) hW hcoord p.1 (hself p.1) hx
      (fun s => hcover s p.1) (fun s i hi =>
        (hval p.1 s i p.1 (hself p.1) hi).trans ((hval x s i p.1 hx hi).symm)) s i p.2 hp
  refine ⟨d, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s i p hp
    have n := ((hW s i).inter ((hU p.1).prod isOpen_univ)).mem_nhds
      (show p ∈ W s i ∩ (U p.1 ×ˢ Set.univ) from ⟨hp.1, hself p.1, Set.mem_univ p.2⟩)
    have eq : d s i =ᶠ[𝓝 p] A p.1 s i := by
      filter_upwards [n] with q hq
      exact nearby_eq p.1 s i q hq.1 hq.2.1
    exact ((((hA p.1).holo s i).differentiableAt n).congr_of_eventuallyEq eq).differentiableWithinAt
  · intro s i j p hp
    exact (hA p.1).delta s i j p ⟨hp.1, hself p.1, Set.mem_univ p.2⟩
  · intro i t z _ hz hi
    exact (hA t).transition i t z (hself t) hz hi
  · intro s i t hi
    exact hval t s i t (hself t) hi

end ProjectiveTwistorEinsteinGerms.Cards
