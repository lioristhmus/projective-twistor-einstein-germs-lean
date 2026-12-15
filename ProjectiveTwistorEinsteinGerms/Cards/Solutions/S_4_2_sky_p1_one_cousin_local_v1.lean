module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_cousin_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_two_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_zero_class
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_holo
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

private theorem local_inv_ball {R : ℝ} {z : ℂ} (hR : 0 < R) (hz : R⁻¹ < ‖z‖) :
    ‖z⁻¹‖ < R := by
  rw [norm_inv]
  exact (inv_lt_comm₀ ((inv_pos.mpr hR).trans hz) hR).mpr hz

private theorem local_inv_outer {R : ℝ} {z : ℂ} (hR : 0 < R) (hz : 0 < ‖z‖)
    (h : ‖z‖ < R) : R⁻¹ < ‖z⁻¹‖ := by
  rw [norm_inv]
  exact (inv_lt_inv₀ hR hz).mpr h

private theorem patch_extend {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : Set E} (hP : IsOpen P) (R : ℝ) (hR : 1 < R)
    (W : Bool → ι → Set (E × ℂ)) (c : Bool → ι → ι → E × ℂ → ℂ)
    (g : Bool → ι → E × ℂ → ℂ)
    (hW : ∀ s i, IsOpen (W s i))
    (hCoord : ∀ i (t : E) (z : ℂ), z ≠ 0 → ((t, z) ∈ W false i ↔ (t, z⁻¹) ∈ W true i))
    (hc : ∀ i j (t : E) (z : ℂ), z ≠ 0 → (t, z) ∈ W false i → (t, z) ∈ W false j →
      c false i j (t,z) = z * c true i j (t,z⁻¹))
    (hreg : ∀ s i, DifferentiableOn ℂ (g s i) (W s i ∩ (P ×ˢ Metric.ball (0 : ℂ) R)))
    (hdelta : ∀ s i j, ∀ p ∈ W s i ∩ W s j ∩ (P ×ˢ Metric.ball (0 : ℂ) R),
      c s i j p = g s j p - g s i p)
    (htrans : ∀ i (t : E) (z : ℂ), t ∈ P → R⁻¹ < ‖z‖ → ‖z‖ < R → (t,z) ∈ W false i →
      g false i (t,z) = z * g true i (t,z⁻¹)) :
    ∃ d, P1DegreeOneCousinPrimitive P W c d := by
  have hR0 := zero_lt_one.trans hR
  have hir : R⁻¹ < R := (inv_lt_one_of_one_lt₀ hR).trans hR
  let invCoord (p : E × ℂ) := (p.1, p.2⁻¹)
  have coord (s : Bool) (i : ι) (p : E × ℂ) (hn : p.2 ≠ 0) :
      p ∈ W s i ↔ invCoord p ∈ W (!s) i := by
    rcases p with ⟨t,z⟩
    cases s
    · exact hCoord i t z hn
    · simpa [invCoord] using (hCoord i t z⁻¹ (inv_ne_zero hn)).symm
  have ctwist (s : Bool) (i j : ι) (p : E × ℂ) (hn : p.2 ≠ 0)
      (hi : p ∈ W s i) (hj : p ∈ W s j) :
      c s i j p = p.2 * c (!s) i j (invCoord p) := by
    rcases p with ⟨t,z⟩
    cases s
    · exact hc i j t z hn hi hj
    · have h := hc i j t z⁻¹ (inv_ne_zero hn) ((coord true i (t,z) hn).mp hi)
          ((coord true j (t,z) hn).mp hj)
      rw [inv_inv] at h
      change c true i j (t,z) = z * c false i j (t,z⁻¹)
      rw [h, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have gtwist (s : Bool) (i : ι) (p : E × ℂ) (hp : p.1 ∈ P)
      (hl : R⁻¹ < ‖p.2‖) (hu : ‖p.2‖ < R) (hi : p ∈ W s i) :
      g s i p = p.2 * g (!s) i (invCoord p) := by
    have hn := (inv_pos.mpr hR0).trans hl
    rcases p with ⟨t,z⟩
    cases s
    · exact htrans i t z hp hl hu hi
    · have h := htrans i t z⁻¹ hp (local_inv_outer hR0 hn hu) (local_inv_ball hR0 hl)
          ((coord true i (t,z) (norm_pos_iff.mp hn)).mp hi)
      rw [inv_inv] at h
      change g true i (t,z) = z * g false i (t,z⁻¹)
      rw [h, ← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mp hn), one_mul]
  let d (s : Bool) (i : ι) (p : E × ℂ) :=
    if ‖p.2‖ < R then g s i p else p.2 * g (!s) i (invCoord p)
  refine ⟨d, ⟨?_, ?_, ?_⟩⟩
  · intro s i p hp
    by_cases hu : ‖p.2‖ < R
    · have V := (hW s i).inter (hP.prod (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)))
      have n := V.mem_nhds (show p ∈ W s i ∩ (P ×ˢ Metric.ball (0 : ℂ) R) from
        ⟨hp.1, hp.2.1, mem_ball_zero_iff.mpr hu⟩)
      apply (((hreg s i).differentiableAt n).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [n] with q hq
      simp [d, mem_ball_zero_iff.mp hq.2.2]
    · let V := W s i ∩ (P ×ˢ {z : ℂ | R⁻¹ < ‖z‖})
      have vOpen : IsOpen V := (hW s i).inter (hP.prod (isOpen_lt continuous_const continuous_norm))
      have n := vOpen.mem_nhds (show p ∈ V from ⟨hp.1, hp.2.1, hir.trans_le (le_of_not_gt hu)⟩)
      have nz (q : E × ℂ) (hq : q ∈ V) : q.2 ≠ 0 :=
        norm_pos_iff.mp ((inv_pos.mpr hR0).trans hq.2.2)
      have hi : DifferentiableOn ℂ (fun q : E × ℂ => q.2⁻¹) V := by
        simpa [Pi.inv_def] using differentiableOn_snd.inv nz
      have mm : Set.MapsTo invCoord V (W (!s) i ∩ (P ×ˢ Metric.ball (0 : ℂ) R)) :=
        fun q hq => ⟨(coord s i q (nz q hq)).mp hq.1, hq.2.1,
          mem_ball_zero_iff.mpr (local_inv_ball hR0 hq.2.2)⟩
      have hreg' := differentiableOn_snd.fun_mul ((hreg (!s) i).comp (differentiableOn_fst.prodMk hi) mm)
      apply ((hreg'.differentiableAt n).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [n] with q hq
      change d s i q = q.2 * g (!s) i (invCoord q)
      by_cases h : ‖q.2‖ < R
      · rw [show d s i q = g s i q from ite_eq_left h]
        exact gtwist s i q hq.2.1 hq.2.2 h hq.1
      · exact ite_eq_right h
  · intro s i j p hp
    by_cases hu : ‖p.2‖ < R
    · simpa [d, hu] using hdelta s i j p ⟨hp.1, hp.2.1, mem_ball_zero_iff.mpr hu⟩
    · have hl := hir.trans_le (le_of_not_gt hu)
      have nz := norm_pos_iff.mp ((inv_pos.mpr hR0).trans hl)
      have hh := hdelta (!s) i j (invCoord p)
        ⟨⟨(coord s i p nz).mp hp.1.1, (coord s j p nz).mp hp.1.2⟩, hp.2.1,
          mem_ball_zero_iff.mpr (local_inv_ball hR0 hl)⟩
      rw [ctwist s i j p nz hp.1.1 hp.1.2, hh, mul_sub]
      simp [d, hu]
  · intro i t z ht nz hi
    unfold d
    dsimp [invCoord]
    by_cases hu : ‖z‖ < R
    · by_cases hv : ‖z⁻¹‖ < R
      · rw [ite_eq_left hu, ite_eq_left hv]
        exact htrans i t z ht
          (by simpa using local_inv_outer hR0 (norm_pos_iff.mpr (inv_ne_zero nz)) hv) hu hi
      · rw [ite_eq_left hu, ite_eq_right hv, inv_inv, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
        rfl
    · rw [ite_eq_right hu, ite_eq_left (local_inv_ball hR0 (hir.trans_le (le_of_not_gt hu)))]
      rfl

theorem S_4_2_sky_p1_one_cousin_local_v1 (hC : T_cousin_p1_two_chart)
    (hZero : T_cousin_p1_zero_class) (hid : T_p1p1_cech_laurent_split_identity)
    (hhol : T_p1p1_cech_laurent_split_holo) : T_4_2_sky_p1_one_cousin_local := by
  intro E _ _ _ ι W c x₀ hW hCoord hcover hc hsum hTr
  have h3 : (1 : ℝ) < 3 := by norm_num
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h23 : (2 : ℝ) < 3 := by norm_num
  obtain ⟨r, F, b, hr, _, hF, hb, hbδ, hcross⟩ :=
    hC E ι 1 W c x₀ hW hCoord hcover hc hsum
      (by simpa only [zpow_one] using hTr) 3 h3
  let P := Metric.ball x₀ r
  let N (q : E × ℂ) := p1LaurentNorth 2 (fun z => F (q.1,z)) q.2
  let S (q : E × ℂ) := q.2 ^ 2 * p1LaurentSouth 2 (fun z => F (q.1,z)) q.2
  obtain ⟨hn, hs0⟩ := hhol E P (fun t z => F (t,z)) 2 3 Metric.isOpen_ball h2 h23 hF
  have hs : DifferentiableOn ℂ S (P ×ˢ Metric.ball (0 : ℂ) 2) :=
    (differentiableOn_snd.pow 2).fun_mul hs0
  have split (t : E) (ht : t ∈ P) (z : ℂ) (hl : (2 : ℝ)⁻¹ < ‖z‖) (hu : ‖z‖ < 2) :
      F (t,z) = z ^ (1 : ℤ) * S (t,z⁻¹) - N (t,z) := by
    have nz : z ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr (by norm_num : (0 : ℝ) < 2)).trans hl)
    rw [zpow_one]
    change F (t,z) = z * (z⁻¹ ^ 2 * p1LaurentSouth 2 (fun w => F (t,w)) z⁻¹) - N (t,z)
    rw [pow_two, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
    apply hid (fun w => F (t,w)) 2 3 h2 h23 _ z hl hu
    exact hF.comp ((differentiableOn_const t).prodMk differentiableOn_id) (fun w hw => ⟨ht, hw⟩)
  have hm : P ×ˢ Metric.ball (0 : ℂ) 2 ⊆ P ×ˢ Metric.ball (0 : ℂ) 3 :=
    Set.prod_mono subset_rfl (Metric.ball_subset_ball h23.le)
  have h32 : (3 : ℝ)⁻¹ < 2⁻¹ := by norm_num
  obtain ⟨g, hg, hgδ, hgTr⟩ := hZero E ι 1 W c x₀ r 2 F N S b hCoord hsum
    (fun s i => (hb s i).mono (Set.inter_subset_inter subset_rfl hm))
    (fun s i j q hq => hbδ s i j q ⟨hq.1, hm hq.2⟩)
    (fun i j t z ht hl hu hi hj => hcross i j t z ht (h32.trans hl) (hu.trans h23) hi hj)
    hn hs split
  obtain ⟨d, hd⟩ := patch_extend Metric.isOpen_ball 2 h2 W c g hW hCoord hTr hg hgδ
    (by simpa only [zpow_one] using hgTr)
  exact ⟨r, d, hr, hd⟩

end ProjectiveTwistorEinsteinGerms.Cards
