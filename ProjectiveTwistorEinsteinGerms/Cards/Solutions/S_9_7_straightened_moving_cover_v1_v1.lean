module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_straightened_moving_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_sky_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b1_darboux_refinement_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1a_cal_restrict_and_comp_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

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

private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma h4c1_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {u u' : Bool} {x x' : ℂ}, P1Same u x u' x' → P1Same u' x' u x := by
    intro u u' x x' h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, inv_ne_zero hx, (inv_inv x).symm⟩
  exact ⟨hs h.1, hs h.2⟩

private lemma h4c1_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q' = p1p1Coord σ τ q := by
  have h1 : (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ q'.1 = (p1p1Coord σ τ q).1 := by
    rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  have h2 : (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q'.2 = (p1p1Coord σ τ q).2 := by
    rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  exact ⟨h1.1, h2.1, Prod.ext h1.2 h2.2⟩

private lemma h4c1_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private lemma h4c1_atlas_inChart_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') a := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c1_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).1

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

/-- Open-subchart restriction of a calibrated affine object `C` along `ref : κ → ι` and open
subsets `U' a ⊆ C.U (ref a)` covering `C.Q 0` (and optionally also `C.Q x2`). -/

private lemma h4c1_atlas_graph_sep {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {j i : ι} {w0 y0 : P9Pt} (hw0 : w0 ∈ U j) (hy0 : y0 ∈ U i)
    (hne : ¬ AtlasSame O phi (j, w0) (i, y0)) :
    ∃ ε > 0, ∀ w ∈ Metric.ball w0 ε, ∀ y ∈ Metric.ball y0 ε, ¬ AtlasSame O phi (j, w) (i, y) := by
  by_contra h
  push Not at h
  have hSeq : ∀ n : ℕ, ∃ w : P9Pt, w ∈ Metric.ball w0 (1 / ((n : ℝ) + 1)) ∧
      ∃ y ∈ Metric.ball y0 (1 / ((n : ℝ) + 1)), AtlasSame O phi (j, w) (i, y) := fun n =>
    h (1 / ((n : ℝ) + 1)) (by positivity)
  choose ws hws ys hys hSame using hSeq
  have hTend_w : Tendsto ws atTop (𝓝 w0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_trans (Metric.mem_ball.mp (hws n)) ?_⟩
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hn 1
    exact lt_of_le_of_lt hle hN
  have hTend_y : Tendsto (fun n => phi j i (ws n)) atTop (𝓝 y0) := by
    have hEq : (fun n => phi j i (ws n)) = ys := funext fun n => (hSame n).2
    rw [hEq, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_trans (Metric.mem_ball.mp (hys n)) ?_⟩
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hn 1
    exact lt_of_le_of_lt hle hN
  exact hne (hAt.2.2.2.2.2.2.2 j i w0 hw0 y0 hy0 ⟨ws, fun n => (hSame n).1, hTend_w, hTend_y⟩)

/-- The image of a compact subset `K_z ⊆ ℂ × ℂ` under `Q x0 ab1 ab2` in chart `i` is relatively
closed in `U i` (its complement in `U i` is open). -/

private lemma h4c1_p1p1_image_rel_closed {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {W_hol : Set MPt} {x0 : MPt} (hx0 : x0 ∈ W_hol)
    (ab1 ab2 : Bool)
    (hQ_hol : IsAtlasHolOn O phi (W_hol ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 ab1 ab2 y.2))
    {K_z : Set (ℂ × ℂ)} (hK_z : IsCompact K_z) (i : ι) :
    IsOpen {y ∈ U i | ∀ z ∈ K_z, ¬ AtlasSame O phi (i, y) (Q x0 ab1 ab2 z)} := by
  rw [Metric.isOpen_iff]
  intro y0 ⟨hy0U, hy0_avoid⟩
  have hloc : ∀ z ∈ K_z, ∃ ε > 0, ∃ δ > 0,
      ∀ y ∈ Metric.ball y0 ε, ∀ z' ∈ Metric.ball z δ, ¬ AtlasSame O phi (i, y) (Q x0 ab1 ab2 z') := by
    intro z hz
    obtain ⟨j, hj_in, hj_diff⟩ := hQ_hol (x0, z) ⟨hx0, trivial⟩
    have hj_at : AtlasInChart O (Q x0 ab1 ab2 z) j := hj_in.self_of_nhds
    let w0 : P9Pt := atlasCoord phi (Q x0 ab1 ab2 z) j
    have hw0U : w0 ∈ U j := (hAt.2.1 j _).2 (hAt.2.2.2.2.1 _ _ hj_at)
    have hne : ¬ AtlasSame O phi (j, w0) (i, y0) := by
      intro hS
      exact hy0_avoid z hz (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt hS)
        (h4c1_atlas_same_symm hAt ⟨hj_at, rfl⟩))
    obtain ⟨ε, hε_pos, hsep⟩ := h4c1_atlas_graph_sep hAt hw0U hy0U hne
    have hIn_z : ∀ᶠ z' in 𝓝 z, AtlasInChart O (Q x0 ab1 ab2 z') j :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hj_in
    have hMem_z : ∀ᶠ z' in 𝓝 z, atlasCoord phi (Q x0 ab1 ab2 z') j ∈ Metric.ball w0 ε :=
      (hj_diff.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds
        (Metric.ball_mem_nhds w0 hε_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hIn_z.and hMem_z)
    refine ⟨ε, hε_pos, δ, hδ_pos, fun y hy z' hz' hS => ?_⟩
    obtain ⟨hj', hw'⟩ := hδ (Metric.mem_ball.mp hz')
    exact hsep _ hw' y hy (h4c1_atlas_same_trans hAt (h4c1_atlas_same_symm hAt ⟨hj', rfl⟩)
      (h4c1_atlas_same_symm hAt hS))
  choose εf hεf δf hδf hloc_p using hloc
  obtain ⟨F, hF_cov⟩ := hK_z.elim_nhds_subcover (fun z => if h : z ∈ K_z then Metric.ball z (δf z h) else ∅)
    (fun z hz => by rw [dite_eq_left hz]; exact Metric.ball_mem_nhds z (hδf z hz))
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp (hAt.1 i) y0 hy0U
  let F' : Finset (ℂ × ℂ) := F.filter (fun z => z ∈ K_z)
  by_cases hF'_ne : F'.Nonempty
  · let r1 : ℝ := F'.inf' hF'_ne fun z => if h : z ∈ K_z then εf z h else 1
    have hr1_pos : 0 < r1 := by
      rw [Finset.lt_inf'_iff]; intro z hz
      have hzK := (Finset.mem_filter.mp hz).2
      rw [dite_eq_left hzK]; exact hεf z hzK
    refine ⟨min r0 r1, lt_min hr0_pos hr1_pos, fun y hy => ⟨hr0_sub (Metric.ball_subset_ball (min_le_left _ _) hy), ?_⟩⟩
    intro z hz
    have hmem := hF_cov.2 hz; simp only [Set.mem_iUnion] at hmem
    obtain ⟨z0, hz0F, hbz⟩ := hmem
    by_cases hz0K : z0 ∈ K_z
    · rw [dite_eq_left hz0K] at hbz
      have hz0F' : z0 ∈ F' := Finset.mem_filter.mpr ⟨hz0F, hz0K⟩
      have hle : min r0 r1 ≤ εf z0 hz0K := (min_le_right _ _).trans
        (by have := Finset.inf'_le (f := fun z => if h : z ∈ K_z then εf z h else 1) hz0F'; rwa [dite_eq_left hz0K] at this)
      exact hloc_p z0 hz0K y (Metric.ball_subset_ball hle hy) z hbz
    · simp [hz0K] at hbz
  · refine ⟨r0, hr0_pos, fun y hy => ⟨hr0_sub hy, fun z hz => ?_⟩⟩
    have hmem := hF_cov.2 hz; simp only [Set.mem_iUnion] at hmem
    obtain ⟨z0, hz0F, hbz⟩ := hmem
    by_cases hz0K : z0 ∈ K_z
    · exact absurd ⟨z0, Finset.mem_filter.mpr ⟨hz0F, hz0K⟩⟩ hF'_ne
    · simp [hz0K] at hbz

/-- Tube avoidance lemma: if a compact subset `B ⊆ U i` is disjoint from the chart-`i` image of
`Q x0 ab1 ab2 '' K_z` (`K_z` compact), then there is an open neighborhood `W ∈ 𝓝 x0` (`W ⊆ W_hol`)
such that `B` remains disjoint from `Q x ab1 ab2 '' K_z` for all `x ∈ W`. -/
private lemma h4c1_p1Phase_ne_zero (b : Bool) : h4P1Phase b ≠ 0 := by
  cases b <;> simp [h4P1Phase, Complex.I_ne_zero]


private lemma h4c1_rootTrans_ne_zero (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    h4P1RootTrans σ τ q ≠ 0 := by
  unfold h4P1RootTrans
  refine mul_ne_zero ?_ ?_
  · split_ifs with h
    · exact one_ne_zero
    · exact mul_ne_zero (div_ne_zero (h4c1_p1Phase_ne_zero _) (h4c1_p1Phase_ne_zero _)) (inv_ne_zero (h1 h))
  · split_ifs with h
    · exact one_ne_zero
    · exact mul_ne_zero (div_ne_zero (h4c1_p1Phase_ne_zero _) (h4c1_p1Phase_ne_zero _)) (inv_ne_zero (h2 h))


private lemma h4c1_moving_root_bounds {Lam : ℂ} {n0 n1 : ℕ}
    {C0 : CalibratedAffineTuple (Fin n0)} (hC0 : IsCalibratedAffineObject Lam C0)
    (C1 : CalibratedAffineTuple (Fin n1))
    (hAt1 : IsHoloAtlas 5 C1.U C1.O C1.phi)
    (ref : Fin n1 → Fin n0) (center : Fin n1 → P9Pt) (rad : Fin n1 → ℝ)
    (W_good : Set MPt) (hOWg : IsOpen W_good) (h0Wg : (0 : MPt) ∈ W_good)
    (hBall : ∀ a : Fin n1, C1.U a = Metric.ball (center a) (rad a) ∧ Metric.closedBall (center a) (rad a) ⊆ C0.U (ref a))
    (hRef_Q : ∀ x ∈ W_good, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n1),
      AtlasInChart C1.O (C1.Q x ab1 ab2 z) a →
      AtlasInChart C0.O (C0.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord C1.phi (C1.Q x ab1 ab2 z) a = atlasCoord C0.phi (C0.Q x ab1 ab2 z) (ref a))
    (modPatch : Fin n1 → P1P1Chart)
    (hAvoid_inf : ∀ x ∈ W_good, ∀ (a : Fin n1) (ab1 ab2 : Bool) (p : ℂ × ℂ),
      ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
      AtlasInChart C0.O (C0.Q x ab1 ab2 p) (ref a) →
      atlasCoord C0.phi (C0.Q x ab1 ab2 p) (ref a) ∈ Metric.closedBall (center a) (rad a) →
      (ab1 ≠ (modPatch a).1 → p.1 ≠ 0) ∧ (ab2 ≠ (modPatch a).2 → p.2 ≠ 0)) :
    let root := fun (a b : Fin n1) (_ : MPt) (ab1 ab2 : Bool) (p : ℂ × ℂ) =>
      h4P1RootTrans (modPatch a) (modPatch b) (p1p1Coord (ab1,ab2) (modPatch a) p)
    ∃ Wb ∈ 𝓝 (0 : MPt), ∃ rLo rHi : ℝ, 0 < rLo ∧ rLo ≤ rHi ∧
      ∀ a b (ab1 ab2 : Bool), ∀ x ∈ Wb, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
        AtlasInChart C1.O (C1.Q x ab1 ab2 p) a → AtlasInChart C1.O (C1.Q x ab1 ab2 p) b →
        rLo ≤ ‖root a b x ab1 ab2 p‖ ∧ ‖root a b x ab1 ab2 p‖ ≤ rHi := by
  intro root
  have hAt0 := hC0.1.1
  obtain ⟨W_hol0, hWhol0_nhds, hQ0_hol⟩ := hC0.1.2.2.1
  obtain ⟨W_hol0_o, hWhol0_sub, hWhol0_open, h0_hol0⟩ := mem_nhds_iff.mp hWhol0_nhds
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.isOpen_iff.mp (hOWg.inter hWhol0_open) 0 ⟨h0Wg, h0_hol0⟩
  let δ := δ0 / 2
  have hδ_pos : 0 < δ := half_pos hδ0_pos
  have hCB_sub : Metric.closedBall (0 : MPt) δ ⊆ W_good ∩ W_hol0_o :=
    (Metric.closedBall_subset_ball (half_lt_self hδ0_pos)).trans hδ0
  let Box : Set (MPt × (ℂ × ℂ)) := Metric.closedBall (0 : MPt) δ ×ˢ (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hK_box : IsCompact Box :=
    (isCompact_closedBall (0 : MPt) δ).prod ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
  have hBnd_one : ∀ (idx : Fin n1 × Fin n1 × Bool × Bool),
      ∃ rLo rHi : ℝ, 0 < rLo ∧ rLo ≤ rHi ∧
        ∀ x ∈ Metric.closedBall (0 : MPt) δ, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
          AtlasInChart C1.O (C1.Q x idx.2.2.1 idx.2.2.2 p) idx.1 →
          AtlasInChart C1.O (C1.Q x idx.2.2.1 idx.2.2.2 p) idx.2.1 →
          rLo ≤ ‖root idx.1 idx.2.1 x idx.2.2.1 idx.2.2.2 p‖ ∧
          ‖root idx.1 idx.2.1 x idx.2.2.1 idx.2.2.2 p‖ ≤ rHi := by
    rintro ⟨a, b, ab1, ab2⟩
    let K_ab : Set (MPt × (ℂ × ℂ)) :=
      {xp ∈ Box | AtlasInChart C0.O (C0.Q xp.1 ab1 ab2 xp.2) (ref a) ∧
        atlasCoord C0.phi (C0.Q xp.1 ab1 ab2 xp.2) (ref a) ∈ Metric.closedBall (center a) (rad a) ∧
        AtlasInChart C0.O (C0.Q xp.1 ab1 ab2 xp.2) (ref b) ∧
        atlasCoord C0.phi (C0.Q xp.1 ab1 ab2 xp.2) (ref b) ∈ Metric.closedBall (center b) (rad b)}
    have hKab_closed : IsClosed K_ab := by
      rw [← isSeqClosed_iff_isClosed]; intro u xp hu hlim
      have hxp_box : xp ∈ Box := hK_box.isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hu n).1)
      have hChart_cl : ∀ c : Fin n1,
          (∀ n, AtlasInChart C0.O (C0.Q (u n).1 ab1 ab2 (u n).2) (ref c) ∧
            atlasCoord C0.phi (C0.Q (u n).1 ab1 ab2 (u n).2) (ref c) ∈ Metric.closedBall (center c) (rad c)) →
          AtlasInChart C0.O (C0.Q xp.1 ab1 ab2 xp.2) (ref c) ∧
          atlasCoord C0.phi (C0.Q xp.1 ab1 ab2 xp.2) (ref c) ∈ Metric.closedBall (center c) (rad c) := by
        intro c hc
        obtain ⟨y, hyCB, sφ, hφ_mono, hTend_y⟩ := (isCompact_closedBall (center c) (rad c)).tendsto_subseq fun n => (hc n).2
        obtain ⟨j, hj_in, hj_diff⟩ := hQ0_hol ab1 ab2 xp ⟨hWhol0_sub (hCB_sub hxp_box.1).2, trivial⟩
        have hj_at : AtlasInChart C0.O (C0.Q xp.1 ab1 ab2 xp.2) j := hj_in.self_of_nhds
        let w : P9Pt := atlasCoord C0.phi (C0.Q xp.1 ab1 ab2 xp.2) j
        have hTend_uφ : Tendsto (u ∘ sφ) atTop (𝓝 xp) := hlim.comp hφ_mono.tendsto_atTop
        have hEv_j : ∀ᶠ k in atTop, AtlasInChart C0.O (C0.Q (u (sφ k)).1 ab1 ab2 (u (sφ k)).2) j := hTend_uφ.eventually hj_in
        have hTend_w : Tendsto (fun k => atlasCoord C0.phi (C0.Q (u (sφ k)).1 ab1 ab2 (u (sφ k)).2) j) atTop (𝓝 w) :=
          hj_diff.continuousAt.tendsto.comp hTend_uφ
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv_j
        have hSame_tail : ∀ k, AtlasSame C0.O C0.phi (ref c, atlasCoord C0.phi (C0.Q (u (sφ (k + N))).1 ab1 ab2 (u (sφ (k + N))).2) (ref c))
            (j, atlasCoord C0.phi (C0.Q (u (sφ (k + N))).1 ab1 ab2 (u (sφ (k + N))).2) j) := fun k =>
          h4c1_atlas_in_overlap hAt0 (hc (sφ (k + N))).1 (hN (k + N) (Nat.le_add_left N k))
        have hGraph := hAt0.2.2.2.2.2.2.2 (ref c) j y ((hBall c).2 hyCB) w
          ((hAt0.2.1 j _).2 (hAt0.2.2.2.2.1 _ _ hj_at))
          ⟨fun k => atlasCoord C0.phi (C0.Q (u (sφ (k + N))).1 ab1 ab2 (u (sφ (k + N))).2) (ref c),
           fun k => (hSame_tail k).1, hTend_y.comp (tendsto_add_atTop_nat N),
           by have hEq : (fun k => C0.phi (ref c) j (atlasCoord C0.phi (C0.Q (u (sφ (k + N))).1 ab1 ab2 (u (sφ (k + N))).2) (ref c))) =
                fun k => atlasCoord C0.phi (C0.Q (u (sφ (k + N))).1 ab1 ab2 (u (sφ (k + N))).2) j := funext fun k => (hSame_tail k).2
              rw [hEq]; exact hTend_w.comp (tendsto_add_atTop_nat N)⟩
        have hS_pt : AtlasSame C0.O C0.phi (ref c, y) (C0.Q xp.1 ab1 ab2 xp.2) :=
          h4c1_atlas_same_trans hAt0 (show AtlasSame C0.O C0.phi (ref c, y) (j, w) from hGraph) (h4c1_atlas_same_symm hAt0 (show AtlasSame C0.O C0.phi (C0.Q xp.1 ab1 ab2 xp.2) (j, w) from ⟨hj_at, rfl⟩))
        have hIn_c : AtlasInChart C0.O (C0.Q xp.1 ab1 ab2 xp.2) (ref c) := by
          have hm := hAt0.2.2.2.2.1 (ref c) _ hS_pt.1; rwa [hS_pt.2] at hm
        have hCoord_c : atlasCoord C0.phi (C0.Q xp.1 ab1 ab2 xp.2) (ref c) = y := by
          have hi := hAt0.2.2.2.2.2.1 (ref c) _ _ hS_pt.1; rw [hS_pt.2] at hi; exact hi
        exact ⟨hIn_c, by rw [hCoord_c]; exact hyCB⟩
      exact ⟨hxp_box, (hChart_cl a fun n => ⟨(hu n).2.1, (hu n).2.2.1⟩).1,
        (hChart_cl a fun n => ⟨(hu n).2.1, (hu n).2.2.1⟩).2,
        (hChart_cl b fun n => ⟨(hu n).2.2.2.1, (hu n).2.2.2.2⟩).1,
        (hChart_cl b fun n => ⟨(hu n).2.2.2.1, (hu n).2.2.2.2⟩).2⟩
    have hKab_comp : IsCompact K_ab := hK_box.of_isClosed_subset hKab_closed (fun _ h => h.1)
    have hNz : ∀ xp ∈ K_ab,
        (ab1 ≠ (modPatch a).1 → xp.2.1 ≠ 0) ∧ (ab2 ≠ (modPatch a).2 → xp.2.2 ≠ 0) ∧
        ((modPatch a).1 ≠ (modPatch b).1 → (p1p1Coord (ab1, ab2) (modPatch a) xp.2).1 ≠ 0) ∧
        ((modPatch a).2 ≠ (modPatch b).2 → (p1p1Coord (ab1, ab2) (modPatch a) xp.2).2 ≠ 0) := by
      intro xp hxp
      have hxW := (hCB_sub hxp.1.1).1
      have hp1 : ‖xp.2.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hxp.1.2.1
      have hp2 : ‖xp.2.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hxp.1.2.2
      have ha := hAvoid_inf xp.1 hxW a ab1 ab2 xp.2 hp1 hp2 hxp.2.1 hxp.2.2.1
      have hb := hAvoid_inf xp.1 hxW b ab1 ab2 xp.2 hp1 hp2 hxp.2.2.2.1 hxp.2.2.2.2
      refine ⟨ha.1, ha.2, fun h1 => ?_, fun h2 => ?_⟩
      · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
        · exact hb.1 (by rwa [h])
        · exact inv_ne_zero (ha.1 h)
      · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
        · exact hb.2 (by rwa [h])
        · exact inv_ne_zero (ha.2 h)
    have hCont_rt : ContinuousOn (fun xp : MPt × (ℂ × ℂ) => ‖root a b xp.1 ab1 ab2 xp.2‖) K_ab := by
      refine ContinuousOn.norm fun xp hxp => ContinuousAt.continuousWithinAt ?_
      have hn := hNz xp hxp
      have hpc : ContinuousAt (fun z : MPt × (ℂ × ℂ) => p1p1Coord (ab1, ab2) (modPatch a) z.2) xp := by
        refine ContinuousAt.prodMk ?_ ?_
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
          · exact (continuous_fst.comp continuous_snd).continuousAt
          · exact ((continuous_fst.comp continuous_snd).continuousAt).inv₀ (hn.1 h)
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
          · exact (continuous_snd.comp continuous_snd).continuousAt
          · exact ((continuous_snd.comp continuous_snd).continuousAt).inv₀ (hn.2.1 h)
      dsimp only [root, h4P1RootTrans]
      have hf1 : ContinuousAt (fun z : MPt × (ℂ × ℂ) =>
          if (modPatch a).1 = (modPatch b).1 then (1 : ℂ) else (h4P1Phase (modPatch a).1 / h4P1Phase (modPatch b).1) * (p1p1Coord (ab1, ab2) (modPatch a) z.2).1⁻¹) xp := by
        split_ifs with h
        · exact continuousAt_const
        · exact continuousAt_const.mul ((continuous_fst.continuousAt.comp hpc).inv₀ (hn.2.2.1 h))
      have hf2 : ContinuousAt (fun z : MPt × (ℂ × ℂ) =>
          if (modPatch a).2 = (modPatch b).2 then (1 : ℂ) else (h4P1Phase (modPatch a).2 / h4P1Phase (modPatch b).2) * (p1p1Coord (ab1, ab2) (modPatch a) z.2).2⁻¹) xp := by
        split_ifs with h
        · exact continuousAt_const
        · exact continuousAt_const.mul ((continuous_snd.continuousAt.comp hpc).inv₀ (hn.2.2.2 h))
      exact hf1.mul hf2
    have hIn_Kab : ∀ x ∈ Metric.closedBall (0 : MPt) δ, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
        AtlasInChart C1.O (C1.Q x ab1 ab2 p) a → AtlasInChart C1.O (C1.Q x ab1 ab2 p) b → (x, p) ∈ K_ab := by
      intro x hx p hp1 hp2 ha hb
      have hCa := hRef_Q x (hCB_sub hx).1 ab1 ab2 p a ha
      have hCb := hRef_Q x (hCB_sub hx).1 ab1 ab2 p b hb
      have haU : atlasCoord C1.phi (C1.Q x ab1 ab2 p) a ∈ C1.U a := (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ ha)
      have hbU : atlasCoord C1.phi (C1.Q x ab1 ab2 p) b ∈ C1.U b := (hAt1.2.1 b _).2 (hAt1.2.2.2.2.1 _ _ hb)
      rw [(hBall a).1] at haU; rw [(hBall b).1] at hbU
      exact ⟨⟨hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hp1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hp2⟩,
        hCa.1, by rw [← hCa.2]; exact Metric.ball_subset_closedBall haU,
        hCb.1, by rw [← hCb.2]; exact Metric.ball_subset_closedBall hbU⟩
    by_cases hne : K_ab.Nonempty
    · obtain ⟨xp_min, hminK, hmin⟩ := hKab_comp.exists_isMinOn hne hCont_rt
      obtain ⟨xp_max, hmaxK, hmax⟩ := hKab_comp.exists_isMaxOn hne hCont_rt
      have hLo_pos : 0 < ‖root a b xp_min.1 ab1 ab2 xp_min.2‖ := by
        rw [norm_pos_iff]
        have hn := hNz xp_min hminK
        exact h4c1_rootTrans_ne_zero (modPatch a) (modPatch b) _ hn.2.2.1 hn.2.2.2
      exact ⟨‖root a b xp_min.1 ab1 ab2 xp_min.2‖, ‖root a b xp_max.1 ab1 ab2 xp_max.2‖,
        hLo_pos, hmin hmaxK, fun x hx p hp1 hp2 ha hb =>
          ⟨hmin (hIn_Kab x hx p hp1 hp2 ha hb), hmax (hIn_Kab x hx p hp1 hp2 ha hb)⟩⟩
    · exact ⟨1, 1, zero_lt_one, le_rfl, fun x hx p hp1 hp2 ha hb =>
        absurd ⟨(x, p), hIn_Kab x hx p hp1 hp2 ha hb⟩ hne⟩
  choose rLof rHif hrBnd using hBnd_one
  let S_idx : Finset (Fin n1 × Fin n1 × Bool × Bool) := Finset.univ
  by_cases hS_ne : S_idx.Nonempty
  · let rLo : ℝ := S_idx.inf' hS_ne rLof
    let rHi : ℝ := S_idx.sup' hS_ne rHif
    have hrLo_pos : 0 < rLo := (Finset.lt_inf'_iff hS_ne).mpr fun idx _ => (hrBnd idx).1
    obtain ⟨idx0, hidx0⟩ := hS_ne
    have hrLe : rLo ≤ rHi :=
      ((Finset.inf'_le rLof hidx0).trans (hrBnd idx0).2.1).trans (Finset.le_sup' rHif hidx0)
    refine ⟨Metric.closedBall (0 : MPt) δ, Metric.closedBall_mem_nhds 0 hδ_pos,
      rLo, rHi, hrLo_pos, hrLe,
      fun a b ab1 ab2 x hx p hp1 hp2 ha hb => ?_⟩
    have hb := (hrBnd (a, b, ab1, ab2)).2.2 x hx p hp1 hp2 ha hb
    exact ⟨(Finset.inf'_le rLof (Finset.mem_univ (a, b, ab1, ab2))).trans hb.1,
      hb.2.trans (Finset.le_sup' rHif (Finset.mem_univ (a, b, ab1, ab2)))⟩
  · refine ⟨Metric.closedBall (0 : MPt) δ, Metric.closedBall_mem_nhds 0 hδ_pos,
      1, 1, zero_lt_one, le_rfl,
      fun a b ab1 ab2 _ _ _ _ _ _ _ => absurd ⟨(a, b, ab1, ab2), Finset.mem_univ _⟩ hS_ne⟩

theorem S_9_7_straightened_moving_cover_v1_v1
    (hStraight : T_9_7_prescribed_sky_straightening_v1)
    (h4b1 : T_h_4b1_darboux_refinement_v2)
    (h4c1a : T_h_4c1a_cal_restrict_and_comp_v1) :
    T_9_7_straightened_moving_cover_v1 := by
  intro Lam n0 C_d modPatch0 W_sky0 hC_d hDarb_d hWsky0_nhds hWsky0_is hCov_d
  have : Nonempty (Fin n0) := by
    obtain ⟨a, _⟩ := hCov_d 0 (mem_of_mem_nhds hWsky0_nhds) false false (0, 0)
    exact ⟨a⟩
  -- Step 2: Remove infinity divisors D_inf(modPatch0 i) from C_d.U i → Darboux C0
  have hAt_d := hC_d.1.1
  obtain ⟨W_hol_d, hWhol_d_nhds, hQd_hol⟩ := hC_d.1.2.2.1
  have hSky_d0 : IsSkyAt C_d.O C_d.phi C_d.alpha C_d.c C_d.Q 0 := hC_d.1.2.2.2.self_of_nhds
  let K_inf1 : Set (ℂ × ℂ) := {(0 : ℂ)} ×ˢ Metric.closedBall (0 : ℂ) 1
  let K_inf2 : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)}
  have hK1_comp : IsCompact K_inf1 := isCompact_singleton.prod (isCompact_closedBall 0 1)
  have hK2_comp : IsCompact K_inf2 := (isCompact_closedBall 0 1).prod isCompact_singleton
  let U0 : Fin n0 → Set P9Pt := fun i =>
    {y ∈ C_d.U i |
      (∀ b : Bool, ∀ w ∈ K_inf1, ¬ AtlasSame C_d.O C_d.phi (i, y) (C_d.Q 0 (!(modPatch0 i).1) b w)) ∧
      (∀ b : Bool, ∀ w ∈ K_inf2, ¬ AtlasSame C_d.O C_d.phi (i, y) (C_d.Q 0 b (!(modPatch0 i).2) w))}
  have hU0_open : ∀ i, IsOpen (U0 i) := fun i => by
    have hEq : U0 i =
        (⋂ b : Bool, {y ∈ C_d.U i | ∀ w ∈ K_inf1, ¬ AtlasSame C_d.O C_d.phi (i, y) (C_d.Q 0 (!(modPatch0 i).1) b w)}) ∩
        (⋂ b : Bool, {y ∈ C_d.U i | ∀ w ∈ K_inf2, ¬ AtlasSame C_d.O C_d.phi (i, y) (C_d.Q 0 b (!(modPatch0 i).2) w)}) := by
      ext y; simp only [U0, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨hU, h1, h2⟩ => ⟨fun b => ⟨hU, h1 b⟩, fun b => ⟨hU, h2 b⟩⟩,
        fun ⟨h1, h2⟩ => ⟨(h1 false).1, fun b => (h1 b).2, fun b => (h2 b).2⟩⟩
    rw [hEq]
    exact (isOpen_iInter_of_finite fun b => h4c1_p1p1_image_rel_closed hAt_d (mem_of_mem_nhds hWhol_d_nhds) _ b (hQd_hol _ b) hK1_comp i).inter
      (isOpen_iInter_of_finite fun b => h4c1_p1p1_image_rel_closed hAt_d (mem_of_mem_nhds hWhol_d_nhds) b _ (hQd_hol b _) hK2_comp i)
  have hU0_cov0 : ∀ ab1 ab2 z, ∃ i : Fin n0, AtlasInChart C_d.O (C_d.Q 0 ab1 ab2 z) i ∧
      atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 z) i ∈ U0 i := by
    intro ab1 ab2 z
    obtain ⟨i, hi_p, hi_in⟩ := hCov_d 0 (mem_of_mem_nhds hWsky0_nhds) ab1 ab2 z
    refine ⟨i, hi_in, (hAt_d.2.1 i _).2 (hAt_d.2.2.2.2.1 _ _ hi_in), fun b w hw hS => ?_, fun b w hw hS => ?_⟩
    · have hSame := h4c1_atlas_same_trans hAt_d
        (show AtlasSame C_d.O C_d.phi (C_d.Q 0 ab1 ab2 z) (i, atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 z) i) from ⟨hi_in, rfl⟩) hS
      have hP := hSky_d0.2.1.1 ab1 ab2 z (!(modPatch0 i).1) b w hSame
      rw [hi_p] at hP
      rcases hP.1 with ⟨hEq, _⟩ | ⟨_, hne, hInv⟩
      · cases ab1 <;> simp at hEq
      · have hw0 : w.1 = 0 := hw.1
        rw [hw0] at hInv; exact absurd hInv.symm (inv_ne_zero hne)
    · have hSame := h4c1_atlas_same_trans hAt_d
        (show AtlasSame C_d.O C_d.phi (C_d.Q 0 ab1 ab2 z) (i, atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 z) i) from ⟨hi_in, rfl⟩) hS
      have hP := hSky_d0.2.1.1 ab1 ab2 z b (!(modPatch0 i).2) w hSame
      rw [hi_p] at hP
      rcases hP.2 with ⟨hEq, _⟩ | ⟨_, hne, hInv⟩
      · cases ab2 <;> simp at hEq
      · have hw0 : w.2 = 0 := hw.2
        rw [hw0] at hInv; exact absurd hInv.symm (inv_ne_zero hne)
  obtain ⟨C0, h_to_0, h_from_0, W_cov0, hC0, hDarb0_imp, hU0_eq', hO0_eq, hphi0_eq, halpha0_eq, hc0_eq, hShift0_eq, htau0_eq,
    hMark_0, hSquare_0, hWcov0_nhds, _, hQ0_cov, _, hto0_b, hfrom0_b, _, _, _, hCmp_to0, hCmp_from0, hGerm_d0, hGerm_0d⟩ :=
    h4c1a.1 Lam (Fin n0) (Fin n0) C_d id U0 hC_d hU0_open (fun _ _ h => h.1) hU0_cov0
  have hU0_eq : ∀ i, C0.U i = U0 i := fun i => congrFun hU0_eq' i
  have hQ0_ev : ∀ᶠ x : MPt in 𝓝 0, ∀ ab1 ab2 z,
      (∃ i : Fin n0, AtlasInChart C0.O (C0.Q x ab1 ab2 z) i ∧
        AtlasSame C_d.O C_d.phi (i, atlasCoord C0.phi (C0.Q x ab1 ab2 z) i) (C_d.Q x ab1 ab2 z)) ∧
      (∀ i : Fin n0, AtlasInChart C0.O (C0.Q x ab1 ab2 z) i →
        AtlasSame C_d.O C_d.phi (i, atlasCoord C0.phi (C0.Q x ab1 ab2 z) i) (C_d.Q x ab1 ab2 z) ∧
        C0.tau x ab1 ab2 z i = C_d.tau x ab1 ab2 z i) :=
    Filter.mem_of_superset hWcov0_nhds fun x hx ab1 ab2 z =>
      ⟨(hQ0_cov x hx ab1 ab2 z).1, fun i hi => ⟨(hQ0_cov x hx ab1 ab2 z).2.1 i hi, htau0_eq x ab1 ab2 z i⟩⟩
  have hAt0 := hC0.1.1
  have hDarb0 : h4IsDarbouxCalibratedAffine C0 := hDarb0_imp hDarb_d
  -- Every point on C0.Q 0 in chart i has finite coordinates in patch modPatch0 i!
  have hQ0_same0 : ∀ ab1 ab2 z i, AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) i →
      AtlasInChart C_d.O (C_d.Q 0 ab1 ab2 z) i ∧
      atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i = atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 z) i ∧
      atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i ∈ U0 i := by
    intro ab1 ab2 z i hi
    have hS := ((hQ0_ev.self_of_nhds ab1 ab2 z).2 i hi).1
    have hIn_d : AtlasInChart C_d.O (C_d.Q 0 ab1 ab2 z) i := by
      have hm := hAt_d.2.2.2.2.1 i _ hS.1; rwa [hS.2] at hm
    have hCoord : atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i = atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 z) i := by
      have hi' := hAt_d.2.2.2.2.2.1 i _ _ hS.1; rw [hS.2] at hi'; exact hi'.symm
    have hU : atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i ∈ U0 i := by
      rw [← hU0_eq i]; exact (hAt0.2.1 i _).2 (hAt0.2.2.2.2.1 _ _ hi)
    exact ⟨hIn_d, hCoord, hU⟩
  have hC0_in_patch : ∀ (i : Fin n0) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) i →
      (ab1 ≠ (modPatch0 i).1 → z.1 ≠ 0) ∧ (ab2 ≠ (modPatch0 i).2 → z.2 ≠ 0) ∧
      AtlasInChart C0.O (C0.Q 0 (modPatch0 i).1 (modPatch0 i).2 (p1p1Coord (ab1, ab2) (modPatch0 i) z)) i ∧
      atlasCoord C0.phi (C0.Q 0 (modPatch0 i).1 (modPatch0 i).2 (p1p1Coord (ab1, ab2) (modPatch0 i) z)) i =
        atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i := by
    intro i ab1 ab2 z hi
    obtain ⟨hIn_d, hCoord, hU⟩ := hQ0_same0 ab1 ab2 z i hi
    have h1 : ab1 ≠ (modPatch0 i).1 → z.1 ≠ 0 := by
      intro hne hz0
      obtain ⟨ab1', ab2', w, hw1, hw2, hP⟩ := h4c1_p1p1_unit_rep ab1 ab2 z
      have hSame := h4c1_atlas_same_trans hAt_d (h4c1_atlas_same_symm hAt_d (show AtlasSame C_d.O C_d.phi (C_d.Q 0 ab1 ab2 z) (i, atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 z) i) from ⟨hIn_d, rfl⟩)) (hSky_d0.1 ab1 ab2 z ab1' ab2' w hP)
      have hab1' : ab1' = !(modPatch0 i).1 ∧ w.1 = 0 := by
        rcases hP.1 with ⟨he, hz⟩ | ⟨_, hnz, _⟩
        · have hnot : ab1 = !(modPatch0 i).1 := by revert hne; cases ab1 <;> cases (modPatch0 i).1 <;> decide
          exact ⟨he.symm.trans hnot, hz.symm.trans hz0⟩
        · exact absurd hz0 hnz
      rw [hab1'.1] at hSame
      exact hU.2.1 ab2' w ⟨hab1'.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hw2⟩ (by rw [hCoord]; exact hSame)
    have h2 : ab2 ≠ (modPatch0 i).2 → z.2 ≠ 0 := by
      intro hne hz0
      obtain ⟨ab1', ab2', w, hw1, hw2, hP⟩ := h4c1_p1p1_unit_rep ab1 ab2 z
      have hSame := h4c1_atlas_same_trans hAt_d (h4c1_atlas_same_symm hAt_d (show AtlasSame C_d.O C_d.phi (C_d.Q 0 ab1 ab2 z) (i, atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 z) i) from ⟨hIn_d, rfl⟩)) (hSky_d0.1 ab1 ab2 z ab1' ab2' w hP)
      have hab2' : ab2' = !(modPatch0 i).2 ∧ w.2 = 0 := by
        rcases hP.2 with ⟨he, hz⟩ | ⟨_, hnz, _⟩
        · have hnot : ab2 = !(modPatch0 i).2 := by revert hne; cases ab2 <;> cases (modPatch0 i).2 <;> decide
          exact ⟨he.symm.trans hnot, hz.symm.trans hz0⟩
        · exact absurd hz0 hnz
      rw [hab2'.1] at hSame
      exact hU.2.2 ab1' w ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw1, hab2'.2⟩ (by rw [hCoord]; exact hSame)
    have hSky0 : IsSkyAt C0.O C0.phi C0.alpha C0.c C0.Q 0 := hC0.1.2.2.2.self_of_nhds
    have hSame0 := hSky0.1 ab1 ab2 z (modPatch0 i).1 (modPatch0 i).2 (p1p1Coord (ab1, ab2) (modPatch0 i) z)
      (h4c1_p1p1Same_coord (ab1, ab2) (modPatch0 i) z h1 h2)
    have hS0i := h4c1_atlas_same_symm hAt0 hSame0
    have hIn_p := (hAt0.2.2.2.2.2.2.1 _ _ i _ hS0i.1 (by rw [hS0i.2]; exact hi))
    exact ⟨h1, h2, hIn_p.1, by rw [hS0i.2] at hIn_p; exact hIn_p.2.symm⟩
  -- Build open W_sky0' ∈ 𝓝 0 on which C0 covers Q_x in patch-aligned charts
  obtain ⟨W_hol0, hWhol0_nhds, hQ0_hol⟩ := hC0.1.2.2.1
  obtain ⟨W_hol0_o, hWhol0_sub, hWhol0_open, h0_hol0⟩ := mem_nhds_iff.mp hWhol0_nhds
  obtain ⟨W_q0_o, hWq0_sub, hWq0_open, h0_q0⟩ := mem_nhds_iff.mp hQ0_ev
  have hCov0_nbhd : ∀ ab1 ab2 : Bool, ∃ δ > 0, Metric.ball (0 : MPt) δ ⊆ W_hol0_o ∧
      ∀ x ∈ Metric.ball (0 : MPt) δ, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        ∃ i : Fin n0, modPatch0 i = (ab1, ab2) ∧ AtlasInChart C0.O (C0.Q x ab1 ab2 w) i := by
    intro ab1 ab2
    have hloc : ∀ w ∈ (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1),
        ∃ i : Fin n0, modPatch0 i = (ab1, ab2) ∧ ∃ δ > 0, ∃ ε > 0, Metric.ball (0 : MPt) δ ⊆ W_hol0_o ∧
          ∀ x ∈ Metric.ball (0 : MPt) δ, ∀ w' ∈ Metric.ball w ε, AtlasInChart C0.O (C0.Q x ab1 ab2 w') i := by
      intro w _
      obtain ⟨i, hi_p, hi_in_d⟩ := hCov_d 0 (mem_of_mem_nhds hWsky0_nhds) ab1 ab2 w
      have hi_U0 : atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 w) i ∈ U0 i := by
        refine ⟨(hAt_d.2.1 i _).2 (hAt_d.2.2.2.2.1 _ _ hi_in_d), fun b w' hw' hS => ?_, fun b w' hw' hS => ?_⟩
        · have hP := hSky_d0.2.1.1 ab1 ab2 w (!(modPatch0 i).1) b w'
            (h4c1_atlas_same_trans hAt_d (show AtlasSame C_d.O C_d.phi (C_d.Q 0 ab1 ab2 w) (i, atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 w) i) from ⟨hi_in_d, rfl⟩) hS)
          rw [hi_p] at hP; rcases hP.1 with ⟨he, _⟩ | ⟨_, hnz, hinv⟩
          · cases ab1 <;> simp at he
          · rw [hw'.1] at hinv; exact absurd hinv.symm (inv_ne_zero hnz)
        · have hP := hSky_d0.2.1.1 ab1 ab2 w b (!(modPatch0 i).2) w'
            (h4c1_atlas_same_trans hAt_d (show AtlasSame C_d.O C_d.phi (C_d.Q 0 ab1 ab2 w) (i, atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 w) i) from ⟨hi_in_d, rfl⟩) hS)
          rw [hi_p] at hP; rcases hP.2 with ⟨he, _⟩ | ⟨_, hnz, hinv⟩
          · cases ab2 <;> simp at he
          · rw [hw'.2] at hinv; exact absurd hinv.symm (inv_ne_zero hnz)
      have hi_in0 : AtlasInChart C0.O (C0.Q 0 ab1 ab2 w) i := by
        obtain ⟨j, hj_in0, hj_S⟩ := (hQ0_ev.self_of_nhds ab1 ab2 w).1
        have hS_ji := h4c1_atlas_same_trans hAt_d hj_S (show AtlasSame C_d.O C_d.phi (C_d.Q 0 ab1 ab2 w) (i, atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 w) i) from ⟨hi_in_d, rfl⟩)
        have hOji : atlasCoord C0.phi (C0.Q 0 ab1 ab2 w) j ∈ C0.O j i := by
          have hS_ji_eq : C_d.phi j i (atlasCoord C0.phi (C0.Q 0 ab1 ab2 w) j) = atlasCoord C_d.phi (C_d.Q 0 ab1 ab2 w) i := hS_ji.2
          rw [hO0_eq]; exact ⟨hS_ji.1, by rw [← hU0_eq j]; exact (hAt0.2.1 j _).2 (hAt0.2.2.2.2.1 _ _ hj_in0),
            by change C_d.phi j i (atlasCoord C0.phi (C0.Q 0 ab1 ab2 w) j) ∈ U0 i; rw [hS_ji_eq]; exact hi_U0⟩
        exact (hAt0.2.2.2.2.2.2.1 (C0.Q 0 ab1 ab2 w).1 j i (C0.Q 0 ab1 ab2 w).2 hj_in0 hOji).1
      have hEv := (continuous_fst.continuousAt (x := ((0 : MPt), w))).eventually (hWhol0_open.mem_nhds h0_hol0) |>.and
        (h4c1_atlas_inChart_open hAt0 (hQ0_hol ab1 ab2) ⟨hWhol0_sub h0_hol0, trivial⟩ hi_in0)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hEv
      refine ⟨i, hi_p, δ, hδ_pos, δ, hδ_pos, fun x hx => (hδ (y := (x, w)) (by rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hx) hδ_pos)).1,
        fun x hx w' hw' => (hδ (y := (x, w')) (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hw'))).2⟩
    choose if_ hif δf hδf εf hεf hWsub hloc_p using hloc
    let D1 : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
    have hD1 : IsCompact D1 := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
    obtain ⟨F, _, hF_cov⟩ := hD1.elim_nhds_subcover (fun w => if h : w ∈ D1 then Metric.ball w (εf w h) else ∅)
      (fun w hw => by rw [dite_eq_left hw]; exact Metric.ball_mem_nhds w (hεf w hw))
    let F' := F.filter (fun w => w ∈ D1)
    have hF'_ne : F'.Nonempty := by
      have h0D : ((0 : ℂ), (0 : ℂ)) ∈ D1 := ⟨by simp, by simp⟩
      have hm := hF_cov h0D; simp only [Set.mem_iUnion] at hm
      obtain ⟨w0, hw0F, hbw⟩ := hm
      by_cases hw0D : w0 ∈ D1
      · exact ⟨w0, Finset.mem_filter.mpr ⟨hw0F, hw0D⟩⟩
      · simp [hw0D] at hbw
    let δ_min := F'.inf' hF'_ne fun w => if h : w ∈ D1 then δf w h else 1
    have hδm_pos : 0 < δ_min := (Finset.lt_inf'_iff hF'_ne).mpr fun w hw => by
      have hwD := (Finset.mem_filter.mp hw).2; rw [dite_eq_left hwD]; exact hδf w hwD
    obtain ⟨w0, hw0⟩ := hF'_ne
    have hw0D := (Finset.mem_filter.mp hw0).2
    have hle0 : δ_min ≤ δf w0 hw0D := by
      have := Finset.inf'_le (f := fun w => if h : w ∈ D1 then δf w h else 1) hw0; rwa [dite_eq_left hw0D] at this
    refine ⟨δ_min, hδm_pos, (Metric.ball_subset_ball hle0).trans (hWsub w0 hw0D), fun x hx w hw1 hw2 => ?_⟩
    have hwD : w ∈ D1 := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw1,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hw2⟩
    have hm := hF_cov hwD; simp only [Set.mem_iUnion] at hm
    obtain ⟨w1, hw1F, hbw1⟩ := hm
    by_cases hw1D : w1 ∈ D1
    · rw [dite_eq_left hw1D] at hbw1
      have hle : δ_min ≤ δf w1 hw1D := by
        have := Finset.inf'_le (f := fun w => if h : w ∈ D1 then δf w h else 1) (Finset.mem_filter.mpr ⟨hw1F, hw1D⟩)
        rwa [dite_eq_left hw1D] at this
      exact ⟨if_ w1 hw1D, hif w1 hw1D, hloc_p w1 hw1D x (Metric.ball_subset_ball hle hx) w hbw1⟩
    · simp [hw1D] at hbw1
  choose δ_cov hδcov_pos hδcov_W hδcov_at using hCov0_nbhd
  let W_sky0' : Set MPt := (⋂ ab1 : Bool, ⋂ ab2 : Bool, Metric.ball (0 : MPt) (δ_cov ab1 ab2)) ∩ W_sky0 ∩ W_q0_o
  have hWsky0'_open : IsOpen W_sky0' :=
    ((isOpen_iInter_of_finite fun ab1 => isOpen_iInter_of_finite fun ab2 => Metric.isOpen_ball).inter hWsky0_is).inter hWq0_open
  have h0_Wsky0' : (0 : MPt) ∈ W_sky0' :=
    ⟨⟨Set.mem_iInter.mpr fun ab1 => Set.mem_iInter.mpr fun ab2 => Metric.mem_ball_self (hδcov_pos ab1 ab2),
      mem_of_mem_nhds hWsky0_nhds⟩, h0_q0⟩
  have hWsky0'_cov : ∀ x ∈ W_sky0', ∀ ab1 ab2 z, ∃ i : Fin n0,
      let τ := modPatch0 i
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart C0.O (C0.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) i := by
    intro x hx ab1 ab2 z
    obtain ⟨ab1', ab2', w, hw1, hw2, hP⟩ := h4c1_p1p1_unit_rep ab1 ab2 z
    have hxB : x ∈ Metric.ball (0 : MPt) (δ_cov ab1' ab2') := Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1 ab1') ab2'
    obtain ⟨i, hi_p, hi_in⟩ := hδcov_at ab1' ab2' x hxB w hw1 hw2
    obtain ⟨h1, h2, hEq⟩ := h4c1_p1p1Same_eq_coord (σ := (ab1, ab2)) (τ := (ab1', ab2')) hP
    refine ⟨i, ?_, ?_, ?_⟩
    · intro hne; rw [hi_p] at hne; exact h1 hne
    · intro hne; rw [hi_p] at hne; exact h2 hne
    · rw [hi_p, ← hEq]; exact hi_in
  have hSt_ex (i : Fin n0) (q : ℂ × ℂ) (hq : AtlasInChart C0.O (C0.Q 0 (modPatch0 i).1 (modPatch0 i).2 q) i) :=
    hStraight Lam n0 C0 hC0 hDarb0 (modPatch0 i) i q hq
  choose Ω_st_f V_st_f rZ_st_f rTh_st_f ρ_st_f φ_st_f φInv_st_f straight_f straightInv_f hSt_prop
    using hSt_ex
  let ρ_req (i : Fin n0) (y : P9Pt) : ℝ :=
    if h : ∃ q_i : ℂ × ℂ, AtlasInChart C0.O (C0.Q 0 (modPatch0 i).1 (modPatch0 i).2 q_i) i ∧
        atlasCoord C0.phi (C0.Q 0 (modPatch0 i).1 (modPatch0 i).2 q_i) i = y then
      ρ_st_f i h.choose h.choose_spec.1
    else 1
  have hρ_pos : ∀ (i : Fin n0) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) i → 0 < ρ_req i (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i) := by
    intro i ab1 ab2 z hi
    dsimp only [ρ_req]
    split_ifs with h
    · exact (hSt_prop i h.choose h.choose_spec.1).2.2.2.2.2.2.2.1
    · exact zero_lt_one
  -- Step 4: Constructive closed-star ball refinement C1 via T_h_4b1 Part (3b)
  obtain ⟨n1, C1, ref, center, rad, h_to_1, h_from_1, W_sky1,
    hC1, hDarb1, hRef1, hBall1, hStar1, hto1_b, hfrom1_b, hCmp_to1, hCmp_from1,
    hGerm_01, hGerm_10, hWsky1_nhds, hWsky1_is, hWsky1_sub, hWsky1_cov⟩ :=
    h4b1.2.2.2 Lam n0 C0 modPatch0 W_sky0' ρ_req hC0 hDarb0 (hWsky0'_open.mem_nhds h0_Wsky0') hWsky0'_open hWsky0'_cov hρ_pos
  have hAt1 := hC1.1.1
  have hCon1 := hC1.1.2.1
  have hcnz1 : ∀ a b, ∀ y ∈ C1.O a b, C1.c a b y ≠ 0 := by
    intro a b y hy h0
    have h1 := hCon1.1.2.2 a b a y hy (hAt1.2.2.2.2.1 a b hy)
    rw [h0, mul_zero, hCon1.1.2.1 a y ((hAt1.2.1 a b).2 hy)] at h1; exact one_ne_zero h1.symm
  -- Extract canonical star center (ab1_a, ab2_a, z_a, y_a, q_a) for every a : Fin n1
  choose ab1_s ab2_s z_s hStar_a using hStar1
  have hStar_self : ∀ a : Fin n1, AtlasInChart C0.O (C0.Q 0 (ab1_s a) (ab2_s a) (z_s a)) (ref a) ∧
      Metric.closedBall (center a) (rad a) ⊆
        Metric.ball (atlasCoord C0.phi (C0.Q 0 (ab1_s a) (ab2_s a) (z_s a)) (ref a))
          (ρ_req (ref a) (atlasCoord C0.phi (C0.Q 0 (ab1_s a) (ab2_s a) (z_s a)) (ref a))) := fun a =>
    hStar_a a a ⟨center a, by rw [(hAt1.2.2.1 a).1, (hBall1 a).2.1]; exact Metric.mem_ball_self (hBall1 a).1⟩
  let y_s : Fin n1 → P9Pt := fun a => atlasCoord C0.phi (C0.Q 0 (ab1_s a) (ab2_s a) (z_s a)) (ref a)
  have hSt_wit : ∀ a : Fin n1, ∃ q_i : ℂ × ℂ,
      AtlasInChart C0.O (C0.Q 0 (modPatch0 (ref a)).1 (modPatch0 (ref a)).2 q_i) (ref a) ∧
      atlasCoord C0.phi (C0.Q 0 (modPatch0 (ref a)).1 (modPatch0 (ref a)).2 q_i) (ref a) = y_s a := fun a =>
    ⟨p1p1Coord (ab1_s a, ab2_s a) (modPatch0 (ref a)) (z_s a),
      (hC0_in_patch (ref a) (ab1_s a) (ab2_s a) (z_s a) (hStar_self a).1).2.2.1,
      (hC0_in_patch (ref a) (ab1_s a) (ab2_s a) (z_s a) (hStar_self a).1).2.2.2⟩
  -- For each a, use the EXACT witness chosen by ρ_st_y (ref a) (y_s a) so ρ_st matches!
  let q_st : Fin n1 → ℂ × ℂ := fun a => (hSt_wit a).choose
  have hq_st_in : ∀ a, AtlasInChart C0.O (C0.Q 0 (modPatch0 (ref a)).1 (modPatch0 (ref a)).2 (q_st a)) (ref a) :=
    fun a => (hSt_wit a).choose_spec.1
  have hq_st_y : ∀ a, atlasCoord C0.phi (C0.Q 0 (modPatch0 (ref a)).1 (modPatch0 (ref a)).2 (q_st a)) (ref a) = y_s a :=
    fun a => (hSt_wit a).choose_spec.2
  have hBall_in_ρst : ∀ a : Fin n1, Metric.closedBall (center a) (rad a) ⊆ Metric.ball (y_s a) (ρ_st_f (ref a) (q_st a) (hq_st_in a)) := by
    intro a y hy
    have h1 := (hStar_self a).2 hy
    have heq : ρ_req (ref a) (y_s a) = ρ_st_f (ref a) (q_st a) (hq_st_in a) := by
      dsimp only [ρ_req]
      rw [dite_eq_left (hSt_wit a)]
    rwa [heq] at h1
  -- Build W_good ∈ 𝓝 0 avoiding ℙ¹×ℙ¹ \ V_st_a on Metric.closedBall (center a) (rad a) for ALL a : Fin n1!
  have hAvoid_W : ∀ (idx : Fin n1 × Bool × Bool), ∃ W : Set MPt, W ∈ 𝓝 (0 : MPt) ∧ IsOpen W ∧ W ⊆ W_hol0_o ∧
      ∀ x ∈ W, ∀ y ∈ Metric.closedBall (center idx.1) (rad idx.1), ∀ w : ℂ × ℂ,
        ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        ¬ ((idx.2.1 ≠ (modPatch0 (ref idx.1)).1 → w.1 ≠ 0) ∧ (idx.2.2 ≠ (modPatch0 (ref idx.1)).2 → w.2 ≠ 0) ∧
          (![(p1p1Coord (idx.2.1, idx.2.2) (modPatch0 (ref idx.1)) w).1, (p1p1Coord (idx.2.1, idx.2.2) (modPatch0 (ref idx.1)) w).2] : H3ModQ) ∈
            V_st_f (ref idx.1) (q_st idx.1) (hq_st_in idx.1)) →
        ¬ AtlasSame C0.O C0.phi (ref idx.1, y) (C0.Q x idx.2.1 idx.2.2 w) := by
    rintro ⟨a, ab1, ab2⟩
    let σ := modPatch0 (ref a)
    let V' := V_st_f (ref a) (q_st a) (hq_st_in a)
    let U_in : Set (ℂ × ℂ) := {w | (ab1 ≠ σ.1 → w.1 ≠ 0) ∧ (ab2 ≠ σ.2 → w.2 ≠ 0) ∧
      (![(p1p1Coord (ab1, ab2) σ w).1, (p1p1Coord (ab1, ab2) σ w).2] : H3ModQ) ∈ V'}
    have hOV' : IsOpen V' := (hSt_prop (ref a) (q_st a) (hq_st_in a)).2.2.1
    have hOU_in : IsOpen U_in := by
      rw [Metric.isOpen_iff]; intro w ⟨hw1, hw2, hwV⟩
      have hCont_p : ContinuousAt (fun z : ℂ × ℂ => (![(p1p1Coord (ab1, ab2) σ z).1, (p1p1Coord (ab1, ab2) σ z).2] : H3ModQ)) w := by
        refine continuousAt_pi.mpr fun m => ?_; fin_cases m
        · dsimp only [p1p1Coord, p1FactorCoord, Matrix.cons_val_zero]
          by_cases h : ab1 = σ.1
          · simp only [h, ↓reduceIte]; exact continuous_fst.continuousAt
          · simp only [h, ↓reduceIte]; exact continuous_fst.continuousAt.inv₀ (hw1 h)
        · dsimp only [p1p1Coord, p1FactorCoord, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          by_cases h : ab2 = σ.2
          · simp only [h, ↓reduceIte]; exact continuous_snd.continuousAt
          · simp only [h, ↓reduceIte]; exact continuous_snd.continuousAt.inv₀ (hw2 h)
      have h1 : ∀ᶠ z : ℂ × ℂ in 𝓝 w, ab1 ≠ σ.1 → z.1 ≠ 0 := by
        by_cases h : ab1 = σ.1; exact Filter.Eventually.of_forall fun _ hc => absurd h hc
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hw1 h))] with z hz _; exact hz
      have h2 : ∀ᶠ z : ℂ × ℂ in 𝓝 w, ab2 ≠ σ.2 → z.2 ≠ 0 := by
        by_cases h : ab2 = σ.2; exact Filter.Eventually.of_forall fun _ hc => absurd h hc
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hw2 h))] with z hz _; exact hz
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and (hCont_p.preimage_mem_nhds (hOV'.mem_nhds hwV))))
      exact ⟨r, hr_pos, fun z hz => hr (Metric.mem_ball.mp hz)⟩
    let K_z : Set (ℂ × ℂ) := (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) \ U_in
    have hK_z : IsCompact K_z := ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).diff hOU_in
    obtain ⟨W, hW_nhds, hW_open, hW_sub, hW_av⟩ := h4c1a.2.1 (Fin n0) C0.U C0.O C0.phi C0.Q W_hol0_o 0 ab1 ab2 K_z (ref a) (Metric.closedBall (center a) (rad a)) hAt0 hWhol0_open h0_hol0
      (fun p hp => hQ0_hol ab1 ab2 p ⟨hWhol0_sub hp.1, trivial⟩) hK_z (isCompact_closedBall (center a) (rad a)) (hBall1 a).2.2
      (fun y hy w ⟨⟨hw1, hw2⟩, hnout⟩ => by
        have hyB : y ∈ Metric.ball (atlasCoord C0.phi (C0.Q 0 σ.1 σ.2 (q_st a)) (ref a)) (ρ_st_f (ref a) (q_st a) (hq_st_in a)) := by
          rw [hq_st_y a]; exact hBall_in_ρst a hy
        exact (hSt_prop (ref a) (q_st a) (hq_st_in a)).2.2.2.2.2.2.2.2.2.1 ab1 ab2 y hyB w
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1) (by simpa [Metric.mem_closedBall, dist_zero_right] using hw2) hnout)
    exact ⟨W, hW_nhds, hW_open, hW_sub, fun x hx y hy w hw1 hw2 hnout =>
      hW_av x hx y hy w ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw1,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hw2⟩, hnout⟩⟩
  choose W_av hWav using hAvoid_W
  obtain ⟨W_ref1, hWref1_sub, hWref1_open, h0_ref1⟩ := mem_nhds_iff.mp hRef1.2.2.2.2.1
  obtain ⟨W_hol1, hWhol1_nhds, hQ1_hol⟩ := hC1.1.2.2.1
  obtain ⟨W_hol1_o, hWhol1_sub, hWhol1_open, h0_hol1⟩ := mem_nhds_iff.mp hWhol1_nhds
  obtain ⟨W_sky1_c, hWsky1c_sub, hWsky1c_open, h0_sky1c⟩ := mem_nhds_iff.mp hC1.1.2.2.2
  let W_good : Set MPt :=
    (⋂ idx : Fin n1 × Bool × Bool, W_av idx) ∩
    (⋂ a : Fin n1, Ω_st_f (ref a) (q_st a) (hq_st_in a)) ∩
    W_sky1 ∩ W_ref1 ∩ W_hol1_o ∩ W_sky1_c
  have hOWg : IsOpen W_good :=
    (((((isOpen_iInter_of_finite fun idx => (hWav idx).2.1).inter
      (isOpen_iInter_of_finite fun a => (hSt_prop (ref a) (q_st a) (hq_st_in a)).1)).inter
      hWsky1_is).inter hWref1_open).inter hWhol1_open).inter hWsky1c_open
  have h0Wg : (0 : MPt) ∈ W_good :=
    ⟨⟨⟨⟨⟨Set.mem_iInter.mpr fun idx => mem_of_mem_nhds (hWav idx).1,
      Set.mem_iInter.mpr fun a => (hSt_prop (ref a) (q_st a) (hq_st_in a)).2.1⟩,
      mem_of_mem_nhds hWsky1_nhds⟩, h0_ref1⟩, h0_hol1⟩, h0_sky1c⟩
  have hWg_nhds : W_good ∈ 𝓝 (0 : MPt) := hOWg.mem_nhds h0Wg
  let UOp : Fin n1 → Set F1PhasePt := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.U a}
  let modPatch : Fin n1 → P1P1Chart := fun a => modPatch0 (ref a)
  -- Helper properties on W_good: coordinate agreement with C0, avoidance of ℙ¹×ℙ¹ \ V_st, and straightening on UOp a!
  have hRef1_Q : ∀ x ∈ W_good, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n1),
      AtlasInChart C1.O (C1.Q x ab1 ab2 z) a →
      AtlasInChart C0.O (C0.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord C1.phi (C1.Q x ab1 ab2 z) a = atlasCoord C0.phi (C0.Q x ab1 ab2 z) (ref a) := by
    intro x hx ab1 ab2 z a ha
    have hS := ((hWref1_sub hx.1.1.2 ab1 ab2 z).2 a ha).1
    have hIn0 : AtlasInChart C0.O (C0.Q x ab1 ab2 z) (ref a) := by
      have hm := hAt0.2.2.2.2.1 (ref a) _ hS.1; rwa [hS.2] at hm
    have hi := hAt0.2.2.2.2.2.1 (ref a) _ _ hS.1; rw [hS.2] at hi
    exact ⟨hIn0, hi.symm⟩
  have hAvoid_good : ∀ x ∈ W_good, ∀ (a : Fin n1) (ab1 ab2 : Bool) (w : ℂ × ℂ),
      ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
      AtlasInChart C0.O (C0.Q x ab1 ab2 w) (ref a) →
      atlasCoord C0.phi (C0.Q x ab1 ab2 w) (ref a) ∈ Metric.closedBall (center a) (rad a) →
      (ab1 ≠ (modPatch a).1 → w.1 ≠ 0) ∧ (ab2 ≠ (modPatch a).2 → w.2 ≠ 0) ∧
      (![(p1p1Coord (ab1, ab2) (modPatch a) w).1, (p1p1Coord (ab1, ab2) (modPatch a) w).2] : H3ModQ) ∈
        V_st_f (ref a) (q_st a) (hq_st_in a) := by
    intro x hx a ab1 ab2 w hw1 hw2 hIn hCB
    by_contra hnot
    exact (hWav (a, ab1, ab2)).2.2.2 x (Set.mem_iInter.mp hx.1.1.1.1.1 (a, ab1, ab2))
      _ hCB w hw1 hw2 hnot (h4c1_atlas_same_symm hAt0 (show AtlasSame C0.O C0.phi (C0.Q x ab1 ab2 w) (ref a, atlasCoord C0.phi (C0.Q x ab1 ab2 w) (ref a)) from ⟨hIn, rfl⟩))
  have hDom_in_V : ∀ x ∈ W_good, ∀ (a : Fin n1) (q : ℂ × ℂ),
      AtlasInChart C1.O (C1.Q x (modPatch a).1 (modPatch a).2 q) a →
      (![q.1, q.2] : H3ModQ) ∈ V_st_f (ref a) (q_st a) (hq_st_in a) := by
    intro x hx a q ha
    obtain ⟨ab1', ab2', w, hw1, hw2, hP⟩ := h4c1_p1p1_unit_rep (modPatch a).1 (modPatch a).2 q
    have hSky1x : IsSkyAt C1.O C1.phi C1.alpha C1.c C1.Q x := hWsky1c_sub hx.2
    have hSame := hSky1x.1 (modPatch a).1 (modPatch a).2 q ab1' ab2' w hP
    have ha_w : AtlasInChart C1.O (C1.Q x ab1' ab2' w) a :=
      (hAt1.2.2.2.2.2.2.1 _ _ a _ (h4c1_atlas_same_symm hAt1 hSame).1 (by rw [(h4c1_atlas_same_symm hAt1 hSame).2]; exact ha)).1
    have hCw := hRef1_Q x hx ab1' ab2' w a ha_w
    have hwCB : atlasCoord C0.phi (C0.Q x ab1' ab2' w) (ref a) ∈ Metric.closedBall (center a) (rad a) := by
      rw [← hCw.2]; have hU := (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ ha_w); rw [(hBall1 a).2.1] at hU; exact Metric.ball_subset_closedBall hU
    have hAv := hAvoid_good x hx a ab1' ab2' w hw1 hw2 hCw.1 hwCB
    obtain ⟨_, _, hEq⟩ := h4c1_p1p1Same_eq_coord (σ := (ab1', ab2')) (τ := modPatch a) (h4c1_p1p1Same_symm hP)
    rw [← hEq] at hAv; exact hAv.2.2
  have hUOp_sub_Dst : ∀ a : Fin n1, UOp a ⊆ {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball (atlasCoord C0.phi (C0.Q 0 (modPatch a).1 (modPatch a).2 (q_st a)) (ref a)) (ρ_st_f (ref a) (q_st a) (hq_st_in a))} := by
    intro a q hq; rw [hq_st_y a]
    refine ⟨hq.1, hBall_in_ρst a ?_⟩
    have h1 := hq.2; rw [(hBall1 a).2.1] at h1; exact Metric.ball_subset_closedBall h1
  have hSt_x : ∀ x ∈ W_good, ∀ a : Fin n1,
      IsOpen (V_st_f (ref a) (q_st a) (hq_st_in a)) ∧
      0 < rZ_st_f (ref a) (q_st a) (hq_st_in a) ∧ 0 < rTh_st_f (ref a) (q_st a) (hq_st_in a) ∧
      (∀ q, AtlasInChart C1.O (C1.Q x (modPatch a).1 (modPatch a).2 q) a → (![q.1, q.2] : H3ModQ) ∈ V_st_f (ref a) (q_st a) (hq_st_in a)) ∧
      AnalyticOnNhd ℂ (φ_st_f (ref a) (q_st a) (hq_st_in a) x) (h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a))) ∧
      AnalyticOnNhd ℂ (φInv_st_f (ref a) (q_st a) (hq_st_in a) x) (UOp a) ∧
      Set.MapsTo (φInv_st_f (ref a) (q_st a) (hq_st_in a) x) (UOp a) (h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a))) ∧
      (∀ q ∈ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)),
        φ_st_f (ref a) (q_st a) (hq_st_in a) x q ∈ f1ConicSector ∧ φInv_st_f (ref a) (q_st a) (hq_st_in a) x (φ_st_f (ref a) (q_st a) (hq_st_in a) x q) = q) ∧
      (∀ w ∈ UOp a, φ_st_f (ref a) (q_st a) (hq_st_in a) x (φInv_st_f (ref a) (q_st a) (hq_st_in a) x w) = w) ∧
      (∀ q ∈ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)), ∀ c : ℂ, c ≠ 0 →
        φ_st_f (ref a) (q_st a) (hq_st_in a) x (q.1, c • q.2) = ((φ_st_f (ref a) (q_st a) (hq_st_in a) x q).1, c • (φ_st_f (ref a) (q_st a) (hq_st_in a) x q).2)) ∧
      (∀ w ∈ UOp a, ∀ c : ℂ, c ≠ 0 →
        φInv_st_f (ref a) (q_st a) (hq_st_in a) x (w.1, c • w.2) = ((φInv_st_f (ref a) (q_st a) (hq_st_in a) x w).1, c • (φInv_st_f (ref a) (q_st a) (hq_st_in a) x w).2)) ∧
      (∀ q ∈ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)), ∀ v : F1PhasePt,
        ∑ m : Fin 3, (φ_st_f (ref a) (q_st a) (hq_st_in a) x q).2 m * (fderiv ℂ (φ_st_f (ref a) (q_st a) (hq_st_in a) x) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
      (∀ q ∈ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        ∃ t' : ℂ, t' ≠ 0 ∧ φ_st_f (ref a) (q_st a) (hq_st_in a) x q = f1ContactToPhase (atlasCoord C0.phi (C0.Q x (modPatch a).1 (modPatch a).2 q2) (ref a)) t') ∧
      f1IsSheafLocalOpMap (UOp a) (h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)))
        (straight_f (ref a) (q_st a) (hq_st_in a) x) (φ_st_f (ref a) (q_st a) (hq_st_in a) x) ∧
      f1IsSheafLocalOpMap (h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a))) (UOp a)
        (straightInv_f (ref a) (q_st a) (hq_st_in a) x) (φInv_st_f (ref a) (q_st a) (hq_st_in a) x) ∧
      (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ UOp a →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
        Set.MapsTo (φ_st_f (ref a) (q_st a) (hq_st_in a) x) V_t V_s → Set.MapsTo (φInv_st_f (ref a) (q_st a) (hq_st_in a) x) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (straightInv_f (ref a) (q_st a) (hq_st_in a) x (straight_f (ref a) (q_st a) (hq_st_in a) x P)) P) ∧
      (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ UOp a →
        IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
        Set.MapsTo (φInv_st_f (ref a) (q_st a) (hq_st_in a) x) V_r V_t → Set.MapsTo (φ_st_f (ref a) (q_st a) (hq_st_in a) x) V_i V_r →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight_f (ref a) (q_st a) (hq_st_in a) x (straightInv_f (ref a) (q_st a) (hq_st_in a) x P)) P) := by
    intro x hx a
    have hP := hSt_prop (ref a) (q_st a) (hq_st_in a)
    have hPx := hP.2.2.2.2.2.2.2.2.2.2 x (Set.mem_iInter.mp hx.1.1.1.1.2 a)
    have hSub := hUOp_sub_Dst a
    exact ⟨hP.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hDom_in_V x hx a, hPx.2.1, hPx.2.2.1.mono hSub,
      fun w hw => hPx.2.2.2.1 (hSub hw), fun q hq => ⟨(hPx.2.2.2.2.1 q hq).1, (hPx.2.2.2.2.1 q hq).2.2⟩,
      fun w hw => hPx.2.2.2.2.2.1 w (hSub hw), hPx.2.2.2.2.2.2.1, fun w hw => hPx.2.2.2.2.2.2.2.1 w (hSub hw),
      hPx.2.2.2.2.2.2.2.2.1, hPx.2.2.2.2.2.2.2.2.2.1,
      fun V1 V2 hO1 hC1 hV1 hO2 hC2 hV2 hM => hPx.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hO1 hC1 (hV1.trans hSub) hO2 hC2 hV2 hM,
      fun V1 V2 hO1 hC1 hV1 hO2 hC2 hV2 hM => hPx.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hO1 hC1 hV1 hO2 hC2 (hV2.trans hSub) hM,
      fun Vs Vt Vr hOs hCs hVs hOt hCt hVt hOr hCr hVr hM1 hM2 =>
        hPx.2.2.2.2.2.2.2.2.2.2.2.2.1 Vs Vt Vr hOs hCs (hVs.trans hSub) hOt hCt hVt hOr hCr hVr hM1 hM2,
      fun Vt Vr Vi hOt hCt hVt hOr hCr hVr hOi hCi hVi hM1 hM2 =>
        hPx.2.2.2.2.2.2.2.2.2.2.2.2.2 Vt Vr Vi hOt hCt hVt hOr hCr (hVr.trans hSub) hOi hCi hVi hM1 hM2⟩

  have hFin : h4IsCalibratedAffineFiniteRefinement C_d C1 ref := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hRef1.2.2.2.2.2.1.trans hMark_0,
      hRef1.2.2.2.2.2.2.trans hSquare_0⟩
    · intro a y hy
      have h := hRef1.1 a hy
      rw [hU0_eq] at h
      exact h.1
    · intro a b y hy
      have h := hRef1.2.1 a b hy
      rw [hO0_eq] at h
      exact h.1
    · intro a b y hy
      obtain ⟨hP, hC, hA⟩ := hRef1.2.2.1 a b y hy
      exact ⟨hP.trans (congrFun (hphi0_eq _ _) y), hC.trans (congrFun (hc0_eq _ _) y),
        hA.trans (congrFun (hShift0_eq _ _) y)⟩
    · intro a y hy
      exact (hRef1.2.2.2.1 a y hy).trans (congrFun (halpha0_eq _) y)
    · filter_upwards [hRef1.2.2.2.2.1, hQ0_ev] with x hx1 hx0 b c q
      have hTransport (a : Fin n1) (ha : AtlasInChart C1.O (C1.Q x b c q) a) :
          AtlasSame C_d.O C_d.phi (ref a, atlasCoord C1.phi (C1.Q x b c q) a) (C_d.Q x b c q) ∧
            C1.tau x b c q a = C_d.tau x b c q (ref a) := by
        obtain ⟨hs, hτ⟩ := (hx1 b c q).2 a ha
        have hi := h4c1_atlas_same_symm hAt0 hs
        have h0 := (hx0 b c q).2 (ref a) hi.1
        have he : atlasCoord C0.phi (C0.Q x b c q) (ref a) = atlasCoord C1.phi (C1.Q x b c q) a := hi.2
        exact ⟨by rw [← he]; exact h0.1, hτ.trans h0.2⟩
      obtain ⟨a, ha, _⟩ := (hx1 b c q).1
      exact ⟨⟨a, ha, (hTransport a ha).1⟩, hTransport⟩
  have hSame (x : MPt) (hx : x ∈ W_good) (b c : Bool) (q : ℂ × ℂ) (a : Fin n1)
      (ha : AtlasInChart C1.O (C1.Q x b c q) a) :
      AtlasInChart C_d.O (C_d.Q x b c q) (ref a) ∧
        atlasCoord C1.phi (C1.Q x b c q) a = atlasCoord C_d.phi (C_d.Q x b c q) (ref a) := by
    obtain ⟨hi, he⟩ := hRef1_Q x hx b c q a ha
    have hQ := (hWq0_sub (hWsky1_sub hx.1.1.1.2).2 b c q).2 (ref a) hi
    have hRev := h4c1_atlas_same_symm hAt_d hQ.1
    exact ⟨hRev.1, he.trans hRev.2.symm⟩
  have hAngles (x : MPt) (hx : x ∈ W_good) (u : Fin n1) (ab1 ab2 : Bool) (p : ℂ × ℂ)
      (hu : AtlasInChart C1.O (C1.Q x ab1 ab2 p) u) :
      (ab1 ≠ (modPatch u).1 → p.1 ≠ 0) ∧ (ab2 ≠ (modPatch u).2 → p.2 ≠ 0) := by
    obtain ⟨ab1', ab2', w, hw1, hw2, hP⟩ := h4c1_p1p1_unit_rep ab1 ab2 p
    have hEquiv := (hWsky1c_sub hx.2).1 ab1 ab2 p ab1' ab2' w hP
    have hRev := h4c1_atlas_same_symm hAt1 hEquiv
    have hu' : AtlasInChart C1.O (C1.Q x ab1' ab2' w) u :=
      (hAt1.2.2.2.2.2.2.1 _ _ u _ hRev.1 (by rw [hRev.2]; exact hu)).1
    have hCu' := hRef1_Q x hx ab1' ab2' w u hu'
    have hCBu : atlasCoord C0.phi (C0.Q x ab1' ab2' w) (ref u) ∈ Metric.closedBall (center u) (rad u) := by
      rw [← hCu'.2]
      have hU := (hAt1.2.1 u _).2 (hAt1.2.2.2.2.1 _ _ hu')
      rw [(hBall1 u).2.1] at hU
      exact Metric.ball_subset_closedBall hU
    have hAv := hAvoid_good x hx u ab1' ab2' w hw1 hw2 hCu'.1 hCBu
    constructor
    · intro hn hp0
      rcases hP.1 with ⟨he, hz⟩ | ⟨_, hnz, _⟩
      · exact hAv.1 (he ▸ hn) (hz ▸ hp0)
      · exact hnz hp0
    · intro hn hp0
      rcases hP.2 with ⟨he, hz⟩ | ⟨_, hnz, _⟩
      · exact hAv.2.1 (he ▸ hn) (hz ▸ hp0)
      · exact hnz hp0
  have hBounds := h4c1_moving_root_bounds hC0 C1 hAt1 ref center rad W_good hOWg
    (mem_of_mem_nhds hWg_nhds) (fun a => (hBall1 a).2) hRef1_Q modPatch
    (fun x hx a ab1 ab2 p hp1 hp2 hIn hCB =>
      ⟨(hAvoid_good x hx a ab1 ab2 p hp1 hp2 hIn hCB).1,
        (hAvoid_good x hx a ab1 ab2 p hp1 hp2 hIn hCB).2.1⟩)
  obtain ⟨hToId, hFromId, hCmpTo, hCmpFrom, hComp1, hComp2⟩ :=
    h4c1a.2.2 Lam (Fin n0) (Fin n0) (Fin n1) C_d C0 C1 h_to_0 h_from_0 h_to_1 h_from_1
      hC_d hC0 hC1 hto0_b hfrom0_b hto1_b hfrom1_b
      hCmp_to0 hCmp_from0 hCmp_to1 hCmp_from1 hGerm_d0 hGerm_0d hGerm_01 hGerm_10
  refine ⟨n1, C1, ref, W_good, (fun a => V_st_f (ref a) (q_st a) (hq_st_in a)),
    (fun a => rZ_st_f (ref a) (q_st a) (hq_st_in a)), (fun a => rTh_st_f (ref a) (q_st a) (hq_st_in a)),
    (fun a => φ_st_f (ref a) (q_st a) (hq_st_in a)), (fun a => φInv_st_f (ref a) (q_st a) (hq_st_in a)),
    (fun a => straight_f (ref a) (q_st a) (hq_st_in a)), (fun a => straightInv_f (ref a) (q_st a) (hq_st_in a)),
    h4CompAffHom C0 h_to_0 h_to_1, h4CompAffHom C0 h_from_1 h_from_0,
    hC1, hDarb1, hFin, hToId, hFromId, hCmpTo, hCmpFrom, hComp1, hComp2, hWg_nhds, hOWg, fun x hx => (hWsky1_sub hx.1.1.1.2).1.2,
    (fun x hx => hWsky1_cov x hx.1.1.1.2), hSame, hAngles, hBounds, ?_⟩
  dsimp only
  intro x hx a
  obtain ⟨hVo, hRZ, hRTh, hDom, hAn, hInvAn, hInvMaps, hLeft, hRight, hHom, hInvHom, hLiouville,
    hSky, hSheaf, hInvSheaf, hInvLeft, hInvRight⟩ := hSt_x x hx a
  have hPre := (hSt_prop (ref a) (q_st a) (hq_st_in a)).2.2.2.1
  refine ⟨hVo, hPre, hRZ, hRTh, hDom, hAn, hInvAn, hInvMaps, hLeft, hRight, hHom, hInvHom, hLiouville,
    ?_, hSheaf, hInvSheaf, hInvLeft, hInvRight⟩
  intro q hq hz
  obtain ⟨t, ht, he⟩ := hSky q hq
  exact ⟨t, ht, by rw [he, ← (hRef1_Q x hx _ _ _ a hz).2]⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
