module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_sky_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b1_darboux_refinement_v2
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

private abbrev h4c1_proj (n : ℕ) (i : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) i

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

private lemma h4c1_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c1_symplect_conic (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} {lam : ℂ} (hlam : lam ≠ 0) :
    f1ContactSymplect phi c (q.1, lam • q.2) =
      ((f1ContactSymplect phi c q).1, lam • (f1ContactSymplect phi c q).2) := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_conic hlam]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [f1ContactToPhase] <;> ring

private lemma h4c1_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have h : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℂ F G (f y)) + (ContinuousLinearMap.inr ℂ F G (g y))) := by
    funext y; ext <;> simp
  rw [h]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma h4c1_analyticAt_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → Fin n → ℂ} {a : E} (hf : ∀ i : Fin n, AnalyticAt ℂ (fun x => f x i) a) :
    AnalyticAt ℂ f a := by
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → E → (Fin n → ℂ)),
      (∀ i ∈ s, AnalyticAt ℂ (g i) a) → AnalyticAt ℂ (fun x => ∑ i ∈ s, g i x) a := by
    intro s g hg; induction s using Finset.induction_on with
    | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (0 : Fin n → ℂ)) (x := a))
    | insert j s hj ih =>
      have heq : (fun x => ∑ i ∈ insert j s, g i x) = fun x => g j x + ∑ i ∈ s, g i x := by
        funext x; exact Finset.sum_insert hj
      rw [heq]; exact (hg j (Finset.mem_insert_self j s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  have heq : f = fun x => ∑ i : Fin n, f x i • Pi.single i (1 : ℂ) := by
    funext x j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]; exact hsum Finset.univ _ fun i _ => (hf i).smul analyticAt_const


/-- Extract a finite buffered ball cover `(m, ref, center, rad)` of the compact sky `O.Q x0`
preserving `O.modPatch` coverage (`OpIsLocallyStandardModuleAtV2` Clause 1.4). -/

private lemma h4c1_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> rfl)

private lemma h4c1_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  ext i; fin_cases i <;> rfl

private lemma h4c1_p9ToH2_sub (x y : P9Pt) : p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> rfl)

private lemma h4c1_p9ToH2_norm (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  refine le_antisymm ?_ ?_
  · rw [Prod.norm_def, Prod.norm_def]
    refine max_le (norm_le_pi_norm y 0) (max_le ?_ ?_)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i; fin_cases i
      · exact norm_le_pi_norm y 1
      · exact norm_le_pi_norm y 4
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i; fin_cases i
      · exact norm_le_pi_norm y 2
      · exact norm_le_pi_norm y 3
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
    have h0 : ‖y 0‖ ≤ ‖p9ToH2Pt y‖ := le_max_left _ _
    have hq : ∀ j : Fin 2, ‖(p9ToH2Pt y).2.1 j‖ ≤ ‖p9ToH2Pt y‖ := fun j =>
      (norm_le_pi_norm _ j).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hp : ∀ j : Fin 2, ‖(p9ToH2Pt y).2.2 j‖ ≤ ‖p9ToH2Pt y‖ := fun j =>
      (norm_le_pi_norm _ j).trans ((le_max_right _ _).trans (le_max_right _ _))
    fin_cases i
    · exact h0
    · exact hq 0
    · exact hp 0
    · exact hp 1
    · exact hq 1

private lemma h4c1_p9ToH2_dist (x y : P9Pt) : dist (p9ToH2Pt x) (p9ToH2Pt y) = dist x y := by
  simp only [dist_eq_norm, ← h4c1_p9ToH2_sub, h4c1_p9ToH2_norm]

private lemma h4c1_h2ConicTube_eq (y0 : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y0) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 r} := by
  ext q
  simp only [h2ConicTube, Set.mem_ofPred_eq, Metric.mem_ball, ← dist_eq_norm, h4c1_p9ToH2_dist]

private lemma h4c1_h2ContactTransPhase_to_contact (a : H2ContactPt) {q : F1PhasePt}
    (hq : q ∈ f1ConicSector) :
    f1PhaseToContact (h2ContactTransPhase a q) =
      h2ToP9Pt (h2ContactTrans a (p9ToH2Pt (f1PhaseToContact q))) := by
  have hp0 : q.2 0 ≠ 0 := hq
  ext i; fin_cases i
  · rfl
  · rfl
  · simp only [f1PhaseToContact, h2ContactTransPhase, h2ContactTransBase, h2ToP9Pt, h2ContactTrans, p9ToH2Pt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hp0]
  · simp only [f1PhaseToContact, h2ContactTransPhase, h2ContactTransBase, h2ToP9Pt, h2ContactTrans, p9ToH2Pt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hp0]
  · rfl

private lemma h4c1_h2ContactTransPhase_conic (a : H2ContactPt) (q : F1PhasePt) (c : ℂ) :
    h2ContactTransPhase a (q.1, c • q.2) =
      ((h2ContactTransPhase a q).1, c • (h2ContactTransPhase a q).2) := by
  refine Prod.ext rfl ?_
  ext i; fin_cases i
  · simp [h2ContactTransPhase]
  · simp [h2ContactTransPhase]; ring
  · simp [h2ContactTransPhase]; ring

private lemma h4c1_h2ContactTransPhase_analytic (a : H2ContactPt) (q : F1PhasePt) :
    AnalyticAt ℂ (h2ContactTransPhase a) q := by
  refine AnalyticAt.prod ?_ ?_
  · refine h4c1_analyticAt_pi fun i => ?_; fin_cases i
    · change AnalyticAt ℂ (fun x : F1PhasePt => (x.1 0 + a.1) - (a.2.2 0 * x.1 1 + a.2.2 1 * x.1 2)) q
      have h1 : AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q :=
        ((h4c1_proj 3 0).analyticAt q.1).comp analyticAt_fst
      have h2 : AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q :=
        ((h4c1_proj 3 1).analyticAt q.1).comp analyticAt_fst
      have h3 : AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q :=
        ((h4c1_proj 3 2).analyticAt q.1).comp analyticAt_fst
      exact (h1.add analyticAt_const).sub ((analyticAt_const.mul h2).add (analyticAt_const.mul h3))
    · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1 + a.2.1 0) q
      exact (((h4c1_proj 3 1).analyticAt q.1).comp analyticAt_fst).add analyticAt_const
    · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2 + a.2.1 1) q
      exact (((h4c1_proj 3 2).analyticAt q.1).comp analyticAt_fst).add analyticAt_const
  · refine h4c1_analyticAt_pi fun i => ?_; fin_cases i
    · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 0) q
      exact ((h4c1_proj 3 0).analyticAt q.2).comp analyticAt_snd
    · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 + a.2.2 0 * x.2 0) q
      have h0 : AnalyticAt ℂ (fun x : F1PhasePt => x.2 0) q :=
        ((h4c1_proj 3 0).analyticAt q.2).comp analyticAt_snd
      have h1 : AnalyticAt ℂ (fun x : F1PhasePt => x.2 1) q :=
        ((h4c1_proj 3 1).analyticAt q.2).comp analyticAt_snd
      exact h1.add (analyticAt_const.mul h0)
    · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 + a.2.2 1 * x.2 0) q
      have h0 : AnalyticAt ℂ (fun x : F1PhasePt => x.2 0) q :=
        ((h4c1_proj 3 0).analyticAt q.2).comp analyticAt_snd
      have h2 : AnalyticAt ℂ (fun x : F1PhasePt => x.2 2) q :=
        ((h4c1_proj 3 2).analyticAt q.2).comp analyticAt_snd
      exact h2.add (analyticAt_const.mul h0)

private def h4c1_p9ToH2_clm : P9Pt →L[ℂ] H2ContactPt :=
  LinearMap.toContinuousLinearMap
    { toFun := p9ToH2Pt
      map_add' := fun x y => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> rfl)
      map_smul' := fun c x => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> rfl) }

private def h4c1_h2ToP9_clm : H2ContactPt →L[ℂ] P9Pt :=
  LinearMap.toContinuousLinearMap
    { toFun := h2ToP9Pt
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by ext i; fin_cases i <;> rfl }

/-- Any holomorphic Darboux contact map `(Phi, c)` lifts via `f1ContactSymplect` to an analytic
homogeneous symplectomorphism preserving the Liouville 1-form `∑ p_a dy_a`. -/

private lemma h4c1_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq),
   hOV, hCV, fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq => (hP.2.2.2.1 r).2 q (hSub hq)⟩,
   fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩

private lemma h4c1_localOpMap_comp {V1 V2 V3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap V1 V2 φ1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap V2 V3 φ2 (fun f q => f (Φ2 q)))
    (hMap2 : Set.MapsTo Φ2 V3 V2) :
    f1IsLocalOpMap V1 V3 (fun P => φ2 (φ1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ?_,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩
  have h1P := h1.2.2.2.2.1 m P hP
  have h2P := h2.2.2.2.2.1 m (φ1 P) h1P.1
  exact ⟨h2P.1, fun q hq => (h2P.2 q hq).trans (h1P.2 (Φ2 q) (hMap2 hq))⟩

private lemma h4c1_localOpMap_mono_tgt {V1 V2 V2' : Set F1PhasePt}
    {phiMap : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hOV2' : IsOpen V2') (hCV2' : f1IsConic V2') (hSub : V2' ⊆ V2)
    (h : f1IsLocalOpMap V1 V2 phiMap E) :
    f1IsLocalOpMap V1 V2' phiMap E :=
  ⟨fun P Q hPQ d q hq => h.1 P Q hPQ d q (hSub hq),
   fun d q hq => h.2.1 d q (hSub hq),
   fun P Q d q hq => h.2.2.1 P Q d q (hSub hq),
   fun c P d q hq => h.2.2.2.1 c P d q (hSub hq),
   fun m P hP => ⟨h4c1_f1ZIsAnalytic_mono hOV2' hCV2' hSub (h.2.2.2.2.1 m P hP).1,
     fun q hq => (h.2.2.2.2.1 m P hP).2 q (hSub hq)⟩,
   fun m n P Q hP hQ d q hq => h.2.2.2.2.2.1 m n P Q hP hQ d q (hSub hq),
   fun m P hP d q hq => h.2.2.2.2.2.2 m P hP d q (hSub hq)⟩

private lemma h4c1_localOpMap_congr_map {V1 V2 : Set F1PhasePt}
    {phiMap : F1ZSym → F1ZSym} {Φ Φ' : F1PhasePt → F1PhasePt}
    (h : f1IsLocalOpMap V1 V2 phiMap (fun f q => f (Φ q)))
    (hEq : ∀ q ∈ V2, Φ q = Φ' q) :
    f1IsLocalOpMap V1 V2 phiMap (fun f q => f (Φ' q)) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
   fun m P hP => ⟨(h.2.2.2.2.1 m P hP).1, fun q hq => by dsimp only; rw [← hEq q hq]; exact (h.2.2.2.2.1 m P hP).2 q hq⟩,
   h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Step 3A: Pairwise Darboux contact quantization with literal two-sided sheaf-local inverses
via `T_h_2_contact_factor_v1` Part (1) + `T_h_4a_sheaf_contact_quant_v1` Part (1). -/

private lemma h4c1_part1_straight
    (h2cf : T_h_2_contact_factor_v1) (h4as : T_h_4a_sheaf_contact_quant_v1)
    {Lam : ℂ} {n0 : ℕ} {C0 : CalibratedAffineTuple (Fin n0)}
    (hC0 : IsCalibratedAffineObject Lam C0) (hDarb0 : h4IsDarbouxCalibratedAffine C0)
    {W_sky_st : Set MPt} (hWst_0 : (0 : MPt) ∈ W_sky_st)
    (hB1_2 : ∀ (x0 : MPt), x0 ∈ W_sky_st → ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : Fin n0),
      AtlasInChart C0.O (C0.Q x0 ab1 ab2 z0) i →
      ∃ (W_x : Set MPt) (V : Set H3ModQ) (rZ rTheta r_c : ℝ)
        (Phi_st PhiInv_st : MPt → H2ContactPt → H2ContactPt) (c_st : MPt → H2ContactPt → ℂ),
        IsOpen W_x ∧ x0 ∈ W_x ∧ W_x ⊆ W_sky_st ∧
        IsOpen V ∧ IsPreconnected V ∧ (![z0.1, z0.2] : H3ModQ) ∈ V ∧
        0 < rZ ∧ 0 < rTheta ∧ 0 < r_c ∧
        AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => Phi_st p.1 p.2) (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
        AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2) (W_x ×ˢ Metric.ball (Phi_st x0 0) r_c) ∧
        AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => c_st p.1 p.2) (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
        c_st x0 0 ≠ 0 ∧
        Phi_st x0 0 = p9ToH2Pt (atlasCoord C0.phi (C0.Q x0 ab1 ab2 z0) i) ∧
        (∀ x ∈ W_x, ∀ y ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
          h2Alpha (Phi_st x y) (fderiv ℂ (Phi_st x) y v) = c_st x y * h2Alpha y v) ∧
        (∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, (0 : H2ContactPt)), PhiInv_st p.1 (Phi_st p.1 p.2) = p.2) ∧
        (∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, Phi_st x0 0), Phi_st p.1 (PhiInv_st p.1 p.2) = p.2) ∧
        let a_z0_neg : H2ContactPt := (0, ![-z0.1, -z0.2], ![0, 0])
        let φ_st : MPt → F1PhasePt → F1PhasePt := fun x =>
          f1ContactSymplect (fun y => h2ToP9Pt (Phi_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y))))
            (fun y => c_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y)))
        (∀ q ∈ h3Tube V rZ rTheta, h2ContactTransPhase a_z0_neg q ∈ h2ConicTube 0 r_c) ∧
        (∀ x ∈ W_x, ∀ q ∈ V, AtlasInChart C0.O (C0.Q x ab1 ab2 (q 0, q 1)) i) ∧
        (∀ x ∈ W_x, AnalyticOnNhd ℂ (φ_st x) (h3Tube V rZ rTheta)) ∧
        (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, φ_st x q ∈ f1ConicSector ∧ f1PhaseToContact (φ_st x q) ∈ C0.U i) ∧
        (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, ∀ c : ℂ, c ≠ 0 → φ_st x (q.1, c • q.2) = ((φ_st x q).1, c • (φ_st x q).2)) ∧
        (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (φ_st x q).2 a * (fderiv ℂ (φ_st x) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
        (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
          ∃ t' : ℂ, t' ≠ 0 ∧ φ_st x q = f1ContactToPhase (atlasCoord C0.phi (C0.Q x ab1 ab2 q2) i) t'))
    (σ : P1P1Chart) (i : Fin n0) (q_i : ℂ × ℂ)
    (hIn : AtlasInChart C0.O (C0.Q 0 σ.1 σ.2 q_i) i) :
    let y0 : P9Pt := atlasCoord C0.phi (C0.Q 0 σ.1 σ.2 q_i) i
    ∃ (Ω_st : Set MPt) (V' : Set H3ModQ) (rZ' rTh' ρ_st : ℝ)
      (φ_st φInv_st : MPt → F1PhasePt → F1PhasePt)
      (straight straightInv : MPt → F1ZSym → F1ZSym),
      IsOpen Ω_st ∧ (0 : MPt) ∈ Ω_st ∧
      IsOpen V' ∧ IsPreconnected V' ∧ (![q_i.1, q_i.2] : H3ModQ) ∈ V' ∧
      0 < rZ' ∧ 0 < rTh' ∧ 0 < ρ_st ∧
      Metric.ball y0 ρ_st ⊆ C0.U i ∧
      (∀ (ab1 ab2 : Bool), ∀ y ∈ Metric.ball y0 ρ_st, ∀ w : ℂ × ℂ,
        ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        ¬ ((ab1 ≠ σ.1 → w.1 ≠ 0) ∧ (ab2 ≠ σ.2 → w.2 ≠ 0) ∧
          (![(p1p1Coord (ab1, ab2) σ w).1, (p1p1Coord (ab1, ab2) σ w).2] : H3ModQ) ∈ V') →
        ¬ AtlasSame C0.O C0.phi (i, y) (C0.Q 0 ab1 ab2 w)) ∧
      let D_st : Set F1PhasePt := {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 ρ_st}
      ∀ x ∈ Ω_st,
        (∀ q ∈ V', AtlasInChart C0.O (C0.Q x σ.1 σ.2 (q 0, q 1)) i) ∧
        AnalyticOnNhd ℂ (φ_st x) (h3Tube V' rZ' rTh') ∧
        AnalyticOnNhd ℂ (φInv_st x) D_st ∧
        Set.MapsTo (φInv_st x) D_st (h3Tube V' rZ' rTh') ∧
        (∀ q ∈ h3Tube V' rZ' rTh', φ_st x q ∈ f1ConicSector ∧ f1PhaseToContact (φ_st x q) ∈ C0.U i ∧
          φInv_st x (φ_st x q) = q) ∧
        (∀ w ∈ D_st, φ_st x (φInv_st x w) = w) ∧
        (∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 →
          φ_st x (q.1, c • q.2) = ((φ_st x q).1, c • (φ_st x q).2)) ∧
        (∀ w ∈ D_st, ∀ c : ℂ, c ≠ 0 →
          φInv_st x (w.1, c • w.2) = ((φInv_st x w).1, c • (φInv_st x w).2)) ∧
        (∀ q ∈ h3Tube V' rZ' rTh', ∀ v : F1PhasePt,
          ∑ a : Fin 3, (φ_st x q).2 a * (fderiv ℂ (φ_st x) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
        (∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
          ∃ t' : ℂ, t' ≠ 0 ∧ φ_st x q = f1ContactToPhase (atlasCoord C0.phi (C0.Q x σ.1 σ.2 q2) i) t') ∧
        f1IsSheafLocalOpMap D_st (h3Tube V' rZ' rTh') (straight x) (φ_st x) ∧
        f1IsSheafLocalOpMap (h3Tube V' rZ' rTh') D_st (straightInv x) (φInv_st x) ∧
        (∀ V_s V_t V_r : Set F1PhasePt,
          IsOpen V_s → f1IsConic V_s → V_s ⊆ D_st →
          IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube V' rZ' rTh' →
          IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
          Set.MapsTo (φ_st x) V_t V_s → Set.MapsTo (φInv_st x) V_r V_t →
          ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (straightInv x (straight x P)) P) ∧
        (∀ V_t V_r V_i : Set F1PhasePt,
          IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube V' rZ' rTh' →
          IsOpen V_r → f1IsConic V_r → V_r ⊆ D_st →
          IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
          Set.MapsTo (φInv_st x) V_r V_t → Set.MapsTo (φ_st x) V_i V_r →
          ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight x (straightInv x P)) P) := by
  intro y0
  have hAt := hC0.1.1
  have _ := hDarb0
  obtain ⟨W_hol, hWhol_nhds, hQ_hol⟩ := hC0.1.2.2.1
  have hSky0 : IsSkyAt C0.O C0.phi C0.alpha C0.c C0.Q 0 := hC0.1.2.2.2.self_of_nhds
  obtain ⟨W_x, V, rZ, rTh, r_c, Phi_st, PhiInv_st, c_st,
    hOWx, h0Wx, _, hOV, _, hqiV, hrZ, hrTh, hr_c,
    hPhi_ana, hPhiInv_ana, hc_ana, hc0_ne, hPhi0_eq, hCon_st, hInv1, hInv2,
    _, hV_in, hφ_ana, hφ_in, hφ_hom, hφ_symp, hφ_lam0⟩ :=
    hB1_2 0 hWst_0 σ.1 σ.2 q_i i hIn
  obtain ⟨Ω1, r_src, r_tgt, r_rev, r_inv, k_st, kInv_st,
    hOΩ1, h0Ω1, hΩ1_sub, hr_rev_pos, hr_rev_le, hr_src_le,
    hr_inv_pos, hr_inv_le, hr_tgt_le, _, _, _, hSheaf_k, hSheaf_kInv, hInv_lr, hInv_rl, _, _⟩ :=
    h4as.1 MPt W_x 0 r_c Phi_st PhiInv_st c_st hOWx h0Wx hr_c
      hPhi_ana hPhiInv_ana hc_ana hc0_ne hCon_st hInv1 hInv2
  let a_neg : H2ContactPt := (0, ![-q_i.1, -q_i.2], ![0, 0])
  let a_pos : H2ContactPt := (0, ![q_i.1, q_i.2], ![0, 0])
  have hT_neg := h2cf.1 a_neg
  have hT_pos := h2cf.1 a_pos
  have ha_neg_inv : (-a_neg.1 - (a_neg.2.2 0 * a_neg.2.1 0 + a_neg.2.2 1 * a_neg.2.1 1),
      fun m => -a_neg.2.1 m, fun m => -a_neg.2.2 m) = a_pos := by
    refine Prod.ext (by simp [a_neg, a_pos]) (Prod.ext ?_ ?_)
    · ext m; fin_cases m <;> simp [a_neg, a_pos]
    · ext m; fin_cases m <;> simp [a_neg, a_pos]
  have ha_pos_inv : (-a_pos.1 - (a_pos.2.2 0 * a_pos.2.1 0 + a_pos.2.2 1 * a_pos.2.1 1),
      fun m => -a_pos.2.1 m, fun m => -a_pos.2.2 m) = a_neg := by
    refine Prod.ext (by simp [a_neg, a_pos]) (Prod.ext ?_ ?_)
    · ext m; fin_cases m <;> simp [a_neg, a_pos]
    · ext m; fin_cases m <;> simp [a_neg, a_pos]
  let Φ_sym : MPt → F1PhasePt → F1PhasePt := fun x =>
    f1ContactSymplect (fun y => h2ToP9Pt (Phi_st x (p9ToH2Pt y))) (fun y => c_st x (p9ToH2Pt y))
  let ΦInv_sym : MPt → F1PhasePt → F1PhasePt := fun x =>
    f1ContactSymplect (fun y => h2ToP9Pt (PhiInv_st x (p9ToH2Pt y))) (fun y => (c_st x (PhiInv_st x (p9ToH2Pt y)))⁻¹)
  let φ_st : MPt → F1PhasePt → F1PhasePt := fun x =>
    f1ContactSymplect (fun y => h2ToP9Pt (Phi_st x (h2ContactTrans a_neg (p9ToH2Pt y))))
      (fun y => c_st x (h2ContactTrans a_neg (p9ToH2Pt y)))
  let φInv_st : MPt → F1PhasePt → F1PhasePt := fun x w =>
    h2ContactTransPhase a_pos (ΦInv_sym x w)
  let straight : MPt → F1ZSym → F1ZSym := fun x P => h2ContactTransOpLift a_neg (k_st x P)
  let straightInv : MPt → F1ZSym → F1ZSym := fun x Q => kInv_st x (h2ContactTransOpLift a_pos Q)
  -- Shrink (Ω_st, V', rZ', rTh') so h3Tube V' rZ' rTh' maps into U_inv, PhiInv ∘ Phi = id, c_st ≠ 0
  have hInv1_ev := Metric.eventually_nhds_iff.mp hInv1
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hInv1_ev
  have hInv2_ev := Metric.eventually_nhds_iff.mp hInv2
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hInv2_ev
  have hc_cont0 : ContinuousAt (fun p : MPt × H2ContactPt => c_st p.1 p.2) (0, 0) :=
    (hc_ana (0, 0) ⟨h0Wx, Metric.mem_ball_self hr_c⟩).continuousAt
  obtain ⟨δ3, hδ3_pos, hδ3⟩ := Metric.eventually_nhds_iff.mp (hc_cont0.preimage_mem_nhds (isOpen_ne.mem_nhds hc0_ne))
  obtain ⟨ε_V0, hεV0_pos, hεV0⟩ := Metric.isOpen_iff.mp hOV ![q_i.1, q_i.2] hqiV
  let r_small : ℝ := min (min (r_inv / 2) (δ1 / 2)) (δ3 / 2)
  have hr_small_pos : 0 < r_small := lt_min (lt_min (half_pos hr_inv_pos) (half_pos hδ1_pos)) (half_pos hδ3_pos)
  let ε_V : ℝ := min ε_V0 r_small
  let rZ' : ℝ := min rZ r_small
  let rTh' : ℝ := min rTh r_small
  have hεV_pos : 0 < ε_V := lt_min hεV0_pos hr_small_pos
  have hrZ'_pos : 0 < rZ' := lt_min hrZ hr_small_pos
  have hrTh'_pos : 0 < rTh' := lt_min hrTh hr_small_pos
  let V' : Set H3ModQ := Metric.ball ![q_i.1, q_i.2] ε_V
  have hV'_sub : V' ⊆ V := (Metric.ball_subset_ball (min_le_left _ _)).trans hεV0
  have hTube'_sub : h3Tube V' rZ' rTh' ⊆ h3Tube V rZ rTh := fun q hq =>
    ⟨hq.1, hV'_sub hq.2.1, lt_of_lt_of_le hq.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2 (min_le_left _ _)⟩
  have hTube'_norm : ∀ q ∈ h3Tube V' rZ' rTh',
      ‖h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact q))‖ < r_small := by
    intro q hq
    rw [Prod.norm_def, Prod.norm_def]
    refine max_lt ?_ (max_lt ?_ ?_)
    · have hz : (h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact q))).1 = q.1 0 := by
        simp [h2ContactTrans, a_neg, p9ToH2Pt, f1PhaseToContact]
      rw [hz]; exact lt_of_lt_of_le hq.2.2.1 (min_le_right _ _)
    · rw [pi_norm_lt_iff hr_small_pos]; intro m
      have hqm : (h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact q))).2.1 m = h3BaseQ q m - (![q_i.1, q_i.2] : H3ModQ) m := by
        fin_cases m <;> simp [h2ContactTrans, a_neg, p9ToH2Pt, f1PhaseToContact, h3BaseQ, sub_eq_add_neg]
      rw [hqm, ← dist_eq_norm]
      exact ((dist_le_pi_dist (h3BaseQ q) ![q_i.1, q_i.2] m).trans_lt (Metric.mem_ball.mp hq.2.1)).trans_le (min_le_right _ _)
    · rw [pi_norm_lt_iff hr_small_pos]; intro m; fin_cases m
      · change ‖(h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact q))).2.2 0‖ < r_small
        have : (h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact q))).2.2 0 = q.2 1 / q.2 0 := by
          simp [h2ContactTrans, a_neg, p9ToH2Pt, f1PhaseToContact]
        rw [this]; exact lt_of_lt_of_le hq.2.2.2.1 (min_le_right _ _)
      · change ‖(h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact q))).2.2 1‖ < r_small
        have : (h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact q))).2.2 1 = q.2 2 / q.2 0 := by
          simp [h2ContactTrans, a_neg, p9ToH2Pt, f1PhaseToContact]
        rw [this]; exact lt_of_lt_of_le hq.2.2.2.2 (min_le_right _ _)
  have hTube'_Uinv : Set.MapsTo (h2ContactTransPhase a_neg) (h3Tube V' rZ' rTh') (h2ConicTube 0 r_inv) := by
    intro q hq
    refine ⟨by show (h2ContactTransPhase a_neg q).2 0 ≠ 0; rw [(hT_neg.2.2.2.2.1 q).2.2]; exact hq.1, ?_⟩
    rw [h4c1_h2ContactTransPhase_to_contact a_neg hq.1, h4c1_p9ToH2_h2ToP9, sub_zero]
    exact (hTube'_norm q hq).trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (half_lt_self hr_inv_pos).le)
  -- Choose Ω_st and ρ_st so PhiInv_st maps Ω_st × B(y0, ρ_st) into tube ball and avoids ℙ¹×ℙ¹ \ V'
  have hPhiInv0 : PhiInv_st 0 (p9ToH2Pt y0) = 0 := by
    have h1 := hδ1 (y := (0, 0)) (by simp [hδ1_pos])
    dsimp only at h1; rwa [hPhi0_eq] at h1
  have hCont_PhiInv : ContinuousAt (fun p : MPt × P9Pt => PhiInv_st p.1 (p9ToH2Pt p.2)) (0, y0) := by
    have hA : ContinuousAt (fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2) (0, p9ToH2Pt y0) := by
      have h0 := (hPhiInv_ana (0, Phi_st 0 0) ⟨h0Wx, Metric.mem_ball_self hr_c⟩).continuousAt
      rwa [hPhi0_eq] at h0
    exact ContinuousAt.comp (g := fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2)
      (f := fun p : MPt × P9Pt => (p.1, p9ToH2Pt p.2)) hA
      (continuousAt_fst.prodMk (h4c1_p9ToH2_clm.continuous.continuousAt.comp continuousAt_snd))
  let r_in : ℝ := min (min rZ' (min ε_V rTh')) r_small
  have hr_in_pos : 0 < r_in := lt_min (lt_min hrZ'_pos (lt_min hεV_pos hrTh'_pos)) hr_small_pos
  obtain ⟨δ_in, hδin_pos, hδin⟩ := Metric.eventually_nhds_iff.mp
    (hCont_PhiInv.preimage_mem_nhds (by show Metric.ball (0 : H2ContactPt) r_in ∈ 𝓝 (PhiInv_st 0 (p9ToH2Pt y0)); rw [hPhiInv0]; exact Metric.ball_mem_nhds 0 hr_in_pos))
  -- Avoid ℙ¹ × ℙ¹ \ V' on C0.Q 0 using h4c1_p1p1_image_rel_closed
  have hAvoid_open : ∀ ab1 ab2 : Bool,
      IsOpen {y ∈ C0.U i | ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        ¬ ((ab1 ≠ σ.1 → w.1 ≠ 0) ∧ (ab2 ≠ σ.2 → w.2 ≠ 0) ∧
          (![(p1p1Coord (ab1, ab2) σ w).1, (p1p1Coord (ab1, ab2) σ w).2] : H3ModQ) ∈ V') →
        ¬ AtlasSame C0.O C0.phi (i, y) (C0.Q 0 ab1 ab2 w)} := by
    intro ab1 ab2
    let U_in : Set (ℂ × ℂ) := {w | (ab1 ≠ σ.1 → w.1 ≠ 0) ∧ (ab2 ≠ σ.2 → w.2 ≠ 0) ∧
      (![(p1p1Coord (ab1, ab2) σ w).1, (p1p1Coord (ab1, ab2) σ w).2] : H3ModQ) ∈ V'}
    have hOU_in : IsOpen U_in := by
      rw [Metric.isOpen_iff]; intro w ⟨hw1, hw2, hwV⟩
      have hCont_p : ContinuousAt (fun z : ℂ × ℂ => (![(p1p1Coord (ab1, ab2) σ z).1, (p1p1Coord (ab1, ab2) σ z).2] : H3ModQ)) w := by
        refine continuousAt_pi.mpr fun m => ?_
        fin_cases m
        · change ContinuousAt (fun z : ℂ × ℂ => if ab1 = σ.1 then z.1 else z.1⁻¹) w
          by_cases h : ab1 = σ.1
          · simp only [h, ↓reduceIte]; exact continuous_fst.continuousAt
          · simp only [h, ↓reduceIte]; exact continuous_fst.continuousAt.inv₀ (hw1 h)
        · change ContinuousAt (fun z : ℂ × ℂ => if ab2 = σ.2 then z.2 else z.2⁻¹) w
          by_cases h : ab2 = σ.2
          · simp only [h, ↓reduceIte]; exact continuous_snd.continuousAt
          · simp only [h, ↓reduceIte]; exact continuous_snd.continuousAt.inv₀ (hw2 h)
      have h1 : ∀ᶠ z : ℂ × ℂ in 𝓝 w, ab1 ≠ σ.1 → z.1 ≠ 0 := by
        by_cases h : ab1 = σ.1
        · exact Filter.Eventually.of_forall fun _ hc => absurd h hc
        · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hw1 h))] with z hz _
          exact hz
      have h2 : ∀ᶠ z : ℂ × ℂ in 𝓝 w, ab2 ≠ σ.2 → z.2 ≠ 0 := by
        by_cases h : ab2 = σ.2
        · exact Filter.Eventually.of_forall fun _ hc => absurd h hc
        · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hw2 h))] with z hz _
          exact hz
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and (hCont_p.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hwV))))
      exact ⟨r, hr_pos, fun z hz => hr (Metric.mem_ball.mp hz)⟩
    let K_z : Set (ℂ × ℂ) := (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) \ U_in
    have hK_z : IsCompact K_z :=
      ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).diff hOU_in
    have hOp := h4c1_p1p1_image_rel_closed hAt (mem_of_mem_nhds hWhol_nhds) ab1 ab2 (hQ_hol ab1 ab2) hK_z i
    convert hOp using 1; ext y; simp only [Set.mem_ofPred_eq, K_z, U_in, Set.mem_sdiff, Set.mem_prod,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro ⟨hyU, h⟩; exact ⟨hyU, fun w ⟨⟨hw1, hw2⟩, hnout⟩ => h w hw1 hw2 hnout⟩
    · intro ⟨hyU, h⟩; exact ⟨hyU, fun w hw1 hw2 hnout => h w ⟨⟨hw1, hw2⟩, hnout⟩⟩
  have hy0_U : y0 ∈ C0.U i := (hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ _ hIn)
  have hy0_avoid : ∀ ab1 ab2 : Bool, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
      ¬ ((ab1 ≠ σ.1 → w.1 ≠ 0) ∧ (ab2 ≠ σ.2 → w.2 ≠ 0) ∧
        (![(p1p1Coord (ab1, ab2) σ w).1, (p1p1Coord (ab1, ab2) σ w).2] : H3ModQ) ∈ V') →
      ¬ AtlasSame C0.O C0.phi (i, y0) (C0.Q 0 ab1 ab2 w) := by
    intro ab1 ab2 w _ _ hnout hS
    have hSameQ : AtlasSame C0.O C0.phi (C0.Q 0 σ.1 σ.2 q_i) (C0.Q 0 ab1 ab2 w) :=
      h4c1_atlas_same_trans hAt (show AtlasSame C0.O C0.phi (C0.Q 0 σ.1 σ.2 q_i) (i, y0) from ⟨hIn, rfl⟩) hS
    have hP := hSky0.2.1.1 σ.1 σ.2 q_i ab1 ab2 w hSameQ
    have hP' := h4c1_p1p1Same_symm hP
    obtain ⟨h1, h2, hEq⟩ := h4c1_p1p1Same_eq_coord (σ := (ab1, ab2)) (τ := σ) hP'
    exact hnout ⟨h1, h2, by rw [← hEq]; exact Metric.mem_ball_self hεV_pos⟩
  have hO_all : IsOpen ((⋂ ab1 : Bool, ⋂ ab2 : Bool,
      {y ∈ C0.U i | ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        ¬ ((ab1 ≠ σ.1 → w.1 ≠ 0) ∧ (ab2 ≠ σ.2 → w.2 ≠ 0) ∧
          (![(p1p1Coord (ab1, ab2) σ w).1, (p1p1Coord (ab1, ab2) σ w).2] : H3ModQ) ∈ V') →
        ¬ AtlasSame C0.O C0.phi (i, y) (C0.Q 0 ab1 ab2 w)}) ∩ C0.U i) :=
    (isOpen_iInter_of_finite fun ab1 => isOpen_iInter_of_finite fun ab2 => hAvoid_open ab1 ab2).inter (hAt.1 i)
  obtain ⟨ρ_av, hρav_pos, hρav⟩ := Metric.isOpen_iff.mp hO_all y0
    ⟨Set.mem_iInter.mpr fun ab1 => Set.mem_iInter.mpr fun ab2 => ⟨hy0_U, hy0_avoid ab1 ab2⟩, hy0_U⟩
  obtain ⟨δ_Ω1, hδΩ1_pos, hδΩ1⟩ := Metric.isOpen_iff.mp hOΩ1 0 h0Ω1
  let δ_x : ℝ := min (min δ_Ω1 δ_in) (min (min δ1 δ2) δ3)
  let ρ_st : ℝ := min (min ρ_av δ_in) (min r_rev δ2)
  have hδx_pos : 0 < δ_x := lt_min (lt_min hδΩ1_pos hδin_pos) (lt_min (lt_min hδ1_pos hδ2_pos) hδ3_pos)
  have hρst_pos : 0 < ρ_st := lt_min (lt_min hρav_pos hδin_pos) (lt_min hr_rev_pos hδ2_pos)
  let Ω_st : Set MPt := Metric.ball (0 : MPt) δ_x
  let D_st : Set F1PhasePt := {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 ρ_st}
  have hΩ_sub1 : Ω_st ⊆ Ω1 := (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hδΩ1
  have hDst_Urev : D_st ⊆ h2ConicTube (Phi_st 0 0) r_rev := by
    rw [hPhi0_eq, h4c1_h2ConicTube_eq]
    exact fun q hq => ⟨hq.1, Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq.2⟩
  have hDst_Usrc : D_st ⊆ h2ConicTube (Phi_st 0 0) r_src := fun q hq =>
    ⟨hq.1, lt_of_lt_of_le (hDst_Urev hq).2 hr_rev_le⟩
  have hρst_sub : Metric.ball y0 ρ_st ⊆ C0.U i := fun y hy =>
    (hρav (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy)).2
  have hρst_av : ∀ ab1 ab2 y, y ∈ Metric.ball y0 ρ_st → ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
      ¬ ((ab1 ≠ σ.1 → w.1 ≠ 0) ∧ (ab2 ≠ σ.2 → w.2 ≠ 0) ∧
        (![(p1p1Coord (ab1, ab2) σ w).1, (p1p1Coord (ab1, ab2) σ w).2] : H3ModQ) ∈ V') →
      ¬ AtlasSame C0.O C0.phi (i, y) (C0.Q 0 ab1 ab2 w) := fun ab1 ab2 y hy => by
    have hm := (hρav (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy)).1
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp hm ab1) ab2).2
  refine ⟨Ω_st, V', rZ', rTh', ρ_st, φ_st, φInv_st, straight, straightInv,
    Metric.isOpen_ball, Metric.mem_ball_self hδx_pos, Metric.isOpen_ball, (convex_ball _ _).isPreconnected,
    Metric.mem_ball_self hεV_pos, hrZ'_pos, hrTh'_pos, hρst_pos, hρst_sub, hρst_av, fun x hx => ?_⟩
  have hx1 : x ∈ Ω1 := hΩ_sub1 hx
  have hxWx : x ∈ W_x := hΩ1_sub hx1
  have hx_lt_δ1 : dist x 0 < δ1 := lt_of_lt_of_le (Metric.mem_ball.mp hx) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx_lt_δ2 : dist x 0 < δ2 := lt_of_lt_of_le (Metric.mem_ball.mp hx) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx_lt_δ3 : dist x 0 < δ3 := lt_of_lt_of_le (Metric.mem_ball.mp hx) ((min_le_right _ _).trans (min_le_right _ _))
  have hx_lt_δin : dist x 0 < δ_in := lt_of_lt_of_le (Metric.mem_ball.mp hx) ((min_le_left _ _).trans (min_le_right _ _))
  have hPhi_st_eq : ∀ q ∈ h3Tube V' rZ' rTh', φ_st x q = Φ_sym x (h2ContactTransPhase a_neg q) := fun q hq => by
    dsimp only [φ_st, Φ_sym, f1ContactSymplect]
    rw [h4c1_h2ContactTransPhase_to_contact a_neg hq.1, h4c1_p9ToH2_h2ToP9, (hT_neg.2.2.2.2.1 q).2.2]
  have hPhiInv_ball : ∀ y ∈ Metric.ball y0 ρ_st, ‖PhiInv_st x (p9ToH2Pt y)‖ < r_in := fun y hy => by
    have hd : dist (x, y) (0, y0) < δ_in := by
      rw [Prod.dist_eq]; exact max_lt hx_lt_δin (lt_of_lt_of_le (Metric.mem_ball.mp hy) ((min_le_left _ _).trans (min_le_right _ _)))
    simpa [Metric.mem_ball, dist_zero_right] using hδin hd
  have hc_st_nz_inv : ∀ y ∈ Metric.ball y0 ρ_st, c_st x (PhiInv_st x (p9ToH2Pt y)) ≠ 0 := fun y hy => by
    have h1 := hPhiInv_ball y hy
    have hd : dist (x, PhiInv_st x (p9ToH2Pt y)) (0, 0) < δ3 := by
      rw [Prod.dist_eq]; exact max_lt hx_lt_δ3 (by rw [dist_zero_right]; exact h1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (half_lt_self hδ3_pos).le)))
    exact hδ3 hd
  have hMap_inv : Set.MapsTo (φInv_st x) D_st (h3Tube V' rZ' rTh') := by
    intro w hw
    have hyB : f1PhaseToContact w ∈ Metric.ball y0 ρ_st := hw.2
    have hnorm := hPhiInv_ball _ hyB
    have hcnz := hc_st_nz_inv _ hyB
    have hp0_inv : (ΦInv_sym x w).2 0 ≠ 0 := by
      dsimp only [ΦInv_sym, f1ContactSymplect, f1ContactToPhase]
      rw [inv_inv]; exact mul_ne_zero hcnz hw.1
    have hpt_eq : f1PhaseToContact (φInv_st x w) =
        h2ToP9Pt (h2ContactTrans a_pos (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w)))) := by
      dsimp only [φInv_st]
      rw [h4c1_h2ContactTransPhase_to_contact a_pos hp0_inv]
      have hp0_inv' : (c_st x (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))))⁻¹⁻¹ * w.2 0 ≠ 0 := hp0_inv
      dsimp only [ΦInv_sym, f1ContactSymplect]
      rw [h4c1_phaseToContact_contactToPhase _ hp0_inv', h4c1_p9ToH2_h2ToP9]
    have h1_lt : ‖(PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).1‖ < rZ' :=
      (le_max_left _ _).trans_lt (hnorm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hq_lt : ‖(PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).2.1‖ < ε_V :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hnorm.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hp_lt : ‖(PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).2.2‖ < rTh' :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hnorm.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hp0_fin : (φInv_st x w).2 0 ≠ 0 := by rw [show (φInv_st x w).2 0 = (ΦInv_sym x w).2 0 from (hT_pos.2.2.2.2.1 _).2.2]; exact hp0_inv
    refine ⟨hp0_fin, ?_, ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hεV_pos]; intro m
      have hcoord : h3BaseQ (φInv_st x w) m = (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).2.1 m + (![q_i.1, q_i.2] : H3ModQ) m := by
        have h0 := congrArg (fun v : P9Pt => v 1) hpt_eq
        have h4 := congrArg (fun v : P9Pt => v 4) hpt_eq
        fin_cases m
        · simpa [h3BaseQ, f1PhaseToContact, h2ToP9Pt, h2ContactTrans, a_pos] using h0
        · simpa [h3BaseQ, f1PhaseToContact, h2ToP9Pt, h2ContactTrans, a_pos] using h4
      rw [hcoord, dist_eq_norm, add_sub_cancel_right]
      exact (norm_le_pi_norm _ m).trans_lt hq_lt
    · have h0 := congrArg (fun v : P9Pt => v 0) hpt_eq
      have hzeq : (φInv_st x w).1 0 = (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).1 := by
        simpa [f1PhaseToContact, h2ToP9Pt, h2ContactTrans, a_pos] using h0
      rw [hzeq]; exact h1_lt
    · have h2 := congrArg (fun v : P9Pt => v 2) hpt_eq
      have hpeq : (φInv_st x w).2 1 / (φInv_st x w).2 0 = (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).2.2 0 := by
        simpa [f1PhaseToContact, h2ToP9Pt, h2ContactTrans, a_pos] using h2
      rw [hpeq]; exact (norm_le_pi_norm _ 0).trans_lt hp_lt
    · have h3 := congrArg (fun v : P9Pt => v 3) hpt_eq
      have hpeq : (φInv_st x w).2 2 / (φInv_st x w).2 0 = (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))).2.2 1 := by
        simpa [f1PhaseToContact, h2ToP9Pt, h2ContactTrans, a_pos] using h3
      rw [hpeq]; exact (norm_le_pi_norm _ 1).trans_lt hp_lt
  have hInv_lr_pt : ∀ q ∈ h3Tube V' rZ' rTh', φInv_st x (φ_st x q) = q := by
    intro q hq
    let u := h2ContactTrans a_neg (p9ToH2Pt (f1PhaseToContact q))
    have hu_norm : ‖u‖ < r_small := hTube'_norm q hq
    have hInv_u : PhiInv_st x (Phi_st x u) = u := by
      have hd : dist (x, u) (0, 0) < δ1 := by
        rw [Prod.dist_eq]; exact max_lt hx_lt_δ1 (by rw [dist_zero_right]; exact hu_norm.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (half_lt_self hδ1_pos).le))
      exact hδ1 hd
    have hcnz_u : c_st x u ≠ 0 := by
      have hd : dist (x, u) (0, 0) < δ3 := by
        rw [Prod.dist_eq]; exact max_lt hx_lt_δ3 (by rw [dist_zero_right]; exact hu_norm.trans_le ((min_le_right _ _).trans (half_lt_self hδ3_pos).le))
      exact hδ3 hd
    have hΦ_sec : (φ_st x q).2 0 ≠ 0 := (hφ_in x hxWx q (hTube'_sub hq)).1
    have hP2C_φ : f1PhaseToContact (φ_st x q) = h2ToP9Pt (Phi_st x u) :=
      h4c1_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcnz_u) hq.1)
    have hP0_φ : (φ_st x q).2 0 = (c_st x u)⁻¹ * q.2 0 := rfl
    have hSym_eq : ΦInv_sym x (φ_st x q) = h2ContactTransPhase a_neg q := by
      have hp0_lhs : (ΦInv_sym x (φ_st x q)).2 0 ≠ 0 := by
        change (c_st x (PhiInv_st x (p9ToH2Pt (f1PhaseToContact (φ_st x q)))))⁻¹⁻¹ * (φ_st x q).2 0 ≠ 0
        rw [hP2C_φ, h4c1_p9ToH2_h2ToP9, hInv_u, hP0_φ, inv_inv, mul_inv_cancel_left₀ hcnz_u]
        exact hq.1
      have hp0_lhs' : (c_st x (PhiInv_st x (p9ToH2Pt (f1PhaseToContact (φ_st x q)))))⁻¹⁻¹ * (φ_st x q).2 0 ≠ 0 := hp0_lhs
      have h1 : f1PhaseToContact (ΦInv_sym x (φ_st x q)) = f1PhaseToContact (h2ContactTransPhase a_neg q) := by
        dsimp only [ΦInv_sym, f1ContactSymplect]
        rw [h4c1_phaseToContact_contactToPhase _ hp0_lhs', hP2C_φ, h4c1_p9ToH2_h2ToP9, hInv_u,
          h4c1_h2ContactTransPhase_to_contact a_neg hq.1]
      have h2 : (ΦInv_sym x (φ_st x q)).2 0 = (h2ContactTransPhase a_neg q).2 0 := by
        change (c_st x (PhiInv_st x (p9ToH2Pt (f1PhaseToContact (φ_st x q)))))⁻¹⁻¹ * (φ_st x q).2 0 = _
        rw [hP2C_φ, h4c1_p9ToH2_h2ToP9, hInv_u, hP0_φ, inv_inv, mul_inv_cancel_left₀ hcnz_u,
          (hT_neg.2.2.2.2.1 q).2.2]
      have hS1 : f1ContactToPhase (f1PhaseToContact (ΦInv_sym x (φ_st x q))) ((ΦInv_sym x (φ_st x q)).2 0) =
          ΦInv_sym x (φ_st x q) :=
        Prod.ext (by ext m; fin_cases m <;> rfl) (by ext m; fin_cases m <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hp0_lhs])
      have hp0_rhs : (h2ContactTransPhase a_neg q).2 0 ≠ 0 := by rw [(hT_neg.2.2.2.2.1 q).2.2]; exact hq.1
      have hS2 : f1ContactToPhase (f1PhaseToContact (h2ContactTransPhase a_neg q)) ((h2ContactTransPhase a_neg q).2 0) =
          h2ContactTransPhase a_neg q :=
        Prod.ext (by ext m; fin_cases m <;> rfl) (by ext m; fin_cases m <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hp0_rhs])
      rw [← hS1, h1, h2, hS2]
    dsimp only [φInv_st]; rw [hSym_eq]
    have h := (hT_neg.2.2.2.2.1 q).1; rwa [ha_neg_inv] at h
  have hInv_rl_pt : ∀ w ∈ D_st, φ_st x (φInv_st x w) = w := by
    intro w hw
    have hyB : f1PhaseToContact w ∈ Metric.ball y0 ρ_st := hw.2
    have hInv_w : Phi_st x (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))) = p9ToH2Pt (f1PhaseToContact w) := by
      have hd : dist (x, p9ToH2Pt (f1PhaseToContact w)) (0, Phi_st 0 0) < δ2 := by
        rw [Prod.dist_eq, hPhi0_eq, h4c1_p9ToH2_dist]
        exact max_lt hx_lt_δ2 (lt_of_lt_of_le (Metric.mem_ball.mp hyB) ((min_le_right _ _).trans (min_le_right _ _)))
      exact hδ2 hd
    have hcnz := hc_st_nz_inv _ hyB
    have hMem := hMap_inv hw
    rw [hPhi_st_eq _ hMem]
    dsimp only [φInv_st]
    have hcancel : h2ContactTransPhase a_neg (h2ContactTransPhase a_pos (ΦInv_sym x w)) = ΦInv_sym x w := by
      have h := (hT_pos.2.2.2.2.1 (ΦInv_sym x w)).1; rwa [ha_pos_inv] at h
    rw [hcancel]
    have hp0_inv : (ΦInv_sym x w).2 0 ≠ 0 := by
      dsimp only [ΦInv_sym, f1ContactSymplect, f1ContactToPhase]
      rw [inv_inv]; exact mul_ne_zero hcnz hw.1
    have hp0_inv' : (c_st x (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))))⁻¹⁻¹ * w.2 0 ≠ 0 := hp0_inv
    have hP2C_inv : f1PhaseToContact (ΦInv_sym x w) = h2ToP9Pt (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))) :=
      h4c1_phaseToContact_contactToPhase _ hp0_inv'
    have hP0_inv : (ΦInv_sym x w).2 0 = (c_st x (PhiInv_st x (p9ToH2Pt (f1PhaseToContact w))))⁻¹⁻¹ * w.2 0 := rfl
    have hp0_lhs : (Φ_sym x (ΦInv_sym x w)).2 0 ≠ 0 := by
      change (c_st x (p9ToH2Pt (f1PhaseToContact (ΦInv_sym x w))))⁻¹ * (ΦInv_sym x w).2 0 ≠ 0
      rw [hP2C_inv, h4c1_p9ToH2_h2ToP9, hP0_inv, inv_inv, inv_mul_cancel_left₀ hcnz]
      exact hw.1
    have hp0_lhs' : (c_st x (p9ToH2Pt (f1PhaseToContact (ΦInv_sym x w))))⁻¹ * (ΦInv_sym x w).2 0 ≠ 0 := hp0_lhs
    have h1 : f1PhaseToContact (Φ_sym x (ΦInv_sym x w)) = f1PhaseToContact w := by
      dsimp only [Φ_sym, f1ContactSymplect]
      rw [h4c1_phaseToContact_contactToPhase _ hp0_lhs', hP2C_inv, h4c1_p9ToH2_h2ToP9, hInv_w, h4c1_h2ToP9_p9ToH2]
    have h2 : (Φ_sym x (ΦInv_sym x w)).2 0 = w.2 0 := by
      change (c_st x (p9ToH2Pt (f1PhaseToContact (ΦInv_sym x w))))⁻¹ * (ΦInv_sym x w).2 0 = w.2 0
      rw [hP2C_inv, h4c1_p9ToH2_h2ToP9, hP0_inv, inv_inv, inv_mul_cancel_left₀ hcnz]
    have hS1 : f1ContactToPhase (f1PhaseToContact (Φ_sym x (ΦInv_sym x w))) ((Φ_sym x (ΦInv_sym x w)).2 0) =
        Φ_sym x (ΦInv_sym x w) :=
      Prod.ext (by ext m; fin_cases m <;> rfl) (by ext m; fin_cases m <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hp0_lhs])
    have hS2 : f1ContactToPhase (f1PhaseToContact w) (w.2 0) = w :=
      Prod.ext (by ext m; fin_cases m <;> rfl) (by ext m; fin_cases m <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hw.1])
    rw [← hS1, h1, h2, hS2]
  have hAna_inv : AnalyticOnNhd ℂ (φInv_st x) D_st := by
    have hPhiInv_y : AnalyticOnNhd ℂ (fun y : P9Pt => h2ToP9Pt (PhiInv_st x (p9ToH2Pt y))) (Metric.ball y0 ρ_st) := fun y hy => by
      have hyM : p9ToH2Pt y ∈ Metric.ball (Phi_st 0 0) r_c := by
        rw [hPhi0_eq, Metric.mem_ball, h4c1_p9ToH2_dist]
        exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (((min_le_right _ _).trans (min_le_left _ _)).trans (hr_rev_le.trans hr_src_le))
      exact AnalyticAt.comp (g := h2ToP9Pt) (h4c1_h2ToP9_clm.analyticAt _)
        (AnalyticAt.comp (g := fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2)
          (f := fun y' : P9Pt => (x, p9ToH2Pt y'))
          (hPhiInv_ana (x, p9ToH2Pt y) ⟨hxWx, hyM⟩)
          (h4c1_analyticAt_prodMk (f := fun _ : P9Pt => x) analyticAt_const (h4c1_p9ToH2_clm.analyticAt y)))
    have hc_y : AnalyticOnNhd ℂ (fun y : P9Pt => (c_st x (PhiInv_st x (p9ToH2Pt y)))⁻¹) (Metric.ball y0 ρ_st) := fun y hy => by
      have huM : PhiInv_st x (p9ToH2Pt y) ∈ Metric.ball (0 : H2ContactPt) r_c := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (hPhiInv_ball y hy).trans_le (((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans ((half_lt_self hr_inv_pos).le.trans (hr_inv_le.trans hr_tgt_le)))
      have hyM : p9ToH2Pt y ∈ Metric.ball (Phi_st 0 0) r_c := by
        rw [hPhi0_eq, Metric.mem_ball, h4c1_p9ToH2_dist]
        exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (((min_le_right _ _).trans (min_le_left _ _)).trans (hr_rev_le.trans hr_src_le))
      have hP_at : AnalyticAt ℂ (fun y' : P9Pt => PhiInv_st x (p9ToH2Pt y')) y :=
        AnalyticAt.comp (g := fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2)
          (f := fun y' : P9Pt => (x, p9ToH2Pt y'))
          (hPhiInv_ana (x, p9ToH2Pt y) ⟨hxWx, hyM⟩)
          (h4c1_analyticAt_prodMk (f := fun _ : P9Pt => x) analyticAt_const (h4c1_p9ToH2_clm.analyticAt y))
      exact (AnalyticAt.comp (g := fun p : MPt × H2ContactPt => c_st p.1 p.2)
        (f := fun y' : P9Pt => (x, PhiInv_st x (p9ToH2Pt y')))
        (hc_ana (x, PhiInv_st x (p9ToH2Pt y)) ⟨hxWx, huM⟩)
        (h4c1_analyticAt_prodMk (f := fun _ : P9Pt => x) analyticAt_const hP_at)).inv (hc_st_nz_inv y hy)
    have hΦInv_ana : AnalyticOnNhd ℂ (ΦInv_sym x) D_st := by
      intro w hw
      have hp0 := hw.1
      have hp2c : AnalyticAt ℂ f1PhaseToContact w := by
        refine h4c1_analyticAt_pi fun m => ?_
        have hy : ∀ k : Fin 3, AnalyticAt ℂ (fun z : F1PhasePt => z.1 k) w := fun k =>
          ((h4c1_proj 3 k).analyticAt w.1).comp analyticAt_fst
        have hp : ∀ k : Fin 3, AnalyticAt ℂ (fun z : F1PhasePt => z.2 k) w := fun k =>
          ((h4c1_proj 3 k).analyticAt w.2).comp analyticAt_snd
        fin_cases m
        · exact hy 0
        · exact hy 1
        · exact (hp 1).div (hp 0) hp0
        · exact (hp 2).div (hp 0) hp0
        · exact hy 2
      have h1 := (hPhiInv_y _ hw.2).comp hp2c
      have h2 := ((hc_y _ hw.2).comp hp2c).inv (inv_ne_zero (hc_st_nz_inv _ hw.2))
      have ht := h2.mul (((h4c1_proj 3 0).analyticAt w.2).comp analyticAt_snd)
      refine AnalyticAt.prod ?_ ?_
      · refine h4c1_analyticAt_pi fun m => ?_; fin_cases m
        · exact ((h4c1_proj 5 0).analyticAt _).comp h1
        · exact ((h4c1_proj 5 1).analyticAt _).comp h1
        · exact ((h4c1_proj 5 4).analyticAt _).comp h1
      · refine h4c1_analyticAt_pi fun m => ?_; fin_cases m
        · exact ht
        · exact ht.mul (((h4c1_proj 5 2).analyticAt _).comp h1)
        · exact ht.mul (((h4c1_proj 5 3).analyticAt _).comp h1)
    exact fun w hw => (h4c1_h2ContactTransPhase_analytic a_pos _).comp (hΦInv_ana w hw)
  have hImg_st : ∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V' rZ' rTh' →
      let V_mid := h2ContactTransPhase a_pos ⁻¹' V1
      IsOpen V_mid ∧ f1IsConic V_mid ∧ V_mid ⊆ h2ConicTube 0 r_inv ∧ V_mid ⊆ h2ConicTube 0 r_tgt ∧
      Set.MapsTo (h2ContactTransPhase a_neg) V1 V_mid ∧ Set.MapsTo (h2ContactTransPhase a_pos) V_mid V1 := by
    intro V1 hOV1 hCV1 hV1sub V_mid
    have hO : IsOpen V_mid := hOV1.preimage (continuous_iff_continuousAt.mpr fun q => (h4c1_h2ContactTransPhase_analytic a_pos q).continuousAt)
    have hC : f1IsConic V_mid := fun q hq c hc => by
      show h2ContactTransPhase a_pos (q.1, c • q.2) ∈ V1
      rw [h4c1_h2ContactTransPhase_conic]; exact hCV1 _ hq c hc
    have hSub_inv : V_mid ⊆ h2ConicTube 0 r_inv := fun q hq => by
      have hmem := hTube'_Uinv (hV1sub hq)
      have hcan := (hT_pos.2.2.2.2.1 q).1; rw [ha_pos_inv] at hcan; rwa [hcan] at hmem
    exact ⟨hO, hC, hSub_inv, fun q hq => ⟨(hSub_inv hq).1, lt_of_lt_of_le (hSub_inv hq).2 hr_inv_le⟩,
      fun q hq => by
        show h2ContactTransPhase a_pos (h2ContactTransPhase a_neg q) ∈ V1
        have hcan := (hT_neg.2.2.2.2.1 q).1; rw [ha_neg_inv] at hcan; rw [hcan]; exact hq,
      fun _ hq => hq⟩
  refine ⟨fun q hq => hV_in x hxWx q (hV'_sub hq),
    (hφ_ana x hxWx).mono hTube'_sub, hAna_inv, hMap_inv,
    fun q hq => ⟨(hφ_in x hxWx q (hTube'_sub hq)).1, (hφ_in x hxWx q (hTube'_sub hq)).2, hInv_lr_pt q hq⟩,
    hInv_rl_pt, fun q hq => hφ_hom x hxWx q (hTube'_sub hq),
    fun w hw c hc => by dsimp only [φInv_st, ΦInv_sym]; rw [h4c1_symplect_conic _ _ hc, h4c1_h2ContactTransPhase_conic],
    fun q hq => hφ_symp x hxWx q (hTube'_sub hq),
    fun q ⟨hq1, hq2⟩ => hφ_lam0 x hxWx q ⟨hTube'_sub hq1, hq2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro V_s V_t hOVs hCVs hVs hOVt hCVt hVt hMap
    let V_mid := h2ContactTransPhase a_pos ⁻¹' V_t
    have hM := hImg_st V_t hOVt hCVt hVt
    have hMap1 : Set.MapsTo (Φ_sym x) V_mid V_s := fun q hq => by
      have h1 := hPhi_st_eq (h2ContactTransPhase a_pos q) (hVt hq)
      have hcan := (hT_pos.2.2.2.2.1 q).1; rw [ha_pos_inv] at hcan; rw [hcan] at h1
      rw [← h1]; exact hMap hq
    have hL1 := hSheaf_k x hx1 V_s V_mid hOVs hCVs (hVs.trans hDst_Usrc) hM.1 hM.2.1 hM.2.2.2.1 hMap1
    have hL2 := h4c1_localOpMap_mono_tgt hOVt hCVt hM.2.2.2.2.1
      (hT_neg.2.2.2.2.2 V_mid hM.1 hM.2.1 (fun _ h => (hM.2.2.1 h).1)).2.2.2.1
    exact h4c1_localOpMap_congr_map (h4c1_localOpMap_comp hL1 hL2 hM.2.2.2.2.1)
      (fun q hq => (hPhi_st_eq q (hVt hq)).symm)
  · intro V_s V_t hOVs hCVs hVs hOVt hCVt hVt hMap
    let V_mid := h2ContactTransPhase a_pos ⁻¹' V_s
    have hM := hImg_st V_s hOVs hCVs hVs
    have hL1 := (hT_pos.2.2.2.2.2 V_s hOVs hCVs (hVs.trans fun _ h => h.1)).2.2.2.1
    have hMap2 : Set.MapsTo (ΦInv_sym x) V_t V_mid := fun w hw => hMap hw
    have hL2 := hSheaf_kInv x hx1 V_mid V_t hM.1 hM.2.1 hM.2.2.2.1 hOVt hCVt (hVt.trans hDst_Urev) hMap2
    have hC := h4c1_localOpMap_comp hL1 hL2 hMap2
    exact hC
  · intro V_s V_t V_r hOVs hCVs hVs hOVt hCVt hVt hOVr hCVr hVr hMap1 hMap2 m P hP
    let V_mid := h2ContactTransPhase a_pos ⁻¹' V_t
    have hM := hImg_st V_t hOVt hCVt hVt
    have hMap_k : Set.MapsTo (Φ_sym x) V_mid V_s := fun q hq => by
      have h1 := hPhi_st_eq (h2ContactTransPhase a_pos q) (hVt hq)
      have hcan := (hT_pos.2.2.2.2.1 q).1; rw [ha_pos_inv] at hcan; rw [hcan] at h1
      rw [← h1]; exact hMap1 hq
    have hMap_inv : Set.MapsTo (ΦInv_sym x) V_r V_mid := fun w hw => hMap2 hw
    have hkP : f1ZIsAnalytic m V_mid (k_st x P) :=
      (hSheaf_k x hx1 V_s V_mid hOVs hCVs (hVs.trans hDst_Usrc) hM.1 hM.2.1 hM.2.2.2.1 hMap_k).2.2.2.2.1 m P hP |>.1
    have hTcancel : f1ZEqOn V_mid (h2ContactTransOpLift a_pos (h2ContactTransOpLift a_neg (k_st x P))) (k_st x P) := by
      have h1 := (hT_neg.2.2.2.2.2 V_mid hM.1 hM.2.1 (fun _ h => (hM.2.2.1 h).1)).2.2.2.2.1 m (k_st x P) hkP
      rwa [ha_neg_inv] at h1
    have hCong := (hSheaf_kInv x hx1 V_mid V_r hM.1 hM.2.1 hM.2.2.2.1 hOVr hCVr (hVr.trans (hVs.trans hDst_Urev)) hMap_inv).1
      _ _ hTcancel
    have hLR := hInv_lr x hx1 V_s V_mid V_r hOVs hCVs (hVs.trans hDst_Usrc) hM.1 hM.2.1 hM.2.2.2.1
      hOVr hCVr (hVr.trans (hVs.trans hDst_Urev)) hVr hMap_k hMap_inv m P hP
    intro d q hq; exact (hCong d q hq).trans (hLR d q hq)
  · intro V_t V_r V_i hOVt hCVt hVt hOVr hCVr hVr hOVi hCVi hVi hMap1 hMap2 m P hP
    let V_mid_t := h2ContactTransPhase a_pos ⁻¹' V_t
    let V_mid_i := h2ContactTransPhase a_pos ⁻¹' V_i
    have hMt := hImg_st V_t hOVt hCVt hVt
    have hMi := hImg_st V_i hOVi hCVi (hVi.trans hVt)
    have hL_pos := (hT_pos.2.2.2.2.2 V_t hOVt hCVt (hVt.trans fun _ h => h.1)).2.2.2.1
    have hP_mid : f1ZIsAnalytic m V_mid_t (h2ContactTransOpLift a_pos P) := (hL_pos.2.2.2.2.1 m P hP).1
    have hMap_inv : Set.MapsTo (ΦInv_sym x) V_r V_mid_t := fun w hw => hMap1 hw
    have hMap_k : Set.MapsTo (Φ_sym x) V_mid_i V_r := fun q hq => by
      have h1 := hPhi_st_eq (h2ContactTransPhase a_pos q) (hVt (hVi hq))
      have hcan := (hT_pos.2.2.2.2.1 q).1; rw [ha_pos_inv] at hcan; rw [hcan] at h1
      rw [← h1]; exact hMap2 hq
    have hRL := hInv_rl x hx1 V_mid_t V_r V_mid_i hMt.1 hMt.2.1 hMt.2.2.2.1
      hOVr hCVr (hVr.trans hDst_Urev) hMi.1 hMi.2.1 hMi.2.2.1 (fun q hq => hVi hq)
      hMap_inv hMap_k m _ hP_mid
    have hL_neg := h4c1_localOpMap_mono_tgt hOVi hCVi hMi.2.2.2.2.1
      (hT_neg.2.2.2.2.2 V_mid_i hMi.1 hMi.2.1 (fun _ h => (hMi.2.2.1 h).1)).2.2.2.1
    have hCong := hL_neg.1 _ _ hRL
    have hCancel := (hT_pos.2.2.2.2.2 V_i hOVi hCVi ((hVi.trans hVt).trans fun _ h => h.1)).2.2.2.2.1 m P
      (h4c1_f1ZIsAnalytic_mono hOVi hCVi hVi hP)
    rw [ha_pos_inv] at hCancel
    intro d q hq; exact (hCong d q hq).trans (hCancel d q hq)
theorem S_9_7_prescribed_sky_straightening_v1_v1
    (h2 : T_h_2_contact_factor_v1) (h4a : T_h_4a_sheaf_contact_quant_v1)
    (hB1 : T_h_4b1_darboux_refinement_v2) :
    T_9_7_prescribed_sky_straightening_v1 := by
  intro Lam n C hC hDarb
  obtain ⟨W, hWN, _, hLocal⟩ := hB1.2.1 Lam (Fin n) C hC hDarb
  intro σ i q hq
  exact h4c1_part1_straight h2 h4a hC hDarb (mem_of_mem_nhds hWN) hLocal σ i q hq

end ProjectiveTwistorEinsteinGerms.Cards

end
