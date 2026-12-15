module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1_direct_rooted_quantizer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b1_darboux_refinement_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1a_cal_restrict_and_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1c_tau_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_root_germ_coordinate_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_fixed_slit_root_atlas_v1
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

/-!
# Proof of Appendix H.4 Block C1 (`S_h_4c1_direct_quantizer_v2_v1`)

Metric-free direct quantization functor `Q : ℭ_Λ → 𝔒_Λ` with unit `F(Q(C)) ≃ C` and
`h4HasOrder0SymbolLaw`, assembling `T_h_4c1a`, `T_h_4c1b`, and `T_h_4c1c` (ZERO `T_5_7` import).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private abbrev h4c1_proj (n : ℕ) (i : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) i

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


private lemma h4c1_p1p1Coord_self (σ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord σ σ q = q := by
  simp [p1p1Coord, p1FactorCoord]


private lemma h4c1_p1p1Coord_inv (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (_ : σ.1 ≠ τ.1 → q.1 ≠ 0) (_ : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    p1p1Coord τ σ (p1p1Coord σ τ q) = q := by
  ext <;> dsimp only [p1p1Coord, p1FactorCoord]
  · by_cases h : σ.1 = τ.1
    · simp [h]
    · have h' : τ.1 ≠ σ.1 := Ne.symm h
      simp [h, h', inv_inv]
  · by_cases h : σ.2 = τ.2
    · simp [h]
    · have h' : τ.2 ≠ σ.2 := Ne.symm h
      simp [h, h', inv_inv]


private lemma h4c1_p1p1Coord_comp (σ τ γ : P1P1Chart) (q : ℂ × ℂ)
    (_ : σ.1 ≠ τ.1 → q.1 ≠ 0) (_ : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    p1p1Coord τ γ (p1p1Coord σ τ q) = p1p1Coord σ γ q := by
  ext <;> dsimp only [p1p1Coord, p1FactorCoord]
  · cases hσ : σ.1 <;> cases hτ : τ.1 <;> cases hγ : γ.1 <;> simp [inv_inv]
  · cases hσ : σ.2 <;> cases hτ : τ.2 <;> cases hγ : γ.2 <;> simp [inv_inv]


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


private lemma h4c1_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have ht : ∀ {u1 u2 u3 : Bool} {x1 x2 x3 : ℂ},
      P1Same u1 x1 u2 x2 → P1Same u2 x2 u3 x3 → P1Same u1 x1 u3 x3 := by
    intro u1 u2 u3 x1 x2 x3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne1, hx1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨hne2, _, rfl⟩
      · exact Or.inr ⟨hne1, hx1, rfl⟩
      · have heq : u1 = u3 := by cases u1 <;> cases u2 <;> cases u3 <;> simp_all
        exact Or.inl ⟨heq, (inv_inv x1).symm⟩
  exact ⟨ht h12.1 h23.1, ht h12.2 h23.2⟩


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


private lemma h4c1_p1Phase_ne_zero (b : Bool) : h4P1Phase b ≠ 0 := by
  cases b <;> simp [h4P1Phase, Complex.I_ne_zero]


private lemma h4c1_rootTrans_self (σ : P1P1Chart) (q : ℂ × ℂ) :
    h4P1RootTrans σ σ q = 1 := by
  simp [h4P1RootTrans]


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


private lemma h4c1_rootTrans_cocycle (σ τ γ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0)
    (h1' : σ.1 ≠ γ.1 → q.1 ≠ 0) (h2' : σ.2 ≠ γ.2 → q.2 ≠ 0) :
    h4P1RootTrans σ τ q * h4P1RootTrans τ γ (p1p1Coord σ τ q) = h4P1RootTrans σ γ q := by
  have h1d : ∀ (a b c : Bool) (z : ℂ), (a ≠ b → z ≠ 0) → (a ≠ c → z ≠ 0) →
      (if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹) *
      (if b = c then (1 : ℂ) else (h4P1Phase b / h4P1Phase c) * (if a = b then z else z⁻¹)⁻¹) =
      (if a = c then (1 : ℂ) else (h4P1Phase a / h4P1Phase c) * z⁻¹) := by
    intro a b c z hab hac
    cases a <;> cases b <;> cases c <;> simp [h4P1Phase, inv_inv]
    · have hz := hab (by decide); field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    · have hz := hab (by decide); field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  unfold h4P1RootTrans p1p1Coord p1FactorCoord
  have e1 := h1d σ.1 τ.1 γ.1 q.1 h1 h1'
  have e2 := h1d σ.2 τ.2 γ.2 q.2 h2 h2'
  calc _ = ((if σ.1 = τ.1 then (1 : ℂ) else (h4P1Phase σ.1 / h4P1Phase τ.1) * q.1⁻¹) *
            (if τ.1 = γ.1 then (1 : ℂ) else (h4P1Phase τ.1 / h4P1Phase γ.1) * (if σ.1 = τ.1 then q.1 else q.1⁻¹)⁻¹)) *
           ((if σ.2 = τ.2 then (1 : ℂ) else (h4P1Phase σ.2 / h4P1Phase τ.2) * q.2⁻¹) *
            (if τ.2 = γ.2 then (1 : ℂ) else (h4P1Phase τ.2 / h4P1Phase γ.2) * (if σ.2 = τ.2 then q.2 else q.2⁻¹)⁻¹)) := by ring
    _ = _ := by rw [e1, e2]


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


private lemma h4c1_atlasCoord_diffAt {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi (f y') a) y := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c1_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  have hcomp : DifferentiableAt ℂ (fun y' => phi j a (atlasCoord phi (f y') j)) y :=
    ((hAt.2.2.2.1 j a).differentiableAt ((hAt.2.1 j a).1.mem_nhds hj_ja)).comp y hj_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).2.symm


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


private lemma h4c1_contactToPhase_in_sector (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactToPhase y t ∈ f1ConicSector := by
  simpa [f1ConicSector, f1ContactToPhase] using ht


private lemma h4c1_phaseToContact_symplect (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (f1PhaseToContact q) ≠ 0) :
    f1PhaseToContact (f1ContactSymplect phi c q) = phi (f1PhaseToContact q) := by
  have ht : (c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact h4c1_phaseToContact_contactToPhase _ ht


private lemma h4c1_symplect_conic (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} {lam : ℂ} (hlam : lam ≠ 0) :
    f1ContactSymplect phi c (q.1, lam • q.2) =
      ((f1ContactSymplect phi c q).1, lam • (f1ContactSymplect phi c q).2) := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_conic hlam]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [f1ContactToPhase] <;> ring


private lemma h4c1_phaseToContact_continuousOn :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn


private lemma h4c1_symplect_continuousOn {U : Set F1PhasePt} {V : Set P9Pt}
    {phi : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hU : U ⊆ f1ConicSector) (hMap : Set.MapsTo f1PhaseToContact U V)
    (hphi : ContinuousOn phi V) (hc : ContinuousOn c V)
    (hcnz : ∀ y ∈ V, c y ≠ 0) :
    ContinuousOn (f1ContactSymplect phi c) U := by
  have hP : ContinuousOn f1PhaseToContact U := h4c1_phaseToContact_continuousOn.mono hU
  have hPhiU : ContinuousOn (fun q => phi (f1PhaseToContact q)) U := hphi.comp hP hMap
  have hcU : ContinuousOn (fun q => (c (f1PhaseToContact q))⁻¹ * q.2 0) U :=
    ((hc.comp hP hMap).inv₀ fun q hq => hcnz _ (hMap hq)).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn
  refine ContinuousOn.prodMk ?_ ?_
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact ((continuous_apply (0 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (1 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (4 : Fin 5)).comp_continuousOn hPhiU)
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact hcU
    · exact hcU.mul ((continuous_apply (2 : Fin 5)).comp_continuousOn hPhiU)
    · exact hcU.mul ((continuous_apply (3 : Fin 5)).comp_continuousOn hPhiU)


private lemma h4c1_symplect_comp {phi1 phi2 : P9Pt → P9Pt} {c1 c2 : P9Pt → ℂ}
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc1 : c1 (f1PhaseToContact q) ≠ 0) :
    f1ContactSymplect phi2 c2 (f1ContactSymplect phi1 c1 q) =
      f1ContactSymplect (fun y => phi2 (phi1 y)) (fun y => c2 (phi1 y) * c1 y) q := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc1) hq)]
  refine Prod.ext rfl (by
    ext m; fin_cases m
    · change (c2 (phi1 (f1PhaseToContact q)))⁻¹ * ((c1 (f1PhaseToContact q))⁻¹ * q.2 0) =
        (c2 (phi1 (f1PhaseToContact q)) * c1 (f1PhaseToContact q))⁻¹ * q.2 0
      rw [mul_inv_rev, mul_assoc]; ring
    · change (c2 (phi1 (f1PhaseToContact q)))⁻¹ * ((c1 (f1PhaseToContact q))⁻¹ * q.2 0) * phi2 (phi1 (f1PhaseToContact q)) 2 =
        (c2 (phi1 (f1PhaseToContact q)) * c1 (f1PhaseToContact q))⁻¹ * q.2 0 * phi2 (phi1 (f1PhaseToContact q)) 2
      rw [mul_inv_rev]; ring
    · change (c2 (phi1 (f1PhaseToContact q)))⁻¹ * ((c1 (f1PhaseToContact q))⁻¹ * q.2 0) * phi2 (phi1 (f1PhaseToContact q)) 3 =
        (c2 (phi1 (f1PhaseToContact q)) * c1 (f1PhaseToContact q))⁻¹ * q.2 0 * phi2 (phi1 (f1PhaseToContact q)) 3
      rw [mul_inv_rev]; ring)


private lemma h4c1_symplect_id {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactSymplect id (fun _ => 1) q = q := by
  ext i
  · fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact]
  · fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]

private lemma h4c1_fderiv_cauchy_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (x : E) (R C : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball x R))
    (hC : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ C) :
    ‖fderiv ℂ f x‖ ≤ C / R := by
  have hdir : ∀ (s : ℝ), 0 < s → s < R → ∀ v : E, ‖v‖ ≠ 0 → ‖fderiv ℂ f x v‖ * s ≤ C * ‖v‖ := by
    intro s hs hsR v hv
    have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    have hr0 : 0 < s / ‖v‖ := div_pos hs hvpos
    have hgd : ∀ z : ℂ, HasDerivAt (fun w : ℂ => x + w • v) ((1 : ℂ) • v) z := fun z =>
      ((hasDerivAt_id' z).smul_const v).const_add x
    have hmaps : Set.MapsTo (fun w : ℂ => x + w • v) (Metric.closedBall 0 (s / ‖v‖))
        (Metric.ball x R) := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖z‖ * ‖v‖ ≤ s / ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg v)
        _ = s := div_mul_cancel₀ s hv
        _ < R := hsR
    have hdiff : DifferentiableOn ℂ (f ∘ fun w : ℂ => x + w • v)
        (Metric.closedBall 0 (s / ‖v‖)) :=
      hf.comp (fun z _ => (hgd z).differentiableAt.differentiableWithinAt) hmaps
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
      (hdiff.diffContOnCl_ball subset_rfl)
      (fun z hz => hC _ (hmaps (Metric.sphere_subset_closedBall hz)))
    have hfx : HasFDerivAt f (fderiv ℂ f x) x :=
      (hf.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hs.trans hsR)))).hasFDerivAt
    have hder : deriv (f ∘ fun w : ℂ => x + w • v) 0 = fderiv ℂ f x v := by
      rw [(hfx.comp_hasDerivAt_of_eq (0 : ℂ) (hgd 0) (by simp)).deriv, one_smul]
    rw [hder, le_div_iff₀ hr0] at hb
    calc ‖fderiv ℂ f x v‖ * s = ‖fderiv ℂ f x v‖ * (s / ‖v‖) * ‖v‖ := by
          rw [mul_assoc, div_mul_cancel₀ s hv]
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg v)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (Metric.mem_ball_self hR))
  refine ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hC0 hR.le) fun v hv => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  rcases le_or_gt a 0 with h0 | h0
  · exact h0.trans (mul_nonneg hC0 (norm_nonneg v))
  have hL : 0 < ‖fderiv ℂ f x v‖ := by
    by_contra hn
    have h' : ‖fderiv ℂ f x v‖ = 0 := le_antisymm (not_lt.1 hn) (norm_nonneg _)
    rw [h', zero_mul] at ha
    exact lt_irrefl _ (h0.trans ha)
  have hsR : a / ‖fderiv ℂ f x v‖ < R := by
    rw [div_lt_iff₀ hL, mul_comm]; exact ha
  have key := hdir (a / ‖fderiv ℂ f x v‖) (div_pos h0 hL) hsR v hv
  rwa [mul_div_cancel₀ a hL.ne'] at key

private lemma h4c1_circle_integral_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Set E) (f : E → ℂ → ℂ) (c : ℂ) (R : ℝ) (hU : IsOpen U)
    (hcont : ContinuousOn (fun p : E × ℂ => f p.1 p.2) (U ×ˢ Metric.sphere c |R|))
    (hdiff : ∀ w ∈ Metric.sphere c |R|, DifferentiableOn ℂ (fun y => f y w) U) :
    DifferentiableOn ℂ (fun y => circleIntegral (fun w => f y w) c R) U := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  intro x0 hx0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x0 hx0
  let r : ℝ := ε / 3
  have hr : 0 < r := by positivity
  have hK : Metric.closedBall x0 (2 * r) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hεU
  have hsmall : Metric.ball x0 r ⊆ Metric.closedBall x0 (2 * r) :=
    (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
  have hKc : IsCompact (Metric.closedBall x0 (2 * r) ×ˢ Metric.sphere c |R|) :=
    (isCompact_closedBall x0 (2 * r)).prod (isCompact_sphere c |R|)
  have hcK := hcont.mono (Set.prod_mono hK (subset_refl _))
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcK
  have hγ : ∀ θ, circleMap c R θ ∈ Metric.sphere c |R| := circleMap_mem_sphere' c R
  have hfc : ∀ x ∈ U, Continuous fun θ : ℝ => f x (circleMap c R θ) := fun x hx =>
    hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap c R))
      fun θ => ⟨hx, hγ θ⟩
  have huc : ∀ η > 0, ∃ δ > 0, ∀ w ∈ Metric.sphere c |R|, ∀ w' ∈ Metric.sphere c |R|,
      dist w w' < δ → ∀ y ∈ Metric.ball x0 r, ‖f y w - f y w'‖ ≤ η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hKc.uniformContinuousOn_of_continuous hcK) η hη
    refine ⟨δ, hδ, fun w hw w' hw' hww y hy => ?_⟩
    have hd : dist (y, w) (y, w') < δ := by
      rw [Prod.dist_eq]; show max (dist y y) (dist w w') < δ; rw [dist_self]; exact max_lt hδ hww
    have := h (y, w) ⟨hsmall hy, hw⟩ (y, w') ⟨hsmall hy, hw'⟩ hd
    rw [dist_eq_norm] at this; exact this.le
  have hDc : ContinuousOn (fun w => fderiv ℂ (fun y => f y w) x0) (Metric.sphere c |R|) := by
    rw [Metric.continuousOn_iff]
    intro b hb η hη
    obtain ⟨δ, hδ, hδ'⟩ := huc (η / 2 * r) (mul_pos (half_pos hη) hr)
    refine ⟨δ, hδ, fun a ha hab => ?_⟩
    have hx0b : Metric.ball x0 r ∈ nhds x0 := Metric.ball_mem_nhds x0 hr
    have hda := ((hdiff a ha).mono (hsmall.trans hK)).differentiableAt hx0b
    have hdb := ((hdiff b hb).mono (hsmall.trans hK)).differentiableAt hx0b
    have key := h4c1_fderiv_cauchy_bound (fun y => f y a - f y b) x0 r (η / 2 * r) hr
      (((hdiff a ha).mono (hsmall.trans hK)).fun_sub ((hdiff b hb).mono (hsmall.trans hK)))
      (fun y hy => hδ' a ha b hb hab y hy)
    rw [fderiv_fun_sub hda hdb, mul_div_cancel_right₀ _ hr.ne'] at key
    rw [dist_eq_norm]; linarith
  have hDc' := hDc.comp_continuous (continuous_circleMap c R) hγ
  have hDb : ∀ w ∈ Metric.sphere c |R|, ∀ x ∈ Metric.ball x0 r,
      ‖fderiv ℂ (fun y => f y w) x‖ ≤ M / r := fun w hw x hx => by
    have hsub : Metric.ball x r ⊆ Metric.closedBall x0 (2 * r) :=
      (Metric.ball_subset_ball' (by have := Metric.mem_ball.1 hx; linarith)).trans
        Metric.ball_subset_closedBall
    exact h4c1_fderiv_cauchy_bound (fun y => f y w) x r M hr
      ((hdiff w hw).mono (hsub.trans hK)) (fun y hy => hM (y, w) ⟨hsub hy, hw⟩)
  have hdc : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) :=
    ((continuous_circleMap 0 R).mul continuous_const).congr fun θ => (deriv_circleMap c R θ).symm
  have hnd : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := fun θ => by
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  have H := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (F := fun x θ => deriv (circleMap c R) θ • f x (circleMap c R θ))
    (F' := fun x θ => deriv (circleMap c R) θ • fderiv ℂ (fun y => f y (circleMap c R θ)) x)
    (bound := fun _ => |R| * (M / r)) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx =>
      (hdc.smul (hfc x (hsmall.trans hK hx))).aestronglyMeasurable)
    ((hdc.smul (hfc x0 hx0)).intervalIntegrable _ _)
    (hdc.smul hDc').aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ x hx => by
      rw [norm_smul, hnd θ]
      exact mul_le_mul_of_nonneg_left (hDb _ (hγ θ) x hx) (abs_nonneg R))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x hx =>
      (((hdiff _ (hγ θ)).differentiableAt
        (hU.mem_nhds (hsmall.trans hK hx))).hasFDerivAt).fun_const_smul _)
  exact H.differentiableAt.differentiableWithinAt

private lemma h4c1_partial_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Set E) (f : E → ℂ) (v : E)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U := by
  intro x hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
  let r : ℝ := ρ / (4 * (‖v‖ + 1))
  have hr : 0 < r := by positivity
  have hrv : r * ‖v‖ ≤ ρ / 4 := by
    calc r * ‖v‖ ≤ ρ / (4 * (‖v‖ + 1)) * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ρ / 4 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv1]
  have hmem : ∀ y ∈ Metric.ball x (ρ / 2), ∀ z : ℂ, ‖z‖ ≤ r → y + z • v ∈ U := fun y hy z hz => by
    apply hsub
    rw [Metric.mem_ball] at hy ⊢
    have h1 : ‖z • v‖ ≤ r * ‖v‖ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg v)
    have h2 : dist (y + z • v) x ≤ dist y x + ‖z • v‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖y + z • v - x‖ = ‖(y - x) + z • v‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖z • v‖ := norm_add_le _ _
    linarith
  have hU' : ∀ y ∈ Metric.ball x (ρ / 2), ∀ z : ℂ, ‖z‖ ≤ r →
      DifferentiableAt ℂ f (y + z • v) :=
    fun y hy z hz => hf.differentiableAt (hU.mem_nhds (hmem y hy z hz))
  have hcauchy : ∀ y ∈ Metric.ball x (ρ / 2),
      circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r =
        (2 * (Real.pi : ℂ) * Complex.I) • fderiv ℂ f y v := fun y hy => by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (y + z • v)) (Metric.closedBall 0 r) := fun z hz =>
      ((hU' y hy z (mem_closedBall_zero_iff.mp hz)).comp z
        ((differentiableAt_const y).add (differentiableAt_id.smul_const v))).differentiableWithinAt
    have hfy : DifferentiableAt ℂ f y := by
      have := hU' y hy 0 (by simp [hr.le]); simpa using this
    have hc0 := DifferentiableOn.deriv_eq_smul_circleIntegral hr hdiff
    have hline : deriv (fun z : ℂ => f (y + z • v)) 0 = fderiv ℂ f y v := by
      have hg : HasDerivAt (fun z : ℂ => y + z • v) ((1 : ℂ) • v) 0 :=
        ((hasDerivAt_id' (x := (0 : ℂ))).smul_const v).const_add y
      have h := hfy.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
      rw [one_smul] at h; exact h.deriv
    rw [hc0, hline]
  have habs : |r| = r := abs_of_pos hr
  have hD : DifferentiableOn ℂ
      (fun y => circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r)
      (Metric.ball x (ρ / 2)) := by
    refine h4c1_circle_integral_diff (Metric.ball x (ρ / 2))
      (fun y z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r Metric.isOpen_ball ?_ ?_
    · intro p ⟨hp1, hp2⟩
      have hz : ‖p.2‖ = r := by rw [habs] at hp2; exact mem_sphere_zero_iff_norm.mp hp2
      have hne : p.2 - 0 ≠ 0 := by
        rw [sub_zero]; intro h; rw [h, norm_zero] at hz; linarith
      refine ContinuousAt.continuousWithinAt (ContinuousAt.fun_smul ?_ ?_)
      · exact continuousAt_const.div₀ ((continuous_snd.sub continuous_const).pow 2).continuousAt
          (pow_ne_zero 2 hne)
      · exact ContinuousAt.comp (f := fun q : E × ℂ => q.1 + q.2 • v)
          (hf.continuousOn.continuousAt (hU.mem_nhds (hmem p.1 hp1 p.2 hz.le)))
          (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt
    · intro z hz y hy
      rw [habs] at hz
      exact (((hU' y hy z (mem_sphere_zero_iff_norm.mp hz).le).comp y
        (differentiableAt_id.add_const (z • v))).fun_const_smul
          (1 / (z - 0) ^ 2)).differentiableWithinAt
  have hD2 : DifferentiableOn ℂ (fun y => fderiv ℂ f y v) (Metric.ball x (ρ / 2)) :=
    (hD.const_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr fun y hy => by
      show fderiv ℂ f y v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r
      rw [hcauchy y hy, smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
  exact (hD2.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (half_pos hρ)))).differentiableWithinAt

private lemma h4c1_diffOn_to_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {f : E → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  have hC : ∀ (g : E → ℂ), DifferentiableOn ℂ g U → ∀ m : ℕ, ContDiffOn ℂ m g U := by
    intro g hg m
    induction m generalizing g with
    | zero => rw [Nat.cast_zero]; exact contDiffOn_zero.2 hg.continuousOn
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨hg, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
      have hsum : ContDiffOn ℂ n (fun y => ∑ i, fderiv ℂ g y (Module.finBasis ℂ E i) •
          LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord i)) U :=
        ContDiffOn.sum fun i _ => (ih _ (h4c1_partial_diff U g _ hU hg)).smul contDiffOn_const
      refine hsum.congr fun y _ => ContinuousLinearMap.ext fun w => ?_
      rw [_root_.sum_apply]
      calc fderiv ℂ g y w = fderiv ℂ g y (∑ i, (Module.finBasis ℂ E).repr w i • Module.finBasis ℂ E i) := by
            rw [Module.Basis.sum_repr]
        _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
            Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hCf := hC f hf
  have hProper : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  intro x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  have hR0 : 0 < ε / 2 := by linarith
  have hR : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (ε / 2)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hR)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR0.le))
  have hstep : ∀ (s : ℝ), 0 < s → ∀ k : ℕ, ∀ y : E, dist y x ≤ ε / 2 - k * s → ∀ v : Fin k → E,
      ‖iteratedFDeriv ℂ k f y v‖ ≤ M * (s⁻¹) ^ k * ∏ i, ‖v i‖ := by
    intro s hs k
    induction k with
    | zero =>
      intro y hy v
      rw [iteratedFDeriv_zero_apply, pow_zero, mul_one, Fin.prod_univ_zero, mul_one]
      exact hM y (by rw [Metric.mem_closedBall]; simpa using hy)
    | succ k ih =>
      intro y hy v
      have hks : (0 : ℝ) ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs.le
      rw [Nat.cast_succ] at hy
      have hyU : y ∈ U := hR (by rw [Metric.mem_closedBall]; nlinarith)
      have hdk : ∀ z ∈ U, DifferentiableAt ℂ (iteratedFDeriv ℂ k f) z := fun z hz =>
        ((hCf (k + 1)).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self k)
      have hdist : ∀ z ∈ Metric.ball y s, dist z x ≤ ε / 2 - k * s := fun z hz => by
        have h1 := dist_triangle z y x; have h2 : dist z y < s := hz; nlinarith
      have hsub : Metric.ball y s ⊆ U := fun z hz =>
        hR (by rw [Metric.mem_closedBall]; have := hdist z hz; nlinarith)
      have hgd : DifferentiableOn ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v))
          (Metric.ball y s) := fun z hz =>
        ((hdk z (hsub hz)).continuousMultilinear_apply_const (Fin.tail v)).differentiableWithinAt
      have h1 := h4c1_fderiv_cauchy_bound (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y s _ hs hgd
        (fun z hz => ih z (hdist z hz) (Fin.tail v))
      rw [iteratedFDeriv_succ_apply_left,
        ← fderiv_continuousMultilinear_apply_const_apply (hdk y hyU)]
      calc ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y (v 0)‖
          ≤ ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y‖ * ‖v 0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (s⁻¹) ^ k * (∏ i, ‖Fin.tail v i‖) / s * ‖v 0‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = M * (s⁻¹) ^ (k + 1) * ∏ i, ‖v i‖ := by
            rw [Fin.prod_univ_succ]; simp only [Fin.tail]; rw [div_eq_mul_inv]; ring
  have hDn : ∀ n : ℕ, ‖iteratedFDeriv ℂ n f x‖ ≤ M * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹) ^ n := fun n => by
    have hs : 0 < ε / 2 / ((n + 1 : ℕ) : ℝ) := by positivity
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg hM0 (pow_nonneg (inv_nonneg.mpr hs.le) n)) fun v =>
      hstep _ hs n x ?_ v
    rw [dist_self, sub_nonneg, mul_div_assoc', div_le_iff₀ (by positivity), Nat.cast_succ]; nlinarith
  set r : ℝ := ε / 2 / Real.exp 1 with hr
  have hr0 : 0 < r := by positivity
  have hbound : ∀ n : ℕ, ‖((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x)‖ * r ^ n ≤ M * Real.exp 1 := fun n => by
    have hq : (ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r = ((n + 1 : ℕ) : ℝ) / Real.exp 1 := by
      rw [hr, inv_div, div_mul_div_comm, mul_comm (((n + 1 : ℕ) : ℝ)) (ε / 2),
        mul_div_mul_left _ _ hR0.ne']
    have hfac : ((n + 1 : ℕ) : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
      have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
        rw [← Real.exp_nat_mul, mul_one]
      have h1 := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ,
        mul_comm (((n + 1 : ℕ) : ℝ)) ((n ! : ℕ) : ℝ),
        mul_div_mul_right _ _ (by positivity), he] at h1
      exact h1
    have key : ((n ! : ℕ) : ℝ)⁻¹ * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r) ^ n ≤ Real.exp 1 := by
      rw [hq, div_pow, ← mul_div_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← pow_succ']
      exact hfac
    calc ‖((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x)‖ * r ^ n
        = ((n ! : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ * r ^ n := by
          rw [norm_smul, norm_inv, Complex.norm_natCast]
      _ ≤ ((n ! : ℕ) : ℝ)⁻¹ * (M * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹) ^ n) * r ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDn n) (by positivity))
            (pow_nonneg hr0.le n)
      _ = M * (((n ! : ℕ) : ℝ)⁻¹ * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r) ^ n) := by
          rw [mul_pow]; ring
      _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left key hM0
  have hps : HasFPowerSeriesOnBall f
      (fun n => ((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x) : FormalMultilinearSeries ℂ E ℂ) x
      (ENNReal.ofReal r) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hr0, ?_⟩
    · exact FormalMultilinearSeries.le_radius_of_bound _ (M * Real.exp 1)
        (r := r.toNNReal) fun n => by rw [Real.coe_toNNReal _ hr0.le]; exact hbound n
    · intro y hy
      rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
      let L : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) y
      have hL : ∀ t : ℂ, L t = t • y := fun t => by simp [L]
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have hmaps : Set.MapsTo (fun t : ℂ => L t + x) (Metric.ball 0 (Real.exp 1)) U := fun t ht => by
        rw [mem_ball_zero_iff] at ht
        apply hR
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, hL, norm_smul]
        calc ‖t‖ * ‖y‖ ≤ Real.exp 1 * (ε / 2 / Real.exp 1) :=
              mul_le_mul ht.le hy.le (norm_nonneg _) (Real.exp_pos 1).le
          _ = ε / 2 := by field_simp
      have hgd : DifferentiableOn ℂ (fun t : ℂ => f (L t + x)) (Metric.ball 0 (Real.exp 1)) :=
        hf.comp (L.differentiable.add_const x).differentiableOn hmaps
      have hT := Complex.hasSum_taylorSeries_on_ball hgd (by rw [mem_ball_zero_iff, norm_one]; exact he1)
      have hSo : IsOpen ((fun u : E => u + x) ⁻¹' U) := hU.preimage (continuous_id.add continuous_const)
      have hLo : IsOpen (L ⁻¹' ((fun u : E => u + x) ⁻¹' U)) := hSo.preimage L.continuous
      have h0Lo : (0 : ℂ) ∈ L ⁻¹' ((fun u : E => u + x) ⁻¹' U) := by
        show L 0 + x ∈ U; rw [map_zero, zero_add]; exact hx
      have hterm : ∀ n : ℕ, (n ! : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n •
          iteratedDeriv n (fun t : ℂ => f (L t + x)) 0 =
          (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x (fun _ => y) := fun n => by
        have hga : ContDiffOn ℂ n (fun u : E => f (u + x)) ((fun u : E => u + x) ⁻¹' U) :=
          (hCf n).comp (contDiff_id.add contDiff_const).contDiffOn fun _ hu => hu
        have key := L.iteratedFDerivWithin_comp_right hga hSo.uniqueDiffOn hLo.uniqueDiffOn h0Lo
          (i := n) le_rfl
        rw [iteratedFDerivWithin_of_isOpen n hLo h0Lo,
          iteratedFDerivWithin_of_isOpen n hSo h0Lo] at key
        have h1 : iteratedFDeriv ℂ n (fun t : ℂ => f (L t + x)) 0 (fun _ => 1) =
            iteratedFDeriv ℂ n f x (fun _ => y) := by
          change iteratedFDeriv ℂ n ((fun u : E => f (u + x)) ∘ L) 0 (fun _ => 1) = _
          rw [key, ContinuousMultilinearMap.compContinuousLinearMap_apply,
            iteratedFDeriv_comp_add_right, map_zero, zero_add]
          congr 1; funext i; show L 1 = y; rw [hL, one_smul]
        rw [sub_zero, one_pow, one_smul, iteratedDeriv_eq_iteratedFDeriv, h1]
      have hval : f (L 1 + x) = f (x + y) := by rw [hL, one_smul, add_comm]
      have hterm' : (fun n : ℕ => (n ! : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n •
          iteratedDeriv n (fun t : ℂ => f (L t + x)) 0) =
          (fun n : ℕ => ((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x) (fun _ => y)) := by
        funext n; rw [smul_apply, hterm n]
      rw [← hval, ← hterm']; exact hT
  exact hps.analyticAt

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

private lemma h4c1_diffOn_pi_to_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {k : ℕ} {U : Set E} {f : E → Fin k → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro x hx
  have hcomp : ∀ i : Fin k, AnalyticAt ℂ (fun y => f y i) x := fun i =>
    h4c1_diffOn_to_analyticOnNhd hU (fun y hy => (differentiableWithinAt_pi.mp (hf y hy)) i) x hx
  have heq : f = ∑ i : Fin k, (fun y => f y i) • (fun _ : E => (Pi.single i (1 : ℂ) : Fin k → ℂ)) := by
    funext y j
    rw [Finset.sum_apply, Finset.sum_apply]
    change f y j = ∑ c : Fin k, f y c * (Pi.single c (1 : ℂ) : Fin k → ℂ) j
    simp [Pi.single_apply]
  rw [heq]
  exact Finset.analyticAt_sum _ fun i _ => (hcomp i).smul analyticAt_const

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


private lemma h4c1_symplect_analytic_and_liouville {U : Set F1PhasePt} {V : Set P9Pt}
    {Phi : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hSec : U ⊆ f1ConicSector) (hMapV : Set.MapsTo f1PhaseToContact U V)
    (hPhi : AnalyticOnNhd ℂ Phi V) (hc : AnalyticOnNhd ℂ c V) (hcnz : ∀ y ∈ V, c y ≠ 0)
    (hCon : ∀ y ∈ V, ∀ w : P9Pt, p81ContactForm (Phi y) (fderiv ℂ Phi y w) = c y * p81ContactForm y w) :
    AnalyticOnNhd ℂ (f1ContactSymplect Phi c) U ∧
    ∀ q ∈ U, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (f1ContactSymplect Phi c q).2 a * (fderiv ℂ (f1ContactSymplect Phi c) q v).1 a =
        ∑ a : Fin 3, q.2 a * v.1 a := by
  have hp2c_ana : AnalyticOnNhd ℂ f1PhaseToContact U := by
    intro q hq
    have hp0 : q.2 0 ≠ 0 := hSec hq
    refine h4c1_analyticAt_pi fun i => ?_
    have hy : ∀ k : Fin 3, AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q := fun k =>
      ((h4c1_proj 3 k).analyticAt q.1).comp analyticAt_fst
    have hp : ∀ k : Fin 3, AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q := fun k =>
      ((h4c1_proj 3 k).analyticAt q.2).comp analyticAt_snd
    fin_cases i
    · exact hy 0
    · exact hy 1
    · exact (hp 1).div (hp 0) hp0
    · exact (hp 2).div (hp 0) hp0
    · exact hy 2
  have hAna : AnalyticOnNhd ℂ (f1ContactSymplect Phi c) U := by
    intro q hq
    have hyV : f1PhaseToContact q ∈ V := hMapV hq
    have hPhi_q : AnalyticAt ℂ (fun x => Phi (f1PhaseToContact x)) q := (hPhi _ hyV).comp (hp2c_ana q hq)
    have hc_q : AnalyticAt ℂ (fun x => c (f1PhaseToContact x)) q := (hc _ hyV).comp (hp2c_ana q hq)
    have ht_q : AnalyticAt ℂ (fun x : F1PhasePt => (c (f1PhaseToContact x))⁻¹ * x.2 0) q :=
      (hc_q.inv (hcnz _ hyV)).mul (((h4c1_proj 3 0).analyticAt q.2).comp analyticAt_snd)
    refine AnalyticAt.prod ?_ ?_
    · refine h4c1_analyticAt_pi fun a => ?_; fin_cases a
      · exact (h4c1_proj 5 0).analyticAt _ |>.comp hPhi_q
      · exact (h4c1_proj 5 1).analyticAt _ |>.comp hPhi_q
      · exact (h4c1_proj 5 4).analyticAt _ |>.comp hPhi_q
    · refine h4c1_analyticAt_pi fun a => ?_; fin_cases a
      · exact ht_q
      · exact ht_q.mul ((h4c1_proj 5 2).analyticAt _ |>.comp hPhi_q)
      · exact ht_q.mul ((h4c1_proj 5 3).analyticAt _ |>.comp hPhi_q)
  refine ⟨hAna, fun q hq v => ?_⟩
  have hp0 : q.2 0 ≠ 0 := hSec hq
  have hyV : f1PhaseToContact q ∈ V := hMapV hq
  have hcnz_q : c (f1PhaseToContact q) ≠ 0 := hcnz _ hyV
  let π1 : P9Pt →L[ℂ] F1Coord := LinearMap.toContinuousLinearMap
    { toFun := fun y => ![y 0, y 1, y 4]
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun r a => by ext i; fin_cases i <;> rfl }
  have hDiff_p2c : DifferentiableAt ℂ f1PhaseToContact q := (hp2c_ana q hq).differentiableAt
  have hDiff_Phi : DifferentiableAt ℂ Phi (f1PhaseToContact q) := (hPhi _ hyV).differentiableAt
  have hDiff_sym : DifferentiableAt ℂ (f1ContactSymplect Phi c) q := (hAna q hq).differentiableAt
  have hFst_eq : (fun x => (f1ContactSymplect Phi c x).1) = fun x => π1 (Phi (f1PhaseToContact x)) := by
    ext x i; fin_cases i <;> rfl
  have hDeriv_fst : (fderiv ℂ (f1ContactSymplect Phi c) q v).1 =
      π1 (fderiv ℂ Phi (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v)) := by
    have h1 : fderiv ℂ (fun x => (f1ContactSymplect Phi c x).1) q v =
        (fderiv ℂ (f1ContactSymplect Phi c) q v).1 := by
      have h := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt.comp q hDiff_sym.hasFDerivAt
      exact congrArg (fun L => L v) h.fderiv
    rw [← h1, hFst_eq]
    have h2 := π1.hasFDerivAt.comp q (hDiff_Phi.hasFDerivAt.comp q hDiff_p2c.hasFDerivAt)
    exact congrArg (fun L => L v) h2.fderiv
  have hw0 : (fderiv ℂ f1PhaseToContact q v) 0 = v.1 0 := by
    have h := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5)).hasFDerivAt.comp q hDiff_p2c.hasFDerivAt
    have hEq : (⇑(ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5)) ∘ f1PhaseToContact) =
        ⇑((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) := by
      ext x; rfl
    have h0 := congrArg (fun L => L v) h.fderiv
    rw [hEq, ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.fderiv] at h0
    exact h0.symm
  have hw1 : (fderiv ℂ f1PhaseToContact q v) 1 = v.1 1 := by
    have h := (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 5)).hasFDerivAt.comp q hDiff_p2c.hasFDerivAt
    have hEq : (⇑(ContinuousLinearMap.proj (R := ℂ) (1 : Fin 5)) ∘ f1PhaseToContact) =
        ⇑((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) := by
      ext x; rfl
    have h0 := congrArg (fun L => L v) h.fderiv
    rw [hEq, ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.fderiv] at h0
    exact h0.symm
  have hw4 : (fderiv ℂ f1PhaseToContact q v) 4 = v.1 2 := by
    have h := (ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5)).hasFDerivAt.comp q hDiff_p2c.hasFDerivAt
    have hEq : (⇑(ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5)) ∘ f1PhaseToContact) =
        ⇑((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) := by
      ext x; rfl
    have h0 := congrArg (fun L => L v) h.fderiv
    rw [hEq, ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.fderiv] at h0
    exact h0.symm
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hDeriv_fst]
  have hCon_q := hCon (f1PhaseToContact q) hyV (fderiv ℂ f1PhaseToContact q v)
  simp only [f1ContactSymplect, f1ContactToPhase, π1, p81ContactForm, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hCon_q ⊢
  calc (c (f1PhaseToContact q))⁻¹ * q.2 0 * (fderiv ℂ Phi (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 0) +
      (c (f1PhaseToContact q))⁻¹ * q.2 0 * Phi (f1PhaseToContact q) 2 *
        (fderiv ℂ Phi (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 1) +
      (c (f1PhaseToContact q))⁻¹ * q.2 0 * Phi (f1PhaseToContact q) 3 *
        (fderiv ℂ Phi (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 4)
      = (c (f1PhaseToContact q))⁻¹ * q.2 0 *
          (fderiv ℂ Phi (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 0 +
            Phi (f1PhaseToContact q) 2 * fderiv ℂ Phi (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 1 +
            Phi (f1PhaseToContact q) 3 * fderiv ℂ Phi (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 4) := by ring
    _ = (c (f1PhaseToContact q))⁻¹ * q.2 0 *
          (c (f1PhaseToContact q) *
            (fderiv ℂ f1PhaseToContact q v 0 +
              f1PhaseToContact q 2 * fderiv ℂ f1PhaseToContact q v 1 +
              f1PhaseToContact q 3 * fderiv ℂ f1PhaseToContact q v 4)) := by rw [hCon_q]
    _ = q.2 0 * v.1 0 + q.2 1 * v.1 1 + q.2 2 * v.1 2 := by
        have h2 : f1PhaseToContact q 2 = q.2 1 / q.2 0 := rfl
        have h3 : f1PhaseToContact q 3 = q.2 2 / q.2 0 := rfl
        rw [hw0, hw1, hw4, h2, h3]
        field_simp [hcnz_q, hp0]


private lemma h4c1_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq),
   hOV, hCV, fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq => (hP.2.2.2.1 r).2 q (hSub hq)⟩,
   fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩


private lemma h4c1_h2FamilyIsAnalytic_const {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    h2FamilyIsAnalytic m (Set.univ : Set ℂ) U (fun _ : ℂ => P) := by
  refine ⟨⟨isOpen_univ, hP.2.1, hP.2.2.1, fun _ _ => hP.1, fun r => ?_⟩, ?_⟩
  · refine ⟨(hP.2.2.2.1 r).1.comp analyticOnNhd_snd (fun p hp => hp.2), fun _ _ => (hP.2.2.2.1 r).2⟩
  · intro S K _ _ hK hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKsub
    exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hG⟩⟩


private lemma h4c1_f1ZOne_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by
      dsimp only [f1ZOne, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · by_cases hr : r = 0
    · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · simp only [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, Int.zero_sub, neg_nonpos, Nat.cast_nonneg,
        ↓reduceIte, Int.sub_neg, Int.zero_add, Int.toNat_natCast, hr, norm_zero]
      positivity


private lemma h4c1_f1ZCoordY_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by dsimp only [f1ZCoordY, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun q => q.1 i := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨fun q _ => ((h4c1_proj 3 i).analyticAt q.1).comp analyticAt_fst,
        fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun _ => (0 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · obtain ⟨M, hM⟩ := (hK.image ((continuous_apply i).comp continuous_fst)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.1 i‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using hle.trans (le_max_left M 0)
    · simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Int.zero_sub, neg_nonpos, Nat.cast_nonneg,
        ↓reduceIte, Int.sub_neg, Int.zero_add, Int.toNat_natCast, hr, norm_zero]
      positivity


private lemma h4c1_f1ZCoordP_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 1 U (f1ZCoordP i) := by
  refine ⟨fun d hd q _ => by dsimp only [f1ZCoordP, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 1 (f1ZCoordP i)) 0 = fun q => q.2 i := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨fun q _ => ((h4c1_proj 3 i).analyticAt q.2).comp analyticAt_snd,
        fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 1 (f1ZCoordP i)) r = fun _ => (0 : ℂ) := by
        ext q
        have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
        simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · obtain ⟨M, hM⟩ := (hK.image ((continuous_apply i).comp continuous_snd)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.2 i‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0] using hle.trans (le_max_left M 0)
    · have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
      have hto : ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r := by omega
      simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hto, hr, norm_zero]
      positivity


private lemma h4c1_f1ToDrop_one : f1ToDrop 0 f1ZOne = f1DropOne := by
  ext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]


private lemma h4c1_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hDrop := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) f1DropOne hP.2 hQ.2
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)).2.2.2
  refine ⟨fun d hd q _ => by dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)], ?_⟩
  have hEq : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    ext r y p
    have hle : m + n - (r : ℤ) ≤ m + n := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  rw [hEq]; exact hDrop


private lemma h4c1_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hDrop := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)).1
  refine ⟨fun d hd q _ => by dsimp only [f1ZAdjoint, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)], ?_⟩
  have hEq : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) := by
    ext r y p
    have hle : m - (r : ℤ) ≤ m := by omega
    simp [f1ToDrop, f1ZAdjoint, f1OfDrop, hle]
  rw [hEq]; exact hDrop


private lemma h4c1_f1ZProd_assoc_unit (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P ∧
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P ∧
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have h1 := hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2
  have h1' := hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)
  refine ⟨fun d q hq => ?_, fun d q hq => ?_, fun d q hq => ?_⟩
  · by_cases hd : d ≤ m
    · have hle : d ≤ 0 + m := by omega
      dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_left hle, h4c1_f1ToDrop_one]
      rw [h1'.1 _ q hq]; dsimp only [f1ToDrop]; congr 1; omega
    · push Not at hd
      have hgt : ¬ d ≤ 0 + m := by omega
      dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_right hgt]
      exact (hP.1 d hd q hq).symm
  · by_cases hd : d ≤ m
    · have hle : d ≤ m + 0 := by omega
      dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_left hle, h4c1_f1ToDrop_one]
      rw [h1'.2.1 _ q hq]; dsimp only [f1ToDrop]; congr 1; omega
    · push Not at hd
      have hgt : ¬ d ≤ m + 0 := by omega
      dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_right hgt]
      exact (hP.1 d hd q hq).symm
  · by_cases hd : d ≤ m + n + l
    · have hle1 : d ≤ m + n + l := hd
      have hle2 : d ≤ m + (n + l) := by omega
      have hToOf : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
        ext r y p; have : k - (r : ℤ) ≤ k := by omega
        simp [f1ToDrop, f1OfDrop, this]
      dsimp only [f1ZProd, f1OfDrop]
      rw [ite_eq_left hle1, ite_eq_left hle2, hToOf, hToOf]
      have hk : (m + n + l - d).toNat = (m + (n + l) - d).toNat := by congr 1; omega
      rw [hk]; exact h1.2.2.1 _ q hq
    · have hgt1 : ¬ d ≤ m + n + l := hd
      have hgt2 : ¬ d ≤ m + (n + l) := by omega
      simp [f1ZProd, f1OfDrop, hgt1, hgt2]


private lemma h4c1_f1ZProd_congr {U : Set F1PhasePt} {m n : ℤ} {P1 P2 Q1 Q2 : F1ZSym}
    (hOU : IsOpen U) (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hIterY : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
    have hDY : ∀ (i : Fin 3) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
        ∀ q ∈ U, f1DY i f q = f1DY i g q := fun i f g hfg q hq => by
      dsimp only [f1DY]
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, hfg⟩)]
    have hIter : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
        ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q := by
      intro i k; induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih => intro f g hfg q hq; simp only [Function.iterate_succ_apply']; exact hDY i _ _ (ih f g hfg) q hq
    intro α f g hfg q hq
    exact hIter 2 (α 2) _ _ (hIter 1 (α 1) _ _ (hIter 0 (α 0) f g hfg)) q hq
  have hIterP : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
    have hDP : ∀ (i : Fin 3) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
        ∀ q ∈ U, f1DP i f q = f1DP i g q := fun i f g hfg q hq => by
      dsimp only [f1DP]
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, hfg⟩)]
    have hIter : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
        ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q := by
      intro i k; induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih => intro f g hfg q hq; simp only [Function.iterate_succ_apply']; exact hDP i _ _ (ih f g hfg) q hq
    intro α f g hfg q hq
    exact hIter 2 (α 2) _ _ (hIter 1 (α 1) _ _ (hIter 0 (α 0) f g hfg)) q hq
  intro d q hq
  dsimp only [f1ZProd, f1OfDrop]; split_ifs with hd
  · dsimp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    rw [hIterP _ (f1Piece (f1ToDrop m P1) r) (f1Piece (f1ToDrop m P2) r) (fun x hx => hP _ x hx) q hq,
        hIterY _ (f1Piece (f1ToDrop n Q1) s) (f1Piece (f1ToDrop n Q2) s) (fun x hx => hQ _ x hx) q hq]
  · rfl


private lemma h4c1_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have h2 := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  have hToOf : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
    ext r y p; have : k - (r : ℤ) ≤ k := by omega
    simp [f1ToDrop, f1OfDrop, this]
  intro d q hq
  by_cases hd : d ≤ m + n
  · have hle2 : d ≤ n + m := by omega
    dsimp only [f1ZAdjoint, f1ZProd, f1OfDrop]
    rw [ite_eq_left hd, ite_eq_left hle2, hToOf, hToOf, hToOf]
    have hk : (m + n - d).toNat = (n + m - d).toNat := by congr 1; omega
    rw [hk]; exact h2 _ q hq
  · have hgt2 : ¬ d ≤ n + m := by omega
    simp [f1ZAdjoint, f1ZProd, f1OfDrop, hd, hgt2]


private lemma h4c1_f1ZProd_firstUnit_unitary (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {A B : F1ZSym}
    (hA : f1ZIsAnalytic 0 U A) (hB : f1ZIsAnalytic 0 U B)
    (hFA : f1FirstUnitClass U A) (hFB : f1FirstUnitClass U B)
    (hUA : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 A) A) f1ZOne)
    (hUB : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 B) B) f1ZOne) :
    f1ZIsAnalytic 0 U (f1ZProd 0 0 A B) ∧
    f1FirstUnitClass U (f1ZProd 0 0 A B) ∧
    f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne := by
  have hAB : f1ZIsAnalytic 0 U (f1ZProd 0 0 A B) := by
    simpa only [zero_add] using h4c1_f1ZProd_analytic hF1 hA hB
  have hAdjA : f1ZIsAnalytic 0 U (f1ZAdjoint 0 A) := h4c1_f1ZAdjoint_analytic hF1 hA
  have hAdjB : f1ZIsAnalytic 0 U (f1ZAdjoint 0 B) := h4c1_f1ZAdjoint_analytic hF1 hB
  have hF : f1FirstUnitClass U (f1ZProd 0 0 A B) := by
    refine ⟨hAB.1, fun q hq => ?_⟩
    simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
      f1Piece, f1ToDrop, hFA.2 q hq, hFB.2 q hq]
  have hUnit : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne := by
    have hOU := hA.2.1
    have h1 := h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := f1ZProd 0 0 A B) (Q2 := f1ZProd 0 0 A B) hOU (h4c1_f1ZAdjoint_prod hF1 hA hB) (fun _ _ _ => rfl)
    have h2 := (h4c1_f1ZProd_assoc_unit hF1 hAdjB hAdjA hAB).2.2
    have h3 := h4c1_f1ZProd_congr (m := 0) (n := 0) (P1 := f1ZAdjoint 0 B) (P2 := f1ZAdjoint 0 B) hOU (fun _ _ _ => rfl) (fun d q hq => ((h4c1_f1ZProd_assoc_unit hF1 hAdjA hA hB).2.2 d q hq).symm)
    have h4 := h4c1_f1ZProd_congr (m := 0) (n := 0) (P1 := f1ZAdjoint 0 B) (P2 := f1ZAdjoint 0 B) hOU (fun _ _ _ => rfl)
      (h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := B) (Q2 := B) hOU hUA (fun _ _ _ => rfl))
    have h5 := h4c1_f1ZProd_congr (m := 0) (n := 0) (P1 := f1ZAdjoint 0 B) (P2 := f1ZAdjoint 0 B) hOU (fun _ _ _ => rfl) (h4c1_f1ZProd_assoc_unit hF1 hB hB hB).1
    intro d q hq
    exact (((((h1 d q hq).trans (h2 d q hq)).trans (h3 d q hq)).trans (h4 d q hq)).trans (h5 d q hq)).trans (hUB d q hq)
  exact ⟨hAB, hF, hUnit⟩


private lemma h4c1_u1Torsor_analytic_and_cocycle {U : Set F1PhasePt} {V : Set P9Pt}
    {f : P9Pt → ℂ} (hOU : IsOpen U) (hCU : f1IsConic U) (hSec : U ⊆ f1ConicSector)
    (hMapV : Set.MapsTo f1PhaseToContact U V) (hf : AnalyticOnNhd ℂ f V) :
    let g : F1PhasePt → ℂ := fun q => (q.2 0)⁻¹ * f (f1PhaseToContact q)
    f1ZIsAnalytic 0 U (f1UnitOfNeg1 g) ∧
    f1FirstUnitClass U (f1UnitOfNeg1 g) ∧
    f1ZIsAnalytic (-1) U (fun d y p => if d = -1 then g (y, p) else 0) := by
  intro g
  have hp2c_ana : AnalyticOnNhd ℂ f1PhaseToContact U := by
    intro q hq; have hp0 : q.2 0 ≠ 0 := hSec hq
    refine h4c1_analyticAt_pi fun i => ?_
    have hy : ∀ k : Fin 3, AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q := fun k =>
      ((h4c1_proj 3 k).analyticAt q.1).comp analyticAt_fst
    have hp : ∀ k : Fin 3, AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q := fun k =>
      ((h4c1_proj 3 k).analyticAt q.2).comp analyticAt_snd
    fin_cases i
    · exact hy 0
    · exact hy 1
    · exact (hp 1).div (hp 0) hp0
    · exact (hp 2).div (hp 0) hp0
    · exact hy 2
  have hg_ana : AnalyticOnNhd ℂ g U := fun q hq =>
    ((((h4c1_proj 3 0).analyticAt q.2).comp analyticAt_snd).inv (hSec hq)).mul
      ((hf _ (hMapV hq)).comp (hp2c_ana q hq))
  have hg_hom : f1IsHomog (-1) U g := fun q hq c hc => by
    dsimp only [g]
    rw [h4c1_phaseToContact_conic hc]
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv, zpow_neg_one]; ring
  have h1 : f1ZIsAnalytic 0 U (f1UnitOfNeg1 g) := by
    refine ⟨fun d hd q _ => by
        have hne0 : d ≠ 0 := ne_of_gt hd
        have hne1 : d ≠ -1 := by omega
        simp [f1UnitOfNeg1, hne0, hne1],
      hOU, hCU, fun r => ?_, fun K hK hKsub => ?_⟩
    · match r with
      | 0 =>
        have hEq : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 g)) 0 = fun _ => (1 : ℂ) := by
          ext q; simp [f1Piece, f1ToDrop, f1UnitOfNeg1]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
      | 1 =>
        have hEq : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 g)) 1 = g := by
          ext q; simp [f1Piece, f1ToDrop, f1UnitOfNeg1]
        rw [hEq]; exact ⟨hg_ana, by simpa using hg_hom⟩
      | r + 2 =>
        have hEq : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 g)) (r + 2) = fun _ => (0 : ℂ) := by
          ext q
          have h0 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 := by omega
          have h1 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ -1 := by omega
          dsimp only [f1Piece, f1ToDrop, f1UnitOfNeg1]
          rw [ite_eq_right h0, ite_eq_right h1]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
    · obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg_ana.continuousOn.mono hKsub)).isBounded.subset_closedBall (0 : ℂ)
      refine ⟨max 1 M, 1, le_trans zero_le_one (le_max_left _ _), zero_lt_one, fun r q hq => ?_⟩
      match r with
      | 0 => simp [f1ToDrop, f1UnitOfNeg1]
      | 1 =>
        have hle : ‖g q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
        simpa [f1ToDrop, f1UnitOfNeg1] using hle.trans (le_max_right (1 : ℝ) M)
      | r + 2 =>
        have h0 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 := by omega
        have h1 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ -1 := by omega
        dsimp only [f1ToDrop, f1UnitOfNeg1]
        rw [ite_eq_right h0, ite_eq_right h1, norm_zero]
        have : (0 : ℝ) ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
        positivity
  have hNeg : f1ZIsAnalytic (-1) U (fun d y p => if d = -1 then g (y, p) else 0) := by
    refine ⟨fun d hd q _ => by simp [ne_of_gt hd], hOU, hCU, fun r => ?_, fun K hK hKsub => ?_⟩
    · match r with
      | 0 =>
        have hEq : f1Piece (f1ToDrop (-1) (fun d y p => if d = -1 then g (y, p) else 0)) 0 = g := by
          ext q; simp [f1Piece, f1ToDrop]
        rw [hEq]; exact ⟨hg_ana, by simpa using hg_hom⟩
      | r + 1 =>
        have hEq : f1Piece (f1ToDrop (-1) (fun d y p => if d = -1 then g (y, p) else 0)) (r + 1) = fun _ => (0 : ℂ) := by
          ext q; have hne : (-1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≠ -1 := by omega
          dsimp only [f1Piece, f1ToDrop]; rw [ite_eq_right hne]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
    · obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg_ana.continuousOn.mono hKsub)).isBounded.subset_closedBall (0 : ℂ)
      refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩
      match r with
      | 0 =>
        have hle : ‖g q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
        simpa [f1ToDrop] using hle.trans (le_max_right (0 : ℝ) M)
      | r + 1 =>
        have hne : (-1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≠ -1 := by omega
        dsimp only [f1ToDrop]; rw [ite_eq_right hne, norm_zero]
        have : (0 : ℝ) ≤ max 0 M := le_max_left _ _
        positivity
  exact ⟨h1, ⟨h1.1, fun q _ => by simp [f1UnitOfNeg1]⟩, hNeg⟩


private lemma h4c1_f1ZProd_firstUnit_modFNeg2 {U : Set F1PhasePt} {P Q : F1ZSym}
    (hOU : IsOpen U) (hP0 : ∀ q ∈ U, P 0 q.1 q.2 = 1) (hQ0 : ∀ q ∈ U, Q 0 q.1 q.2 = 1) :
    (∀ q ∈ U, f1ZProd 0 0 P Q 0 q.1 q.2 = 1) ∧
    (∀ q ∈ U, f1ZProd 0 0 P Q (-1) q.1 q.2 = Q (-1) q.1 q.2 + P (-1) q.1 q.2) := by
  refine ⟨fun q hq => by
      simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
        f1Piece, f1ToDrop, hP0 q hq, hQ0 q hq],
    fun q hq => ?_⟩
  have hDP0 : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 P) 0) q = 0 := by
    intro i; dsimp only [f1DP]
    have hEv : f1Piece (f1ToDrop 0 P) 0 =ᶠ[𝓝 q] fun _ => (1 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun x hx => by
        simpa [f1Piece, f1ToDrop] using hP0 x hx⟩
    rw [hEv.fderiv_eq]; simp [fderiv_const_apply]
  have hle : (-1 : ℤ) ≤ 0 + 0 := by omega
  have hto : (0 + 0 - (-1 : ℤ)).toNat = 1 := by decide
  dsimp only [f1ZProd, f1OfDrop]
  rw [ite_eq_left hle, hto]
  simp only [f1DropProd, f1MultiSum,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel_left]
  simp only [f1MultiFact, f1IterP, f1IterY, Function.iterate_zero, Function.iterate_one, id_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.factorial_zero, Nat.factorial_one,
    mul_one, one_mul, Nat.cast_one, inv_one, hDP0, zero_mul, add_zero, zero_add]
  have hP0q : f1Piece (f1ToDrop 0 P) 0 q = 1 := by simpa [f1Piece, f1ToDrop] using hP0 q hq
  have hQ0q : f1Piece (f1ToDrop 0 Q) 0 q = 1 := by simpa [f1Piece, f1ToDrop] using hQ0 q hq
  have hP1q : f1Piece (f1ToDrop 0 P) 1 q = P (-1) q.1 q.2 := by simp [f1Piece, f1ToDrop]
  have hQ1q : f1Piece (f1ToDrop 0 Q) 1 q = Q (-1) q.1 q.2 := by simp [f1Piece, f1ToDrop]
  rw [hP0q, hQ0q, hP1q, hQ1q]; ring


private lemma h4c1_h3Tube_open_conic {V : Set H3ModQ} {rZ rTh : ℝ}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) :
    IsOpen (h3Tube V rZ rTh) ∧ f1IsConic (h3Tube V rZ rTh) ∧ h3Tube V rZ rTh ⊆ f1ConicSector := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := by
    have hcont : Continuous h3BaseQ := continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    exact hOV.preimage hcont
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
  have h4 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 1 / pt.2 0‖ < rTh}) := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      (((continuous_apply 1).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm
    exact hcont.isOpen_inter_preimage h1 isOpen_Iio
  have h5 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 2 / pt.2 0‖ < rTh}) := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      (((continuous_apply 2).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm
    exact hcont.isOpen_inter_preimage h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 1 / pt.2 0‖ < rTh}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 2 / pt.2 0‖ < rTh}) ∩
      ({pt : F1PhasePt | h3BaseQ pt ∈ V} ∩ {pt : F1PhasePt | ‖pt.1 0‖ < rZ}) := by
    ext pt; simp only [h3Tube, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
  have _ := hrZ; have _ := hrTh
  refine ⟨by rw [hEq]; exact (h4.inter h5).inter (h2.inter h3), fun pt hpt c hc => ?_, fun _ h => h.1⟩
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

/-- Sheaf locality of `opModIsAnalytic d W v`: if every point of a conic open `W ⊆ {t ≠ 0}` has
a conic open neighborhood `W' ⊆ W` on which `v` is `opModIsAnalytic d W'`, then `opModIsAnalytic d W v`. -/


private lemma h4c1_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hLoc : ∀ pt ∈ W, ∃ W' : Set ((ℂ × ℂ) × ℂ), pt ∈ W' ∧ W' ⊆ W ∧ opModIsAnalytic d W' v) :
    opModIsAnalytic d W v := by
  have hCont_to : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  have hOW3 : IsOpen (opModToH3Set W) := hOW.preimage hCont_to
  refine ⟨fun k hk pt hpt => by
      obtain ⟨W', hpt', _, hA'⟩ := hLoc pt hpt; exact hA'.1 k hk pt hpt',
    hOW3, fun qt hqt c hc => (hCW _ hqt).2 c hc, fun qt hqt => (hCW _ hqt).1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro qt hqt
    obtain ⟨W', hpt', _, hA'⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hA'.2.2.2.2.1 r).1 qt hpt'
  · intro qt hqt c hc
    obtain ⟨W', hpt', _, hA'⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hA'.2.2.2.2.1 r).2 qt hpt' c hc
  · intro K hK hKsub
    have hB : ∀ p ∈ K, ∃ r > 0, ∃ W' : Set ((ℂ × ℂ) × ℂ),
        Metric.closedBall p r ⊆ opModToH3Set W' ∧ opModIsAnalytic d W' v := by
      intro p hp
      obtain ⟨W', hp', _, hA'⟩ := hLoc ((p.1 0, p.1 1), p.2) (hKsub hp)
      obtain ⟨r0, hr0_pos, hr0⟩ := Metric.isOpen_iff.mp hA'.2.1 p hp'
      exact ⟨r0 / 2, half_pos hr0_pos, W',
        (Metric.closedBall_subset_ball (half_lt_self hr0_pos)).trans hr0, hA'⟩
    choose rf hrf Wf hWf_sub hWf_ana using hB
    obtain ⟨F, _, hF_cov⟩ := hK.elim_nhds_subcover
      (fun p => if h : p ∈ K then Metric.ball p (rf p h) else ∅)
      (fun p hp => by rw [dite_eq_left hp]; exact Metric.ball_mem_nhds p (hrf p hp))
    let F' : Finset H3ModPt := F.filter (fun p => p ∈ K)
    have hGev_p : ∀ p : {p // p ∈ F'}, ∃ M A : ℝ,
        h3ModHasGevrey (K ∩ Metric.closedBall p.1 (rf p.1 (Finset.mem_filter.mp p.2).2))
          (opModToH3Form d v) M A := by
      intro ⟨p, hp⟩
      have hpK := (Finset.mem_filter.mp hp).2
      exact (hWf_ana p hpK).2.2.2.2.2 _ (hK.inter_right Metric.isClosed_closedBall)
        (Set.inter_subset_right.trans (hWf_sub p hpK))
    choose Mf Af hMAf using hGev_p
    by_cases hF'_ne : F'.Nonempty
    · have hAtt_ne : F'.attach.Nonempty := Finset.attach_nonempty_iff.mpr hF'_ne
      let M : ℝ := max 0 (F'.attach.sup' hAtt_ne fun p => Mf p)
      let A : ℝ := max 1 (F'.attach.sup' hAtt_ne fun p => Af p)
      have hM_nn : 0 ≤ M := le_max_left _ _
      have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨M, A, hM_nn, hA_pos, fun r qt hqt => ?_⟩
      have hmem := hF_cov hqt; simp only [Set.mem_iUnion] at hmem
      obtain ⟨p0, hp0F, hbp0⟩ := hmem
      by_cases hp0K : p0 ∈ K
      · rw [dite_eq_left hp0K] at hbp0
        have hp0F' : p0 ∈ F' := Finset.mem_filter.mpr ⟨hp0F, hp0K⟩
        let p0_sub : {p // p ∈ F'} := ⟨p0, hp0F'⟩
        have hG := hMAf p0_sub
        have hqt_in : qt ∈ K ∩ Metric.closedBall p0 (rf p0 hp0K) := ⟨hqt, Metric.ball_subset_closedBall hbp0⟩
        have hleM : Mf p0_sub ≤ M := (Finset.le_sup' (f := fun p => Mf p) (Finset.mem_attach _ p0_sub)).trans (le_max_right _ _)
        have hleA : Af p0_sub ≤ A := (Finset.le_sup' (f := fun p => Af p) (Finset.mem_attach _ p0_sub)).trans (le_max_right _ _)
        have hPow : (Af p0_sub) ^ r ≤ A ^ r := pow_le_pow_left₀ hG.2.1.le hleA r
        calc ‖opModToH3Form d v r qt.1 qt.2‖
            ≤ Mf p0_sub * (Af p0_sub) ^ r * (r.factorial : ℝ) := hG.2.2 r qt hqt_in
          _ ≤ M * A ^ r * (r.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hleM hPow (pow_nonneg hG.2.1.le r) hM_nn) (Nat.cast_nonneg _)
      · simp [hp0K] at hbp0
    · refine ⟨0, 1, le_rfl, zero_lt_one, fun r qt hqt => ?_⟩
      have hmem := hF_cov hqt; simp only [Set.mem_iUnion] at hmem
      obtain ⟨p0, hp0F, hbp0⟩ := hmem
      by_cases hp0K : p0 ∈ K
      · exact absurd ⟨p0, Finset.mem_filter.mpr ⟨hp0F, hp0K⟩⟩ hF'_ne
      · simp [hp0K] at hbp0


private lemma h4c1_opModIsAnalytic_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW' : IsOpen W') (hCW' : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W')
    (hSub : W' ⊆ W) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W' v := by
  have hCont_to : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  have hSub3 : opModToH3Set W' ⊆ opModToH3Set W := fun _ h => hSub h
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt),
    hOW'.preimage hCont_to, fun qt hqt c hc => (hCW' _ hqt).2 c hc, fun qt hqt => (hCW' _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub3, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub3 hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSub3)⟩


private lemma h4c1_germStdModAct_principal0 (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set ((ℂ × ℂ) × ℂ)} {P : F1ZSym} {v : OpModSec}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hOW : IsOpen W) (hWV : ∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V)
    (hP : f1ZIsAnalytic 0 (h3Tube V rZ rTh) P) (hv : opModIsAnalytic 0 W v) :
    ∀ pt ∈ W,
      opModPrincipal 0 (h4GermStdModAct P v) pt.1 pt.2 =
        f1Principal 0 P (![0, pt.1.1, pt.1.2], ![1, 0, 0]) * opModPrincipal 0 v pt.1 pt.2 := by
  intro pt hpt
  have hEq := h4b2.1.2.2 V rZ rTh W 0 0 P v hOV hrZ hrTh hOW hWV hP hv 0 pt hpt
  dsimp only [opModPrincipal]
  rw [hEq]
  simp [opStdModAct, opModOfH3Form, h3Act, h3SymTaylorCoeff, opModToH3Form, h3ModPiece,
    h3ModIterQ, f1ZPiece, f1Principal]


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


private lemma h4c1_part1_pair_quant
    (h2cf : T_h_2_contact_factor_v1) (h4as : T_h_4a_sheaf_contact_quant_v1)
    {Lam : ℂ} {n0 : ℕ} {C0 : CalibratedAffineTuple (Fin n0)}
    (hC0 : IsCalibratedAffineObject Lam C0) (hDarb0 : h4IsDarbouxCalibratedAffine C0)
    (i j : Fin n0) (y0 : P9Pt) (hy0 : y0 ∈ C0.O i j) :
    let z0 := C0.phi i j y0
    ∃ (ρ_fwd ρ_rev : ℝ) (k kInv : F1ZSym → F1ZSym),
      0 < ρ_fwd ∧ 0 < ρ_rev ∧
      Metric.ball y0 ρ_fwd ⊆ C0.O i j ∧
      Metric.ball z0 ρ_rev ⊆ C0.O j i ∧
      let D_fwd : Set F1PhasePt := {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 ρ_fwd}
      let D_rev : Set F1PhasePt := {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball z0 ρ_rev}
      f1IsSheafLocalOpMap D_rev D_fwd k (f1ContactSymplect (C0.phi i j) (C0.c i j)) ∧
      f1IsSheafLocalOpMap D_fwd D_rev kInv (f1ContactSymplect (C0.phi j i) (C0.c j i)) ∧
      (∀ V_s V_t V_r : Set F1PhasePt,
        IsOpen V_s → f1IsConic V_s → V_s ⊆ D_rev →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ D_fwd →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
        Set.MapsTo (f1ContactSymplect (C0.phi i j) (C0.c i j)) V_t V_s →
        Set.MapsTo (f1ContactSymplect (C0.phi j i) (C0.c j i)) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (kInv (k P)) P) ∧
      (∀ V_t V_r V_i : Set F1PhasePt,
        IsOpen V_t → f1IsConic V_t → V_t ⊆ D_fwd →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ D_rev →
        IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
        Set.MapsTo (f1ContactSymplect (C0.phi j i) (C0.c j i)) V_r V_t →
        Set.MapsTo (f1ContactSymplect (C0.phi i j) (C0.c i j)) V_i V_r →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (k (kInv P)) P) := by
  intro z0
  have hAt := hC0.1.1
  have hCon := hC0.1.2.1
  have hz0 : z0 ∈ C0.O j i := hAt.2.2.2.2.1 i j hy0
  have hcnz_ij : ∀ y ∈ C0.O i j, C0.c i j y ≠ 0 := by
    intro y hy h0
    have h1 := hCon.1.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
    rw [h0, mul_zero, hCon.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact one_ne_zero h1.symm
  let a0 : H2ContactPt := p9ToH2Pt y0
  let a0Inv : H2ContactPt :=
    (-a0.1 - (a0.2.2 0 * a0.2.1 0 + a0.2.2 1 * a0.2.1 1), fun m => -a0.2.1 m, fun m => -a0.2.2 m)
  have hTa := h2cf.1 a0
  have hTa_inv := h2cf.1 a0Inv
  have hTaInv_eq : (-a0Inv.1 - (a0Inv.2.2 0 * a0Inv.2.1 0 + a0Inv.2.2 1 * a0Inv.2.1 1),
      fun m => -a0Inv.2.1 m, fun m => -a0Inv.2.2 m) = a0 := by
    refine Prod.ext (by dsimp only [a0Inv]; ring) (Prod.ext ?_ ?_) <;> (ext m; simp [a0Inv])
  let Phi_loc : ℂ → H2ContactPt → H2ContactPt :=
    fun _ x => p9ToH2Pt (C0.phi i j (h2ToP9Pt (h2ContactTrans a0 x)))
  let PhiInv_loc : ℂ → H2ContactPt → H2ContactPt :=
    fun _ w => h2ContactTrans a0Inv (p9ToH2Pt (C0.phi j i (h2ToP9Pt w)))
  let c_loc : ℂ → H2ContactPt → ℂ :=
    fun _ x => C0.c i j (h2ToP9Pt (h2ContactTrans a0 x))
  have hPhi0 : Phi_loc 0 0 = p9ToH2Pt z0 := by
    dsimp only [Phi_loc, z0]; rw [hTa.1, h4c1_h2ToP9_p9ToH2]
  have hCont_T : ContinuousAt (fun x => h2ToP9Pt (h2ContactTrans a0 x)) 0 :=
    h4c1_h2ToP9_clm.continuous.continuousAt.comp (hTa.2.2.1 0).continuousAt
  have hT0_mem : h2ToP9Pt (h2ContactTrans a0 0) ∈ C0.O i j := by
    rw [hTa.1, h4c1_h2ToP9_p9ToH2]; exact hy0
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.eventually_nhds_iff.mp
    (hCont_T.preimage_mem_nhds ((hAt.2.1 i j).1.mem_nhds hT0_mem))
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.isOpen_iff.mp (hAt.2.1 j i).1 z0 hz0
  let r0 : ℝ := min r1 r2
  have hr0_pos : 0 < r0 := lt_min hr1_pos hr2_pos
  have hr0_fwd : ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, h2ToP9Pt (h2ContactTrans a0 x) ∈ C0.O i j :=
    fun x hx => hr1 (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
  have hr0_rev : ∀ w ∈ Metric.ball (Phi_loc 0 0) r0, h2ToP9Pt w ∈ C0.O j i := by
    intro w hw; rw [hPhi0] at hw
    have hd : dist (h2ToP9Pt w) z0 < r2 := by
      rw [← h4c1_p9ToH2_dist, h4c1_p9ToH2_h2ToP9]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)
    exact hr2 hd
  have hPhi_ana_O : AnalyticOnNhd ℂ (C0.phi i j) (C0.O i j) :=
    h4c1_diffOn_pi_to_analyticOnNhd (hAt.2.1 i j).1 (hAt.2.2.2.1 i j)
  have hPhiInv_ana_O : AnalyticOnNhd ℂ (C0.phi j i) (C0.O j i) :=
    h4c1_diffOn_pi_to_analyticOnNhd (hAt.2.1 j i).1 (hAt.2.2.2.1 j i)
  have hc_ana_O : AnalyticOnNhd ℂ (C0.c i j) (C0.O i j) :=
    h4c1_diffOn_to_analyticOnNhd (hAt.2.1 i j).1 (hCon.1.1 i j)
  have hPhi_loc_ana : AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => Phi_loc p.1 p.2)
      (Set.univ ×ˢ Metric.ball (0 : H2ContactPt) r0) := fun p hp =>
    AnalyticAt.comp (g := p9ToH2Pt) (h4c1_p9ToH2_clm.analyticAt _)
      (AnalyticAt.comp (g := C0.phi i j) (hPhi_ana_O _ (hr0_fwd p.2 hp.2))
        (AnalyticAt.comp (g := h2ToP9Pt) (h4c1_h2ToP9_clm.analyticAt _)
          (AnalyticAt.comp (g := h2ContactTrans a0) (f := Prod.snd) (hTa.2.2.1 p.2) analyticAt_snd)))
  have hPhiInv_loc_ana : AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => PhiInv_loc p.1 p.2)
      (Set.univ ×ˢ Metric.ball (Phi_loc 0 0) r0) := fun p hp =>
    AnalyticAt.comp (g := h2ContactTrans a0Inv) (hTa_inv.2.2.1 _)
      (AnalyticAt.comp (g := p9ToH2Pt) (h4c1_p9ToH2_clm.analyticAt _)
        (AnalyticAt.comp (g := C0.phi j i) (hPhiInv_ana_O _ (hr0_rev p.2 hp.2))
          (AnalyticAt.comp (g := h2ToP9Pt) (f := Prod.snd) (h4c1_h2ToP9_clm.analyticAt _) analyticAt_snd)))
  have hc_loc_ana : AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => c_loc p.1 p.2)
      (Set.univ ×ˢ Metric.ball (0 : H2ContactPt) r0) := fun p hp =>
    AnalyticAt.comp (g := C0.c i j) (hc_ana_O _ (hr0_fwd p.2 hp.2))
      (AnalyticAt.comp (g := h2ToP9Pt) (h4c1_h2ToP9_clm.analyticAt _)
        (AnalyticAt.comp (g := h2ContactTrans a0) (f := Prod.snd) (hTa.2.2.1 p.2) analyticAt_snd))
  have hc0_ne : c_loc 0 0 ≠ 0 := by
    dsimp only [c_loc]; rw [hTa.1, h4c1_h2ToP9_p9ToH2]; exact hcnz_ij y0 hy0
  have hCon_loc : ∀ μ ∈ (Set.univ : Set ℂ), ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, ∀ v : H2ContactPt,
      h2Alpha (Phi_loc μ x) (fderiv ℂ (Phi_loc μ) x v) = c_loc μ x * h2Alpha x v := by
    intro μ _ x hx v
    let u := h2ContactTrans a0 x
    let y := h2ToP9Pt u
    have hy : y ∈ C0.O i j := hr0_fwd x hx
    have hDiff_T : DifferentiableAt ℂ (h2ContactTrans a0) x := (hTa.2.2.1 x).differentiableAt
    have hDiff_P : DifferentiableAt ℂ (C0.phi i j) y := (hPhi_ana_O y hy).differentiableAt
    have hFderiv : fderiv ℂ (Phi_loc 0) x v =
        p9ToH2Pt (fderiv ℂ (C0.phi i j) y (h2ToP9Pt (fderiv ℂ (h2ContactTrans a0) x v))) := by
      have h1 := h4c1_p9ToH2_clm.hasFDerivAt.comp x
        (hDiff_P.hasFDerivAt.comp x (h4c1_h2ToP9_clm.hasFDerivAt.comp x hDiff_T.hasFDerivAt))
      exact congrArg (fun L => L v) h1.fderiv
    have hEq_alpha : ∀ w1 w2 : P9Pt, h2Alpha (p9ToH2Pt w1) (p9ToH2Pt w2) = p81ContactForm w1 w2 := fun _ _ => rfl
    rw [show Phi_loc μ = Phi_loc 0 from rfl, hFderiv, hEq_alpha]
    have hCon_y := hCon.2.2.2.2 i j y hy (h2ToP9Pt (fderiv ℂ (h2ContactTrans a0) x v))
    rw [hDarb0 j (C0.phi i j y) ((hAt.2.1 j i).2 (hAt.2.2.2.2.1 i j hy)),
      hDarb0 i y ((hAt.2.1 i j).2 hy)] at hCon_y
    rw [hCon_y]
    have hEq2 : p81ContactForm y (h2ToP9Pt (fderiv ℂ (h2ContactTrans a0) x v)) =
        h2Alpha u (fderiv ℂ (h2ContactTrans a0) x v) := by
      rw [← hEq_alpha, h4c1_p9ToH2_h2ToP9, h4c1_p9ToH2_h2ToP9]
    rw [hEq2, hTa.2.2.2.1 x v]
  have hInv1 : ∀ᶠ p : ℂ × H2ContactPt in 𝓝 ((0 : ℂ), (0 : H2ContactPt)),
      PhiInv_loc p.1 (Phi_loc p.1 p.2) = p.2 := by
    filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, Metric.mem_ball_self hr0_pos⟩] with p hp
    dsimp only [PhiInv_loc, Phi_loc]
    rw [h4c1_h2ToP9_p9ToH2, hAt.2.2.2.2.2.1 i j _ (hr0_fwd p.2 hp.2), h4c1_p9ToH2_h2ToP9, (hTa.2.1 p.2).1]
  have hInv2 : ∀ᶠ p : ℂ × H2ContactPt in 𝓝 ((0 : ℂ), Phi_loc 0 0),
      Phi_loc p.1 (PhiInv_loc p.1 p.2) = p.2 := by
    filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, Metric.mem_ball_self hr0_pos⟩] with p hp
    dsimp only [Phi_loc, PhiInv_loc]
    rw [(hTa.2.1 _).2, h4c1_h2ToP9_p9ToH2, hAt.2.2.2.2.2.1 j i _ (hr0_rev p.2 hp.2), h4c1_p9ToH2_h2ToP9]
  obtain ⟨Ω', r_src, r_tgt, r_rev, r_inv, k0, kInv0, _, h0Ω', _, hr_rev_pos, hr_rev_le, hr_src_le,
    hr_inv_pos, hr_inv_le, hr_tgt_le, _, _, _, hSheaf_k0, hSheaf_kInv0, hInv_lr0, hInv_rl0, _, _⟩ :=
    h4as.1 ℂ Set.univ 0 r0 Phi_loc PhiInv_loc c_loc isOpen_univ trivial hr0_pos
      hPhi_loc_ana hPhiInv_loc_ana hc_loc_ana hc0_ne hCon_loc hInv1 hInv2
  let k : F1ZSym → F1ZSym := fun P => h2ContactTransOpLift a0Inv (k0 0 P)
  let kInv : F1ZSym → F1ZSym := fun Q => kInv0 0 (h2ContactTransOpLift a0 Q)
  have hCont_Tinv : ContinuousAt (fun y : P9Pt => h2ContactTrans a0Inv (p9ToH2Pt y)) y0 :=
    ContinuousAt.comp (g := h2ContactTrans a0Inv) (f := p9ToH2Pt)
      (hTa_inv.2.2.1 a0).continuousAt h4c1_p9ToH2_clm.continuous.continuousAt
  have hTinv0 : h2ContactTrans a0Inv (p9ToH2Pt y0) = 0 := by
    calc h2ContactTrans a0Inv (p9ToH2Pt y0) = h2ContactTrans a0Inv (h2ContactTrans a0 0) := by rw [hTa.1]
      _ = 0 := (hTa.2.1 0).1
  obtain ⟨ρ1, hρ1_pos, hρ1⟩ := Metric.eventually_nhds_iff.mp
    (hCont_Tinv.preimage_mem_nhds (by show Metric.ball (0 : H2ContactPt) r_inv ∈ 𝓝 (h2ContactTrans a0Inv (p9ToH2Pt y0)); rw [hTinv0]; exact Metric.ball_mem_nhds 0 hr_inv_pos))
  obtain ⟨ρ2, hρ2_pos, hρ2⟩ := Metric.isOpen_iff.mp (hAt.2.1 i j).1 y0 hy0
  let ρ_fwd : ℝ := min ρ1 ρ2
  let ρ_rev : ℝ := r_rev
  have hρ_fwd_pos : 0 < ρ_fwd := lt_min hρ1_pos hρ2_pos
  have hρ_fwd_O : Metric.ball y0 ρ_fwd ⊆ C0.O i j :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hρ2
  have hρ_fwd_inv : ∀ y ∈ Metric.ball y0 ρ_fwd, h2ContactTrans a0Inv (p9ToH2Pt y) ∈ Metric.ball (0 : H2ContactPt) r_inv :=
    fun y hy => hρ1 (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
  have hρ_rev_O : Metric.ball z0 ρ_rev ⊆ C0.O j i := fun w hw => by
    have h1 : p9ToH2Pt w ∈ Metric.ball (Phi_loc 0 0) r0 := by
      rw [hPhi0, Metric.mem_ball, h4c1_p9ToH2_dist]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hw) (hr_rev_le.trans hr_src_le)
    simpa only [h4c1_h2ToP9_p9ToH2] using hr0_rev (p9ToH2Pt w) h1
  let D_fwd : Set F1PhasePt := {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 ρ_fwd}
  let D_rev : Set F1PhasePt := {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball z0 ρ_rev}
  have hDrev_Urev : D_rev ⊆ h2ConicTube (Phi_loc 0 0) r_rev := by
    rw [hPhi0, h4c1_h2ConicTube_eq]
  have hDrev_Usrc : D_rev ⊆ h2ConicTube (Phi_loc 0 0) r_src := fun q hq =>
    ⟨hq.1, lt_of_lt_of_le (hDrev_Urev hq).2 hr_rev_le⟩
  have hDfwd_Uinv : Set.MapsTo (h2ContactTransPhase a0Inv) D_fwd (h2ConicTube 0 r_inv) := by
    intro q hq
    have hq' := hρ_fwd_inv (f1PhaseToContact q) hq.2
    refine ⟨by show (h2ContactTransPhase a0Inv q).2 0 ≠ 0; rw [(hTa_inv.2.2.2.2.1 q).2.2]; exact hq.1, ?_⟩
    rw [h4c1_h2ContactTransPhase_to_contact a0Inv hq.1, h4c1_p9ToH2_h2ToP9]
    simpa [Metric.mem_ball, dist_zero_right] using hq'
  have hDfwd_Utgt : Set.MapsTo (h2ContactTransPhase a0Inv) D_fwd (h2ConicTube 0 r_tgt) := fun q hq =>
    ⟨(hDfwd_Uinv hq).1, lt_of_lt_of_le (hDfwd_Uinv hq).2 hr_inv_le⟩
  let Φ_sym0 : F1PhasePt → F1PhasePt :=
    f1ContactSymplect (fun y => h2ToP9Pt (Phi_loc 0 (p9ToH2Pt y))) (fun y => c_loc 0 (p9ToH2Pt y))
  let ΦInv_sym0 : F1PhasePt → F1PhasePt :=
    f1ContactSymplect (fun y => h2ToP9Pt (PhiInv_loc 0 (p9ToH2Pt y))) (fun y => (c_loc 0 (PhiInv_loc 0 (p9ToH2Pt y)))⁻¹)
  have hSym_fwd_eq : ∀ q ∈ D_fwd, Φ_sym0 (h2ContactTransPhase a0Inv q) =
      f1ContactSymplect (C0.phi i j) (C0.c i j) q := by
    intro q hq
    dsimp only [Φ_sym0, f1ContactSymplect, Phi_loc, c_loc]
    rw [h4c1_h2ContactTransPhase_to_contact a0Inv hq.1, h4c1_p9ToH2_h2ToP9, (hTa.2.1 _).2,
      h4c1_h2ToP9_p9ToH2, h4c1_h2ToP9_p9ToH2, (hTa_inv.2.2.2.2.1 q).2.2]
  have hSym_rev_eq : ∀ w ∈ D_rev, h2ContactTransPhase a0 (ΦInv_sym0 w) =
      f1ContactSymplect (C0.phi j i) (C0.c j i) w := by
    intro w hw
    have hwO : f1PhaseToContact w ∈ C0.O j i := hρ_rev_O hw.2
    have hphiO : C0.phi j i (f1PhaseToContact w) ∈ C0.O i j := hAt.2.2.2.2.1 j i hwO
    have hc_inv : C0.c i j (C0.phi j i (f1PhaseToContact w)) = (C0.c j i (f1PhaseToContact w))⁻¹ := by
      have h1 := hCon.1.2.2 j i j (f1PhaseToContact w) hwO hphiO
      rw [hCon.1.2.1 j _ ((hAt.2.1 j i).2 hwO)] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hΦ_sec : ΦInv_sym0 w ∈ f1ConicSector := by
      dsimp only [ΦInv_sym0, f1ContactSymplect, f1ContactToPhase, c_loc, PhiInv_loc]
      rw [h4c1_h2ToP9_p9ToH2, (hTa.2.1 _).2, h4c1_h2ToP9_p9ToH2, inv_inv]
      exact mul_ne_zero (hcnz_ij _ hphiO) hw.1
    have h1 : f1PhaseToContact (h2ContactTransPhase a0 (ΦInv_sym0 w)) =
        C0.phi j i (f1PhaseToContact w) := by
      rw [h4c1_h2ContactTransPhase_to_contact a0 hΦ_sec]
      have hΦ_sec' : (c_loc 0 (PhiInv_loc 0 (p9ToH2Pt (f1PhaseToContact w))))⁻¹⁻¹ * w.2 0 ≠ 0 := hΦ_sec
      dsimp only [ΦInv_sym0, f1ContactSymplect]
      rw [h4c1_phaseToContact_contactToPhase _ hΦ_sec', h4c1_p9ToH2_h2ToP9]
      dsimp only [PhiInv_loc]
      rw [(hTa.2.1 _).2, h4c1_h2ToP9_p9ToH2, h4c1_h2ToP9_p9ToH2]
    have h2 : (h2ContactTransPhase a0 (ΦInv_sym0 w)).2 0 =
        (C0.c j i (f1PhaseToContact w))⁻¹ * w.2 0 := by
      rw [(hTa.2.2.2.2.1 _).2.2]
      change (c_loc 0 (PhiInv_loc 0 (p9ToH2Pt (f1PhaseToContact w))))⁻¹⁻¹ * w.2 0 = _
      dsimp only [c_loc, PhiInv_loc]
      rw [h4c1_h2ToP9_p9ToH2, (hTa.2.1 _).2, h4c1_h2ToP9_p9ToH2, inv_inv, hc_inv]
    have hp0_l : (h2ContactTransPhase a0 (ΦInv_sym0 w)).2 0 ≠ 0 := by
      rw [(hTa.2.2.2.2.1 _).2.2]; exact hΦ_sec
    have hSelf : f1ContactToPhase (f1PhaseToContact (h2ContactTransPhase a0 (ΦInv_sym0 w)))
        ((h2ContactTransPhase a0 (ΦInv_sym0 w)).2 0) = h2ContactTransPhase a0 (ΦInv_sym0 w) := by
      refine Prod.ext (by ext m; fin_cases m <;> rfl) (by ext m; fin_cases m <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hp0_l])
    dsimp only [f1ContactSymplect]
    rw [← hSelf, h1, h2]
  have hSym_rev_eq2 : ∀ w ∈ D_rev, ΦInv_sym0 w =
      h2ContactTransPhase a0Inv (f1ContactSymplect (C0.phi j i) (C0.c j i) w) := fun w hw => by
    rw [← hSym_rev_eq w hw, (hTa.2.2.2.2.1 _).1]
  have hImg_open_conic : ∀ V : Set F1PhasePt, IsOpen V → f1IsConic V → V ⊆ D_fwd →
      let V_mid := h2ContactTransPhase a0 ⁻¹' V
      IsOpen V_mid ∧ f1IsConic V_mid ∧ V_mid ⊆ h2ConicTube 0 r_inv ∧ V_mid ⊆ h2ConicTube 0 r_tgt ∧
      Set.MapsTo (h2ContactTransPhase a0Inv) V V_mid ∧ Set.MapsTo (h2ContactTransPhase a0) V_mid V := by
    intro V hOV hCV hVsub V_mid
    have hO : IsOpen V_mid := hOV.preimage (continuous_iff_continuousAt.mpr fun q => (h4c1_h2ContactTransPhase_analytic a0 q).continuousAt)
    have hC : f1IsConic V_mid := fun q hq c hc => by
      show h2ContactTransPhase a0 (q.1, c • q.2) ∈ V
      rw [h4c1_h2ContactTransPhase_conic]; exact hCV _ hq c hc
    have hSub_inv : V_mid ⊆ h2ConicTube 0 r_inv := fun q hq => by
      have hmem := hDfwd_Uinv (hVsub hq)
      rwa [(hTa.2.2.2.2.1 q).1] at hmem
    exact ⟨hO, hC, hSub_inv, fun q hq => ⟨(hSub_inv hq).1, lt_of_lt_of_le (hSub_inv hq).2 hr_inv_le⟩,
      fun q hq => by show h2ContactTransPhase a0 (h2ContactTransPhase a0Inv q) ∈ V; rw [(hTa.2.2.2.2.1 q).2.1]; exact hq,
      fun _ hq => hq⟩
  refine ⟨ρ_fwd, ρ_rev, k, kInv, hρ_fwd_pos, hr_rev_pos, hρ_fwd_O, hρ_rev_O, ?_, ?_, ?_, ?_⟩
  · intro V_s V_t hOVs hCVs hVs hOVt hCVt hVt hMap
    let V_mid := h2ContactTransPhase a0 ⁻¹' V_t
    have hM := hImg_open_conic V_t hOVt hCVt hVt
    have hMap1 : Set.MapsTo Φ_sym0 V_mid V_s := fun q hq => by
      have h1 := hSym_fwd_eq (h2ContactTransPhase a0 q) (hVt hq)
      rw [(hTa.2.2.2.2.1 q).1] at h1; rw [h1]; exact hMap hq
    have hL1 := hSheaf_k0 0 h0Ω' V_s V_mid hOVs hCVs (hVs.trans hDrev_Usrc) hM.1 hM.2.1 hM.2.2.2.1 hMap1
    have hL2 := h4c1_localOpMap_mono_tgt hOVt hCVt hM.2.2.2.2.1
      (hTa_inv.2.2.2.2.2 V_mid hM.1 hM.2.1 (fun _ h => (hM.2.2.1 h).1)).2.2.2.1
    exact h4c1_localOpMap_congr_map (h4c1_localOpMap_comp hL1 hL2 hM.2.2.2.2.1)
      (fun q hq => hSym_fwd_eq q (hVt hq))
  · intro V_s V_t hOVs hCVs hVs hOVt hCVt hVt hMap
    let V_mid := h2ContactTransPhase a0 ⁻¹' V_s
    have hM := hImg_open_conic V_s hOVs hCVs hVs
    have hL1 := (hTa.2.2.2.2.2 V_s hOVs hCVs (hVs.trans fun _ h => h.1)).2.2.2.1
    have hMap2 : Set.MapsTo ΦInv_sym0 V_t V_mid := fun w hw => by
      show h2ContactTransPhase a0 (ΦInv_sym0 w) ∈ V_s
      rw [hSym_rev_eq w (hVt hw)]; exact hMap hw
    have hL2 := hSheaf_kInv0 0 h0Ω' V_mid V_t hM.1 hM.2.1 hM.2.2.2.1 hOVt hCVt (hVt.trans hDrev_Urev) hMap2
    exact h4c1_localOpMap_congr_map (h4c1_localOpMap_comp hL1 hL2 hMap2)
      (fun w hw => hSym_rev_eq w (hVt hw))
  · intro V_s V_t V_r hOVs hCVs hVs hOVt hCVt hVt hOVr hCVr hVr hMap1 hMap2 m P hP
    let V_mid := h2ContactTransPhase a0 ⁻¹' V_t
    have hM := hImg_open_conic V_t hOVt hCVt hVt
    have hMap_k0 : Set.MapsTo Φ_sym0 V_mid V_s := fun q hq => by
      have h1 := hSym_fwd_eq (h2ContactTransPhase a0 q) (hVt hq)
      rw [(hTa.2.2.2.2.1 q).1] at h1; rw [h1]; exact hMap1 hq
    have hMap_inv0 : Set.MapsTo ΦInv_sym0 V_r V_mid := fun w hw => by
      show h2ContactTransPhase a0 (ΦInv_sym0 w) ∈ V_t
      rw [hSym_rev_eq w (hVs (hVr hw))]; exact hMap2 hw
    have hk0P : f1ZIsAnalytic m V_mid (k0 0 P) :=
      (hSheaf_k0 0 h0Ω' V_s V_mid hOVs hCVs (hVs.trans hDrev_Usrc) hM.1 hM.2.1 hM.2.2.2.1 hMap_k0).2.2.2.2.1 m P hP |>.1
    have hTcancel : f1ZEqOn V_mid (h2ContactTransOpLift a0 (h2ContactTransOpLift a0Inv (k0 0 P))) (k0 0 P) := by
      have h1 := (hTa_inv.2.2.2.2.2 V_mid hM.1 hM.2.1 (fun _ h => (hM.2.2.1 h).1)).2.2.2.2.1 m (k0 0 P) hk0P
      rwa [hTaInv_eq] at h1
    have hCong := (hSheaf_kInv0 0 h0Ω' V_mid V_r hM.1 hM.2.1 hM.2.2.2.1 hOVr hCVr (hVr.trans (hVs.trans hDrev_Urev)) hMap_inv0).1
      _ _ hTcancel
    have hLR := hInv_lr0 0 h0Ω' V_s V_mid V_r hOVs hCVs (hVs.trans hDrev_Usrc) hM.1 hM.2.1 hM.2.2.2.1
      hOVr hCVr (hVr.trans (hVs.trans hDrev_Urev)) hVr hMap_k0 hMap_inv0 m P hP
    intro d q hq; exact (hCong d q hq).trans (hLR d q hq)
  · intro V_t V_r V_i hOVt hCVt hVt hOVr hCVr hVr hOVi hCVi hVi hMap1 hMap2 m P hP
    let V_mid_t := h2ContactTransPhase a0 ⁻¹' V_t
    let V_mid_i := h2ContactTransPhase a0 ⁻¹' V_i
    have hMt := hImg_open_conic V_t hOVt hCVt hVt
    have hMi := hImg_open_conic V_i hOVi hCVi (hVi.trans hVt)
    have hL_a0 := (hTa.2.2.2.2.2 V_t hOVt hCVt (hVt.trans fun _ h => h.1)).2.2.2.1
    have hP_mid : f1ZIsAnalytic m V_mid_t (h2ContactTransOpLift a0 P) := (hL_a0.2.2.2.2.1 m P hP).1
    have hMap_inv0 : Set.MapsTo ΦInv_sym0 V_r V_mid_t := fun w hw => by
      show h2ContactTransPhase a0 (ΦInv_sym0 w) ∈ V_t
      rw [hSym_rev_eq w (hVr hw)]; exact hMap1 hw
    have hMap_k0 : Set.MapsTo Φ_sym0 V_mid_i V_r := fun q hq => by
      have h1 := hSym_fwd_eq (h2ContactTransPhase a0 q) (hVt (hVi hq))
      rw [(hTa.2.2.2.2.1 q).1] at h1; rw [h1]; exact hMap2 hq
    have hRL := hInv_rl0 0 h0Ω' V_mid_t V_r V_mid_i hMt.1 hMt.2.1 hMt.2.2.2.1
      hOVr hCVr (hVr.trans hDrev_Urev) hMi.1 hMi.2.1 hMi.2.2.1 (fun q hq => hVi hq)
      hMap_inv0 hMap_k0 m _ hP_mid
    have hL_a0Inv := h4c1_localOpMap_mono_tgt hOVi hCVi hMi.2.2.2.2.1
      (hTa_inv.2.2.2.2.2 V_mid_i hMi.1 hMi.2.1 (fun _ h => (hMi.2.2.1 h).1)).2.2.2.1
    have hCong := hL_a0Inv.1 _ _ hRL
    have hCancel := (hTa.2.2.2.2.2 V_i hOVi hCVi ((hVi.trans hVt).trans fun _ h => h.1)).2.2.2.2.1 m P
      (h4c1_f1ZIsAnalytic_mono hOVi hCVi hVi hP)
    intro d q hq; exact (hCong d q hq).trans (hCancel d q hq)

/-- Step 3B: Moving sky-adapted straightening chart + sheaf-local quantization + `ℙ¹ × ℙ¹ \ V'`
avoidance at a chart point `(i, q_i, y0)` of Darboux `C0`. -/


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


private lemma h4c1_f1ZAdd_analytic {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      have h1 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 := (hQ.2.2.2.1 r).2 q hq c hc
      dsimp only [f1Piece, f1ToDrop, f1ZAdd] at h1 h2 ⊢
      rw [h1, h2]; ring⟩,
    fun K hK hKsub => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKsub
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2.2.2.2 K hK hKsub
  let A := max A1 A2
  refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r q hq => ?_⟩
  have h1 : ‖f1ToDrop m P r q.1 q.2‖ ≤ M1 * A ^ r * (r.factorial : ℝ) :=
    (hG1 r q hq).trans (by have := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r; gcongr)
  have h2 : ‖f1ToDrop m Q r q.1 q.2‖ ≤ M2 * A ^ r * (r.factorial : ℝ) :=
    (hG2 r q hq).trans (by have := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r; gcongr)
  calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
      ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
    _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
    _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring


private lemma h4c1_f1ZSmul_analytic {m : ℤ} {U : Set F1PhasePt} {c : ℂ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq lam hlam => by
      have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
      dsimp only [f1Piece, f1ToDrop, f1ZSmul] at h1 ⊢
      rw [h1]; ring⟩,
    fun K hK hKsub => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKsub
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r q hq => ?_⟩
  calc ‖c * f1ToDrop m P r q.1 q.2‖ = ‖c‖ * ‖f1ToDrop m P r q.1 q.2‖ := norm_mul _ _
    _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg c)
    _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

/-- Helper: `h4GermStdModAct` satisfies all standard module-action laws on `(h3Tube V rZ rTh, W)`
via `T_f_1`, `T_g_1` Part (4), and `T_h_4b2` Part (1.3). -/


private lemma h4c1_part1_margins {Lam : ℂ} {n0 n1 : ℕ}
    {C0 : CalibratedAffineTuple (Fin n0)} (hC0 : IsCalibratedAffineObject Lam C0)
    (O : IndependentOperatorTuple (Fin n1))
    (hAt1 : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (ref : Fin n1 → Fin n0) (center : Fin n1 → P9Pt) (rad : Fin n1 → ℝ)
    (W_good : Set MPt) (hOWg : IsOpen W_good) (h0Wg : (0 : MPt) ∈ W_good)
    (hBall : ∀ a : Fin n1, O.UY a = Metric.ball (center a) (rad a) ∧ Metric.closedBall (center a) (rad a) ⊆ C0.U (ref a))
    (hRef_Q : ∀ x ∈ W_good, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n1),
      AtlasInChart O.OY (O.Q x ab1 ab2 z) a →
      AtlasInChart C0.O (C0.Q x ab1 ab2 z) (ref a) ∧
      atlasCoord O.phiY (O.Q x ab1 ab2 z) a = atlasCoord C0.phi (C0.Q x ab1 ab2 z) (ref a))
    (hAvoid_inf : ∀ x ∈ W_good, ∀ (a : Fin n1) (ab1 ab2 : Bool) (p : ℂ × ℂ),
      ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
      AtlasInChart C0.O (C0.Q x ab1 ab2 p) (ref a) →
      atlasCoord C0.phi (C0.Q x ab1 ab2 p) (ref a) ∈ Metric.closedBall (center a) (rad a) →
      (ab1 ≠ (O.modPatch a).1 → p.1 ≠ 0) ∧ (ab2 ≠ (O.modPatch a).2 → p.2 ≠ 0))
    (hUOp_oc : ∀ a, IsOpen (O.UOp a) ∧ f1IsConic (O.UOp a))
    (hLocOp : ∀ a b, f1IsLocalOpMap (O.UOp b) (O.OOp a b) (O.phiOp a b) (opClassicalSymbolMap O.phiY O.cY a b))
    (hCone1 : ∀ x, O.coneFrame x = 1)
    (hRoot_def : ∀ a b x ab1 ab2 p,
      O.rootTrans a b x ab1 ab2 p =
        h4P1RootTrans (O.modPatch a) (O.modPatch b) (p1p1Coord (ab1, ab2) (O.modPatch a) p)) :
    OpHasSymbolAndRootMargins O := by
  have hAt0 := hC0.1.1
  obtain ⟨W_hol0, hWhol0_nhds, hQ0_hol⟩ := hC0.1.2.2.1
  obtain ⟨W_hol0_o, hWhol0_sub, hWhol0_open, h0_hol0⟩ := mem_nhds_iff.mp hWhol0_nhds
  refine ⟨fun a b K hK hKsub => ?_, ?_⟩
  · have hLY : ∀ c : Fin 3, ∃ M A : ℝ, f1DropHasGevrey K (f1ToDrop 0 (O.phiOp a b (f1ZCoordY c))) M A := fun c =>
      ((hLocOp a b).2.2.2.2.1 0 (f1ZCoordY c) (h4c1_f1ZCoordY_analytic (hUOp_oc b).1 (hUOp_oc b).2 c)).1.2.2.2.2 K hK hKsub
    have hLP : ∀ c : Fin 3, ∃ M A : ℝ, f1DropHasGevrey K (f1ToDrop 1 (O.phiOp a b (f1ZCoordP c))) M A := fun c =>
      ((hLocOp a b).2.2.2.2.1 1 (f1ZCoordP c) (h4c1_f1ZCoordP_analytic (hUOp_oc b).1 (hUOp_oc b).2 c)).1.2.2.2.2 K hK hKsub
    choose MY AY hMY using hLY
    choose MP AP hMP using hLP
    let M : ℝ := max (max (MY 0) (max (MY 1) (MY 2))) (max (MP 0) (max (MP 1) (MP 2)))
    let A : ℝ := max (max (AY 0) (max (AY 1) (AY 2))) (max (AP 0) (max (AP 1) (AP 2)))
    have hMY_le : ∀ c : Fin 3, MY c ≤ M := fun c => by fin_cases c <;> simp [M]
    have hMP_le : ∀ c : Fin 3, MP c ≤ M := fun c => by fin_cases c <;> simp [M]
    have hAY_le : ∀ c : Fin 3, AY c ≤ A := fun c => by fin_cases c <;> simp [A]
    have hAP_le : ∀ c : Fin 3, AP c ≤ A := fun c => by fin_cases c <;> simp [A]
    have hM_nn : 0 ≤ M := le_trans (hMY 0).1 (hMY_le 0)
    have hA_pos : 0 < A := lt_of_lt_of_le (hMY 0).2.1 (hAY_le 0)
    refine ⟨M, A, fun c => ⟨hM_nn, hA_pos, fun r q hq => ?_⟩, fun c => ⟨hM_nn, hA_pos, fun r q hq => ?_⟩⟩
    · have hPow := pow_le_pow_left₀ (hMY c).2.1.le (hAY_le c) r
      exact ((hMY c).2.2 r q hq).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (hMY_le c) hPow (pow_nonneg (hMY c).2.1.le r) hM_nn) (Nat.cast_nonneg _))
    · have hPow := pow_le_pow_left₀ (hMP c).2.1.le (hAP_le c) r
      exact ((hMP c).2.2 r q hq).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (hMP_le c) hPow (pow_nonneg (hMP c).2.1.le r) hM_nn) (Nat.cast_nonneg _))
  · obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.isOpen_iff.mp (hOWg.inter hWhol0_open) 0 ⟨h0Wg, h0_hol0⟩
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
            AtlasInChart O.OY (O.Q x idx.2.2.1 idx.2.2.2 p) idx.1 →
            AtlasInChart O.OY (O.Q x idx.2.2.1 idx.2.2.2 p) idx.2.1 →
            rLo ≤ ‖O.rootTrans idx.1 idx.2.1 x idx.2.2.1 idx.2.2.2 p‖ ∧
            ‖O.rootTrans idx.1 idx.2.1 x idx.2.2.1 idx.2.2.2 p‖ ≤ rHi := by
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
          (ab1 ≠ (O.modPatch a).1 → xp.2.1 ≠ 0) ∧ (ab2 ≠ (O.modPatch a).2 → xp.2.2 ≠ 0) ∧
          ((O.modPatch a).1 ≠ (O.modPatch b).1 → (p1p1Coord (ab1, ab2) (O.modPatch a) xp.2).1 ≠ 0) ∧
          ((O.modPatch a).2 ≠ (O.modPatch b).2 → (p1p1Coord (ab1, ab2) (O.modPatch a) xp.2).2 ≠ 0) := by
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
      have hCont_rt : ContinuousOn (fun xp : MPt × (ℂ × ℂ) => ‖O.rootTrans a b xp.1 ab1 ab2 xp.2‖) K_ab := by
        refine ContinuousOn.norm fun xp hxp => ContinuousAt.continuousWithinAt ?_
        have hn := hNz xp hxp
        have hEq : (fun z : MPt × (ℂ × ℂ) => O.rootTrans a b z.1 ab1 ab2 z.2) =
            fun z => h4P1RootTrans (O.modPatch a) (O.modPatch b) (p1p1Coord (ab1, ab2) (O.modPatch a) z.2) :=
          funext fun z => hRoot_def a b z.1 ab1 ab2 z.2
        rw [hEq]
        have hpc : ContinuousAt (fun z : MPt × (ℂ × ℂ) => p1p1Coord (ab1, ab2) (O.modPatch a) z.2) xp := by
          refine ContinuousAt.prodMk ?_ ?_
          · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
            · exact (continuous_fst.comp continuous_snd).continuousAt
            · exact ((continuous_fst.comp continuous_snd).continuousAt).inv₀ (hn.1 h)
          · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
            · exact (continuous_snd.comp continuous_snd).continuousAt
            · exact ((continuous_snd.comp continuous_snd).continuousAt).inv₀ (hn.2.1 h)
        dsimp only [h4P1RootTrans]
        have hf1 : ContinuousAt (fun z : MPt × (ℂ × ℂ) =>
            if (O.modPatch a).1 = (O.modPatch b).1 then (1 : ℂ) else (h4P1Phase (O.modPatch a).1 / h4P1Phase (O.modPatch b).1) * (p1p1Coord (ab1, ab2) (O.modPatch a) z.2).1⁻¹) xp := by
          split_ifs with h
          · exact continuousAt_const
          · exact continuousAt_const.mul ((continuous_fst.continuousAt.comp hpc).inv₀ (hn.2.2.1 h))
        have hf2 : ContinuousAt (fun z : MPt × (ℂ × ℂ) =>
            if (O.modPatch a).2 = (O.modPatch b).2 then (1 : ℂ) else (h4P1Phase (O.modPatch a).2 / h4P1Phase (O.modPatch b).2) * (p1p1Coord (ab1, ab2) (O.modPatch a) z.2).2⁻¹) xp := by
          split_ifs with h
          · exact continuousAt_const
          · exact continuousAt_const.mul ((continuous_snd.continuousAt.comp hpc).inv₀ (hn.2.2.2 h))
        exact hf1.mul hf2
      have hIn_Kab : ∀ x ∈ Metric.closedBall (0 : MPt) δ, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
          AtlasInChart O.OY (O.Q x ab1 ab2 p) a → AtlasInChart O.OY (O.Q x ab1 ab2 p) b → (x, p) ∈ K_ab := by
        intro x hx p hp1 hp2 ha hb
        have hCa := hRef_Q x (hCB_sub hx).1 ab1 ab2 p a ha
        have hCb := hRef_Q x (hCB_sub hx).1 ab1 ab2 p b hb
        have haU : atlasCoord O.phiY (O.Q x ab1 ab2 p) a ∈ O.UY a := (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ ha)
        have hbU : atlasCoord O.phiY (O.Q x ab1 ab2 p) b ∈ O.UY b := (hAt1.2.1 b _).2 (hAt1.2.2.2.2.1 _ _ hb)
        rw [(hBall a).1] at haU; rw [(hBall b).1] at hbU
        exact ⟨⟨hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hp1,
            by simpa [Metric.mem_closedBall, dist_zero_right] using hp2⟩,
          hCa.1, by rw [← hCa.2]; exact Metric.ball_subset_closedBall haU,
          hCb.1, by rw [← hCb.2]; exact Metric.ball_subset_closedBall hbU⟩
      by_cases hne : K_ab.Nonempty
      · obtain ⟨xp_min, hminK, hmin⟩ := hKab_comp.exists_isMinOn hne hCont_rt
        obtain ⟨xp_max, hmaxK, hmax⟩ := hKab_comp.exists_isMaxOn hne hCont_rt
        have hLo_pos : 0 < ‖O.rootTrans a b xp_min.1 ab1 ab2 xp_min.2‖ := by
          rw [norm_pos_iff, hRoot_def]
          have hn := hNz xp_min hminK
          exact h4c1_rootTrans_ne_zero (O.modPatch a) (O.modPatch b) _ hn.2.2.1 hn.2.2.2
        exact ⟨‖O.rootTrans a b xp_min.1 ab1 ab2 xp_min.2‖, ‖O.rootTrans a b xp_max.1 ab1 ab2 xp_max.2‖,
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
        rLo, rHi, 1, 1, hrLo_pos, hrLe, zero_lt_one, le_rfl,
        fun x _ => by rw [hCone1 x, norm_one]; exact ⟨le_rfl, le_rfl⟩,
        fun a b ab1 ab2 x hx p hp1 hp2 ha hb => ?_⟩
      have hb := (hrBnd (a, b, ab1, ab2)).2.2 x hx p hp1 hp2 ha hb
      exact ⟨(Finset.inf'_le rLof (Finset.mem_univ (a, b, ab1, ab2))).trans hb.1,
        hb.2.trans (Finset.le_sup' rHif (Finset.mem_univ (a, b, ab1, ab2)))⟩
    · refine ⟨Metric.closedBall (0 : MPt) δ, Metric.closedBall_mem_nhds 0 hδ_pos,
        1, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl,
        fun x _ => by rw [hCone1 x, norm_one]; exact ⟨le_rfl, le_rfl⟩,
        fun a b ab1 ab2 _ _ _ _ _ _ _ => absurd ⟨(a, b, ab1, ab2), Finset.mem_univ _⟩ hS_ne⟩

/-- Step 5D: Glue unique normalized unitary triple associators `COp a b c` and prove the full
quadruple algebroid equation on `O4Op a b c d` via `T_h_4a_sheaf` Part (2) (with `E := Fin 0 → ℂ`). -/


private lemma h4c1_part1_glue_COp
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (h4as : T_h_4a_sheaf_contact_quant_v1)
    {Lam : ℂ} {n1 : ℕ} {C1 : CalibratedAffineTuple (Fin n1)}
    (hC1 : IsCalibratedAffineObject Lam C1)
    (phiOp : Fin n1 → Fin n1 → F1ZSym → F1ZSym)
    (UOp : Fin n1 → Set F1PhasePt) (OOp : Fin n1 → Fin n1 → Set F1PhasePt)
    (O3Op : Fin n1 → Fin n1 → Fin n1 → Set F1PhasePt)
    (O4Op : Fin n1 → Fin n1 → Fin n1 → Fin n1 → Set F1PhasePt)
    (hUOp_eq : ∀ a, UOp a = {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.U a})
    (hOOp_eq : ∀ a b, OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.O a b})
    (hO3Op_eq : ∀ a b c, O3Op a b c =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.O a b ∧
        C1.phi a b (f1PhaseToContact q) ∈ C1.O b c ∧ f1PhaseToContact q ∈ C1.O a c})
    (hO4Op_eq : ∀ a b c d, O4Op a b c d =
      {q ∈ O3Op a b c | q ∈ O3Op a c d ∧ q ∈ O3Op a b d ∧
        f1ContactSymplect (C1.phi a b) (C1.c a b) q ∈ O3Op b c d})
    (hPhi_sheaf : ∀ a b, f1IsSheafLocalOpMap (UOp b) (OOp a b) (phiOp a b)
      (f1ContactSymplect (C1.phi a b) (C1.c a b)))
    (hPhi_inv : ∀ a b V_s V_t V_r,
      IsOpen V_s → f1IsConic V_s → V_s ⊆ UOp b →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ OOp a b →
      IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s → V_r ⊆ OOp b a →
      Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) V_t V_s →
      Set.MapsTo (f1ContactSymplect (C1.phi b a) (C1.c b a)) V_r V_t →
      ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (phiOp b a (phiOp a b P)) P) :
    ∃ COp : Fin n1 → Fin n1 → Fin n1 → F1ZSym,
      (∀ a b c,
        f1ZIsAnalytic 0 (O3Op a b c) (COp a b c) ∧
        f1FirstUnitClass (O3Op a b c) (COp a b c) ∧
        f1ZEqOn (O3Op a b c) (f1ZProd 0 0 (f1ZAdjoint 0 (COp a b c)) (COp a b c)) f1ZOne ∧
        f1ZEqOn (O3Op a b c) (f1ZProd 0 0 (COp a b c) (f1ZAdjoint 0 (COp a b c))) f1ZOne) ∧
      (∀ a b c V_c V_a,
        IsOpen V_c → f1IsConic V_c → V_c ⊆ UOp c →
        IsOpen V_a → f1IsConic V_a → V_a ⊆ O3Op a b c →
        Set.MapsTo (f1ContactSymplect (C1.phi a c) (C1.c a c)) V_a V_c →
        ∀ m P, f1ZIsAnalytic m V_c P →
          f1ZEqOn V_a (phiOp a b (phiOp b c P))
            (f1ZProd m 0 (f1ZProd 0 m (COp a b c) (phiOp a c P)) (f1ZAdjoint 0 (COp a b c)))) ∧
      (∀ a b c d,
        f1ZEqOn (O4Op a b c d)
          (f1ZProd 0 0 (COp a b c) (COp a c d))
          (f1ZProd 0 0 (phiOp a b (COp b c d)) (COp a b d))) := by
  have hAt := hC1.1.1
  have hCon := hC1.1.2.1
  have hcnz : ∀ u v, ∀ y ∈ C1.O u v, C1.c u v y ≠ 0 := by
    intro u v y hy h0
    have h1 := hCon.1.2.2 u v u y hy (hAt.2.2.2.2.1 u v hy)
    rw [h0, mul_zero, hCon.1.2.1 u y ((hAt.2.1 u v).2 hy)] at h1; exact one_ne_zero h1.symm
  have hSec_open : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hOOp_open : ∀ u v, IsOpen (OOp u v) := fun u v => by
    rw [hOOp_eq u v]; exact h4c1_phaseToContact_continuousOn.isOpen_inter_preimage hSec_open (hAt.2.1 u v).1
  have hOOp_conic : ∀ u v, f1IsConic (OOp u v) := fun u v q hq c hc => by
    rw [hOOp_eq u v] at hq ⊢; exact ⟨mul_ne_zero hc hq.1, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩
  have hOOp_sub_U : ∀ u v, OOp u v ⊆ UOp u := fun u v q hq => by
    rw [hOOp_eq] at hq; rw [hUOp_eq]; exact ⟨hq.1, (hAt.2.1 u v).2 hq.2⟩
  have hSym_cont : ∀ u v, ContinuousOn (f1ContactSymplect (C1.phi u v) (C1.c u v)) (OOp u v) := fun u v =>
    h4c1_symplect_continuousOn (fun _ h => by rw [hOOp_eq] at h; exact h.1)
      (fun _ h => by rw [hOOp_eq] at h; exact h.2)
      (hAt.2.2.2.1 u v).continuousOn (hCon.1.1 u v).continuousOn (hcnz u v)
  have hSym_maps : ∀ u v, Set.MapsTo (f1ContactSymplect (C1.phi u v) (C1.c u v)) (OOp u v) (OOp v u) := fun u v q hq => by
    rw [hOOp_eq] at hq ⊢; have hnz := hcnz u v _ hq.2
    exact ⟨mul_ne_zero (inv_ne_zero hnz) hq.1, by rw [h4c1_phaseToContact_symplect _ _ hq.1 hnz]; exact hAt.2.2.2.2.1 u v hq.2⟩
  have hSym_inv : ∀ u v, ∀ q ∈ OOp u v,
      f1ContactSymplect (C1.phi v u) (C1.c v u) (f1ContactSymplect (C1.phi u v) (C1.c u v) q) = q := by
    intro u v q hq; rw [hOOp_eq] at hq; have hnz := hcnz u v _ hq.2
    have hprod : C1.c v u (C1.phi u v (f1PhaseToContact q)) * C1.c u v (f1PhaseToContact q) = 1 := by
      have h1 := hCon.1.2.2 u v u (f1PhaseToContact q) hq.2 (hAt.2.2.2.2.1 u v hq.2)
      rwa [hCon.1.2.1 u _ ((hAt.2.1 u v).2 hq.2)] at h1
    rw [h4c1_symplect_comp hq.1 hnz]
    dsimp only [f1ContactSymplect]; rw [hAt.2.2.2.2.2.1 u v _ hq.2, hprod, inv_one, one_mul]
    exact Prod.ext (by ext m; fin_cases m <;> rfl)
      (by ext m; fin_cases m <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq.1])
  have hSym_comp3 : ∀ a b c, ∀ q ∈ O3Op a b c,
      f1ContactSymplect (C1.phi b c) (C1.c b c) (f1ContactSymplect (C1.phi a b) (C1.c a b) q) =
        f1ContactSymplect (C1.phi a c) (C1.c a c) q := by
    intro a b c q hq; rw [hO3Op_eq] at hq; have hnz := hcnz a b _ hq.2.1
    rw [h4c1_symplect_comp hq.1 hnz]
    dsimp only [f1ContactSymplect]
    rw [(hAt.2.2.2.2.2.2.1 a b c _ hq.2.1 hq.2.2.1).2, hCon.1.2.2 a b c _ hq.2.1 hq.2.2.1]
  have hO3_open : ∀ a b c, IsOpen (O3Op a b c) := fun a b c => by
    have h1 : IsOpen (OOp a b ∩ OOp a c) := (hOOp_open a b).inter (hOOp_open a c)
    have hEq : O3Op a b c = (OOp a b ∩ OOp a c) ∩ (f1ContactSymplect (C1.phi a b) (C1.c a b)) ⁻¹' OOp b c := by
      ext q; rw [hO3Op_eq, hOOp_eq, hOOp_eq, hOOp_eq]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, ⟨h1, h4⟩⟩,
          mul_ne_zero (inv_ne_zero (hcnz a b _ h2)) h1, by rw [h4c1_phaseToContact_symplect _ _ h1 (hcnz a b _ h2)]; exact h3⟩,
        fun ⟨⟨⟨h1, h2⟩, ⟨_, h4⟩⟩, _, h3⟩ => ⟨h1, h2, by rwa [h4c1_phaseToContact_symplect _ _ h1 (hcnz a b _ h2)] at h3, h4⟩⟩
    rw [hEq]; exact ((hSym_cont a b).mono Set.inter_subset_left).isOpen_inter_preimage h1 (hOOp_open b c)
  have hO3_conic : ∀ a b c, f1IsConic (O3Op a b c) := fun a b c q hq lam hlam => by
    rw [hO3Op_eq] at hq ⊢; exact ⟨mul_ne_zero hlam hq.1, by simpa only [h4c1_phaseToContact_conic hlam] using hq.2⟩
  have hO3_maps_bc : ∀ a b c, Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) (O3Op a b c) (OOp b c) := fun a b c q hq => by
    rw [hO3Op_eq] at hq; rw [hOOp_eq]; have hnz := hcnz a b _ hq.2.1
    exact ⟨mul_ne_zero (inv_ne_zero hnz) hq.1, by rw [h4c1_phaseToContact_symplect _ _ hq.1 hnz]; exact hq.2.2.1⟩
  have hO4_open : ∀ a b c d, IsOpen (O4Op a b c d) := fun a b c d => by
    have h1 : IsOpen (O3Op a b c ∩ O3Op a c d ∩ O3Op a b d) :=
      ((hO3_open a b c).inter (hO3_open a c d)).inter (hO3_open a b d)
    have hEq : O4Op a b c d = (O3Op a b c ∩ O3Op a c d ∩ O3Op a b d) ∩
        (f1ContactSymplect (C1.phi a b) (C1.c a b)) ⁻¹' O3Op b c d := by
      ext q; rw [hO4Op_eq]; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hEq]
    exact ((hSym_cont a b).mono fun q h => by have := h.1.1; rw [hO3Op_eq] at this; rw [hOOp_eq]; exact ⟨this.1, this.2.1⟩).isOpen_inter_preimage h1 (hO3_open b c d)
  have hO4_conic : ∀ a b c d, f1IsConic (O4Op a b c d) := fun a b c d q hq lam hlam => by
    rw [hO4Op_eq] at hq ⊢
    exact ⟨hO3_conic a b c q hq.1 lam hlam, hO3_conic a c d q hq.2.1 lam hlam, hO3_conic a b d q hq.2.2.1 lam hlam,
      by rw [h4c1_symplect_conic _ _ hlam]; exact hO3_conic b c d _ hq.2.2.2 lam hlam⟩
  have hFam_const0 : ∀ {U : Set F1PhasePt} {R : F1ZSym}, f1ZIsAnalytic 0 U R →
      h2FamilyIsAnalytic 0 (Set.univ : Set (Fin 0 → ℂ)) U (fun _ => R) := fun hR =>
    ⟨⟨isOpen_univ, hR.2.1, hR.2.2.1, fun _ _ => hR.1,
      fun r => ⟨(hR.2.2.2.1 r).1.comp analyticOnNhd_snd (fun p hp => hp.2), fun _ _ => (hR.2.2.2.1 r).2⟩⟩,
     fun S K _ _ hK hKsub => by obtain ⟨M, A, hM, hA, hG⟩ := hR.2.2.2.2 K hK hKsub; exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hG⟩⟩⟩
  -- Build COp a b c via T_h_4a_sheaf Part (2) on (U_src, O3Op a b c)
  have hEx_C : ∀ a b c : Fin n1, ∃ C : F1ZSym,
      f1ZIsAnalytic 0 (O3Op a b c) C ∧
      f1FirstUnitClass (O3Op a b c) C ∧
      f1ZEqOn (O3Op a b c) (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne ∧
      f1ZEqOn (O3Op a b c) (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne ∧
      (∀ V_c V_a, IsOpen V_c → f1IsConic V_c → V_c ⊆ UOp c →
        IsOpen V_a → f1IsConic V_a → V_a ⊆ O3Op a b c →
        Set.MapsTo (f1ContactSymplect (C1.phi a c) (C1.c a c)) V_a V_c →
        ∀ m P, f1ZIsAnalytic m V_c P →
          f1ZEqOn V_a (phiOp a b (phiOp b c P))
            (f1ZProd m 0 (f1ZProd 0 m C (phiOp a c P)) (f1ZAdjoint 0 C))) := by
    intro a b c
    let U_tgt : Set F1PhasePt := O3Op a b c
    let U_src : Set F1PhasePt := OOp c a ∩ (f1ContactSymplect (C1.phi c a) (C1.c c a)) ⁻¹' U_tgt
    have hOUs : IsOpen U_src := (hSym_cont c a).isOpen_inter_preimage (hOOp_open c a) (hO3_open a b c)
    have hCUs : f1IsConic U_src := fun q hq lam hlam =>
      ⟨hOOp_conic c a q hq.1 lam hlam, by show f1ContactSymplect (C1.phi c a) (C1.c c a) (q.1, lam • q.2) ∈ U_tgt; rw [h4c1_symplect_conic _ _ hlam]; exact hO3_conic a b c _ hq.2 lam hlam⟩
    have hUt_Oac : U_tgt ⊆ OOp a c := fun q hq => by dsimp only [U_tgt] at hq; rw [hO3Op_eq] at hq; rw [hOOp_eq]; exact ⟨hq.1, hq.2.2.2⟩
    have hMap_ac : Set.MapsTo (f1ContactSymplect (C1.phi a c) (C1.c a c)) U_tgt U_src := fun q hq =>
      ⟨hSym_maps a c (hUt_Oac hq), by show f1ContactSymplect (C1.phi c a) (C1.c c a) (f1ContactSymplect (C1.phi a c) (C1.c a c) q) ∈ U_tgt; rw [hSym_inv a c q (hUt_Oac hq)]; exact hq⟩
    have hMap_ca : Set.MapsTo (f1ContactSymplect (C1.phi c a) (C1.c c a)) U_src U_tgt := fun _ h => h.2
    have hSheaf2 : f1IsSheafLocalOpMap U_src U_tgt (fun P => phiOp a b (phiOp b c P))
        (f1ContactSymplect (C1.phi a c) (C1.c a c)) := by
      intro Vs Vt hOVs hCVs hVs hOVt hCVt hVt hM
      let V_mid : Set F1PhasePt := OOp b a ∩ (f1ContactSymplect (C1.phi b a) (C1.c b a)) ⁻¹' Vt
      have hOVm : IsOpen V_mid := (hSym_cont b a).isOpen_inter_preimage (hOOp_open b a) hOVt
      have hCVm : f1IsConic V_mid := fun q hq lam hlam =>
        ⟨hOOp_conic b a q hq.1 lam hlam, by show f1ContactSymplect (C1.phi b a) (C1.c b a) (q.1, lam • q.2) ∈ Vt; rw [h4c1_symplect_conic _ _ hlam]; exact hCVt _ hq.2 lam hlam⟩
      have hVm_Obc : V_mid ⊆ OOp b c := fun q hq => by
        have h1 := hO3_maps_bc a b c (hVt hq.2)
        rwa [hSym_inv b a q hq.1] at h1
      have hMap_ab_m : Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) Vt V_mid := fun q hq =>
        have hOab : q ∈ OOp a b := by have h := hVt hq; dsimp only [U_tgt] at h; rw [hO3Op_eq] at h; rw [hOOp_eq]; exact ⟨h.1, h.2.1⟩
        ⟨hSym_maps a b hOab, by show f1ContactSymplect (C1.phi b a) (C1.c b a) (f1ContactSymplect (C1.phi a b) (C1.c a b) q) ∈ Vt; rw [hSym_inv a b q hOab]; exact hq⟩
      have hMap_bc_m : Set.MapsTo (f1ContactSymplect (C1.phi b c) (C1.c b c)) V_mid Vs := fun q hq => by
        have h1 := hSym_comp3 a b c (f1ContactSymplect (C1.phi b a) (C1.c b a) q) (hVt hq.2)
        rw [hSym_inv b a q hq.1] at h1; rw [h1]; exact hM hq.2
      have hL1 := hPhi_sheaf b c Vs V_mid hOVs hCVs (hVs.trans (Set.inter_subset_left.trans (hOOp_sub_U c a)))
        hOVm hCVm hVm_Obc hMap_bc_m
      have hL2 := hPhi_sheaf a b V_mid Vt hOVm hCVm (hVm_Obc.trans (hOOp_sub_U b c))
        hOVt hCVt (hVt.trans fun q hq => by dsimp only [U_tgt] at hq; rw [hO3Op_eq] at hq; rw [hOOp_eq]; exact ⟨hq.1, hq.2.1⟩) hMap_ab_m
      exact h4c1_localOpMap_congr_map (h4c1_localOpMap_comp hL1 hL2 hMap_ab_m) (fun q hq => hSym_comp3 a b c q (hVt hq))
    have hY_ana : ∀ r : Fin 3, f1ZIsAnalytic 0 U_tgt (phiOp a b (phiOp b c (phiOp c a (f1ZCoordY r)))) := fun r =>
      (hSheaf2 U_src U_tgt hOUs hCUs Subset.rfl (hO3_open a b c) (hO3_conic a b c) Subset.rfl hMap_ac).2.2.2.2.1 0 _
        ((hPhi_sheaf c a U_tgt U_src (hO3_open a b c) (hO3_conic a b c) (hUt_Oac.trans (hOOp_sub_U a c))
          hOUs hCUs Set.inter_subset_left hMap_ca).2.2.2.2.1 0 _ (h4c1_f1ZCoordY_analytic (hO3_open a b c) (hO3_conic a b c) r)).1 |>.1
    obtain ⟨Pf, hPf_ana, _, hPf_at⟩ := h4as.2 (Fin 0 → ℂ) Set.univ U_src U_tgt
      (fun _ => f1ContactSymplect (C1.phi a c) (C1.c a c)) (fun _ => f1ContactSymplect (C1.phi c a) (C1.c c a))
      (fun _ => phiOp a c) (fun _ => phiOp c a) (fun _ P => phiOp a b (phiOp b c P))
      isOpen_univ hOUs hCUs (Set.inter_subset_left.trans fun q hq => by rw [hOOp_eq] at hq; exact hq.1)
      (hO3_open a b c) (hO3_conic a b c) (fun q hq => by dsimp only [U_tgt] at hq; rw [hO3Op_eq] at hq; exact hq.1)
      (fun _ _ => ⟨(hSym_cont a c).mono hUt_Oac, (hSym_cont c a).mono Set.inter_subset_left,
        fun _ _ _ hc => h4c1_symplect_conic _ _ hc, fun _ _ _ hc => h4c1_symplect_conic _ _ hc,
        hMap_ac, hMap_ca, fun q hq => hSym_inv a c q (hUt_Oac hq), fun z hz => hSym_inv c a z hz.1⟩)
      (fun _ _ Vs Vt hOVs hCVs hVs hOVt hCVt hVt hM =>
        hPhi_sheaf a c Vs Vt hOVs hCVs (hVs.trans (Set.inter_subset_left.trans (hOOp_sub_U c a)))
          hOVt hCVt (hVt.trans hUt_Oac) hM)
      (fun _ _ Vt Vs hOVt hCVt hVt hOVs hCVs hVs hM =>
        hPhi_sheaf c a Vt Vs hOVt hCVt (hVt.trans (hUt_Oac.trans (hOOp_sub_U a c)))
          hOVs hCVs (hVs.trans Set.inter_subset_left) hM)
      (fun _ _ => hSheaf2)
      (fun _ _ V hOV hCV hV m P hP => by
        let V_s := U_src ∩ (f1ContactSymplect (C1.phi c a) (C1.c c a)) ⁻¹' V
        have hOVs : IsOpen V_s := ((hSym_cont c a).mono Set.inter_subset_left).isOpen_inter_preimage hOUs hOV
        have hCVs : f1IsConic V_s := fun z hz lam hlam =>
          ⟨hCUs z hz.1 lam hlam, by show f1ContactSymplect (C1.phi c a) (C1.c c a) (z.1, lam • z.2) ∈ V; rw [h4c1_symplect_conic _ _ hlam]; exact hCV _ hz.2 lam hlam⟩
        exact hPhi_inv c a V V_s V hOV hCV (hV.trans (hUt_Oac.trans (hOOp_sub_U a c)))
          hOVs hCVs (Set.inter_subset_left.trans Set.inter_subset_left) hOV hCV Subset.rfl (hV.trans hUt_Oac)
          (fun z hz => hz.2) (fun q hq => ⟨hMap_ac (hV hq), by show f1ContactSymplect (C1.phi c a) (C1.c c a) (f1ContactSymplect (C1.phi a c) (C1.c a c) q) ∈ V; rw [hSym_inv a c q (hUt_Oac (hV hq))]; exact hq⟩) m P hP)
      (fun _ _ V hOV hCV hV m P hP => by
        let V_t := U_tgt ∩ (f1ContactSymplect (C1.phi a c) (C1.c a c)) ⁻¹' V
        have hOVt : IsOpen V_t := ((hSym_cont a c).mono hUt_Oac).isOpen_inter_preimage (hO3_open a b c) hOV
        have hCVt : f1IsConic V_t := fun q hq lam hlam =>
          ⟨hO3_conic a b c q hq.1 lam hlam, by show f1ContactSymplect (C1.phi a c) (C1.c a c) (q.1, lam • q.2) ∈ V; rw [h4c1_symplect_conic _ _ hlam]; exact hCV _ hq.2 lam hlam⟩
        exact hPhi_inv a c V V_t V hOV hCV (hV.trans (Set.inter_subset_left.trans (hOOp_sub_U c a)))
          hOVt hCVt (Set.inter_subset_left.trans hUt_Oac) hOV hCV Subset.rfl (hV.trans Set.inter_subset_left)
          (fun q hq => hq.2) (fun z hz => ⟨hMap_ca (hV hz), by show f1ContactSymplect (C1.phi a c) (C1.c a c) (f1ContactSymplect (C1.phi c a) (C1.c c a) z) ∈ V; rw [hSym_inv c a z (hV hz).1]; exact hz⟩) m P hP)
      (fun r => hFam_const0 (hY_ana r))
    have hP0 := hPf_at 0 trivial
    have hP0_ana : f1ZIsAnalytic 0 U_tgt (Pf 0) :=
      ⟨hPf_ana.1.2.2.2.1 0 trivial, hPf_ana.1.2.1, hPf_ana.1.2.2.1,
       fun r => ⟨fun q hq => ((hPf_ana.1.2.2.2.2 r).1 (0, q) ⟨trivial, hq⟩).comp (analyticAt_const.prod analyticAt_id),
         (hPf_ana.1.2.2.2.2 r).2 0 trivial⟩,
       fun K hK hKsub => by obtain ⟨M, A, _, _, hG⟩ := hPf_ana.2 {(0 : Fin 0 → ℂ)} K isCompact_singleton (fun _ _ => trivial) hK hKsub; exact ⟨M, A, hG 0 rfl⟩⟩
    refine ⟨Pf 0, hP0_ana, hP0.1, hP0.2.1, hP0.2.2.1, fun V_c V_a hOVc hCVc hVc hOVa hCVa hVa hM m P hP => ?_⟩
    exact hP0.2.2.2.1 (V_c ∩ U_src) V_a (hOVc.inter hOUs) (fun q hq lam hlam => ⟨hCVc q hq.1 lam hlam, hCUs q hq.2 lam hlam⟩)
      Set.inter_subset_right hOVa hCVa hVa (fun q hq => ⟨hM hq, hMap_ac (hVa hq)⟩) m P
      (h4c1_f1ZIsAnalytic_mono (hOVc.inter hOUs) (fun q hq lam hlam => ⟨hCVc q hq.1 lam hlam, hCUs q hq.2 lam hlam⟩) Set.inter_subset_left hP)
  choose COp hCOp_all using hEx_C
  refine ⟨COp, fun a b c => ⟨(hCOp_all a b c).1, (hCOp_all a b c).2.1, (hCOp_all a b c).2.2.1, (hCOp_all a b c).2.2.2.1⟩,
    fun a b c => (hCOp_all a b c).2.2.2.2, fun a b c d => ?_⟩
  -- Quadruple algebroid equation on O4Op a b c d via T_h_4a_sheaf Part (2) uniqueness!
  let U4 : Set F1PhasePt := O4Op a b c d
  let U4_src : Set F1PhasePt := OOp d a ∩ (f1ContactSymplect (C1.phi d a) (C1.c d a)) ⁻¹' U4
  have hOU4 : IsOpen U4 := hO4_open a b c d
  have hCU4 : f1IsConic U4 := hO4_conic a b c d
  have hU4_O3_abc : U4 ⊆ O3Op a b c := fun _ h => by dsimp only [U4] at h; rw [hO4Op_eq] at h; exact h.1
  have hU4_O3_acd : U4 ⊆ O3Op a c d := fun _ h => by dsimp only [U4] at h; rw [hO4Op_eq] at h; exact h.2.1
  have hU4_O3_abd : U4 ⊆ O3Op a b d := fun _ h => by dsimp only [U4] at h; rw [hO4Op_eq] at h; exact h.2.2.1
  have hU4_map_bcd : Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) U4 (O3Op b c d) := fun _ h => by dsimp only [U4] at h; rw [hO4Op_eq] at h; exact h.2.2.2
  have hU4_Oad : U4 ⊆ OOp a d := fun q hq => by have h := hU4_O3_acd hq; rw [hO3Op_eq] at h; rw [hOOp_eq]; exact ⟨h.1, h.2.2.2⟩
  have hU4_Oab : U4 ⊆ OOp a b := fun q hq => by have h := hU4_O3_abc hq; rw [hO3Op_eq] at h; rw [hOOp_eq]; exact ⟨h.1, h.2.1⟩
  have hOU4s : IsOpen U4_src := (hSym_cont d a).isOpen_inter_preimage (hOOp_open d a) hOU4
  have hCU4s : f1IsConic U4_src := fun z hz lam hlam =>
    ⟨hOOp_conic d a z hz.1 lam hlam, by show f1ContactSymplect (C1.phi d a) (C1.c d a) (z.1, lam • z.2) ∈ U4; rw [h4c1_symplect_conic _ _ hlam]; exact hCU4 _ hz.2 lam hlam⟩
  have hMap_ad : Set.MapsTo (f1ContactSymplect (C1.phi a d) (C1.c a d)) U4 U4_src := fun q hq =>
    ⟨hSym_maps a d (hU4_Oad hq), by show f1ContactSymplect (C1.phi d a) (C1.c d a) (f1ContactSymplect (C1.phi a d) (C1.c a d) q) ∈ U4; rw [hSym_inv a d q (hU4_Oad hq)]; exact hq⟩
  have hMap_da : Set.MapsTo (f1ContactSymplect (C1.phi d a) (C1.c d a)) U4_src U4 := fun _ h => h.2
  have hComp4 : ∀ q ∈ U4,
      f1ContactSymplect (C1.phi c d) (C1.c c d) (f1ContactSymplect (C1.phi b c) (C1.c b c) (f1ContactSymplect (C1.phi a b) (C1.c a b) q)) =
        f1ContactSymplect (C1.phi a d) (C1.c a d) q := fun q hq => by
    rw [hSym_comp3 a b c q (hU4_O3_abc hq), hSym_comp3 a c d q (hU4_O3_acd hq)]
  have hSheaf4 : f1IsSheafLocalOpMap U4_src U4 (fun P => phiOp a b (phiOp b c (phiOp c d P)))
      (f1ContactSymplect (C1.phi a d) (C1.c a d)) := by
    intro Vs Vt hOVs hCVs hVs hOVt hCVt hVt hM
    let V_b : Set F1PhasePt := OOp b a ∩ (f1ContactSymplect (C1.phi b a) (C1.c b a)) ⁻¹' Vt
    let V_c : Set F1PhasePt := OOp c a ∩ (f1ContactSymplect (C1.phi c a) (C1.c c a)) ⁻¹' Vt
    have hOVb : IsOpen V_b := (hSym_cont b a).isOpen_inter_preimage (hOOp_open b a) hOVt
    have hCVb : f1IsConic V_b := fun q hq lam hlam =>
      ⟨hOOp_conic b a q hq.1 lam hlam, by show f1ContactSymplect (C1.phi b a) (C1.c b a) (q.1, lam • q.2) ∈ Vt; rw [h4c1_symplect_conic _ _ hlam]; exact hCVt _ hq.2 lam hlam⟩
    have hOVc : IsOpen V_c := (hSym_cont c a).isOpen_inter_preimage (hOOp_open c a) hOVt
    have hCVc : f1IsConic V_c := fun q hq lam hlam =>
      ⟨hOOp_conic c a q hq.1 lam hlam, by show f1ContactSymplect (C1.phi c a) (C1.c c a) (q.1, lam • q.2) ∈ Vt; rw [h4c1_symplect_conic _ _ hlam]; exact hCVt _ hq.2 lam hlam⟩
    have hM_ab : Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) Vt V_b := fun q hq =>
      ⟨hSym_maps a b (hU4_Oab (hVt hq)), by show f1ContactSymplect (C1.phi b a) (C1.c b a) (f1ContactSymplect (C1.phi a b) (C1.c a b) q) ∈ Vt; rw [hSym_inv a b q (hU4_Oab (hVt hq))]; exact hq⟩
    have hM_bc : Set.MapsTo (f1ContactSymplect (C1.phi b c) (C1.c b c)) V_b V_c := fun q hq => by
      have h1 := hSym_comp3 a b c (f1ContactSymplect (C1.phi b a) (C1.c b a) q) (hU4_O3_abc (hVt hq.2))
      rw [hSym_inv b a q hq.1] at h1
      have hOac : f1ContactSymplect (C1.phi b a) (C1.c b a) q ∈ OOp a c := by
        have h := hU4_O3_abc (hVt hq.2); rw [hO3Op_eq] at h; rw [hOOp_eq]; exact ⟨h.1, h.2.2.2⟩
      exact ⟨by rw [h1]; exact hSym_maps a c hOac, by show f1ContactSymplect (C1.phi c a) (C1.c c a) (f1ContactSymplect (C1.phi b c) (C1.c b c) q) ∈ Vt; rw [h1, hSym_inv a c _ hOac]; exact hq.2⟩
    have hM_cd : Set.MapsTo (f1ContactSymplect (C1.phi c d) (C1.c c d)) V_c Vs := fun q hq => by
      have h1 := hSym_comp3 a c d (f1ContactSymplect (C1.phi c a) (C1.c c a) q) (hU4_O3_acd (hVt hq.2))
      rw [hSym_inv c a q hq.1] at h1; rw [h1]; exact hM hq.2
    have hVb_Obc : V_b ⊆ OOp b c := fun q hq => by
      have h := hO3_maps_bc a b c (hU4_O3_abc (hVt hq.2)); rwa [hSym_inv b a q hq.1] at h
    have hVc_Ocd : V_c ⊆ OOp c d := fun q hq => by
      have h := hO3_maps_bc a c d (hU4_O3_acd (hVt hq.2)); rwa [hSym_inv c a q hq.1] at h
    have hL1 := hPhi_sheaf c d Vs V_c hOVs hCVs (hVs.trans (Set.inter_subset_left.trans (hOOp_sub_U d a))) hOVc hCVc hVc_Ocd hM_cd
    have hL2 := hPhi_sheaf b c V_c V_b hOVc hCVc (hVc_Ocd.trans (hOOp_sub_U c d)) hOVb hCVb hVb_Obc hM_bc
    have hL3 := hPhi_sheaf a b V_b Vt hOVb hCVb (hVb_Obc.trans (hOOp_sub_U b c)) hOVt hCVt (hVt.trans hU4_Oab) hM_ab
    exact h4c1_localOpMap_congr_map (h4c1_localOpMap_comp (h4c1_localOpMap_comp hL1 hL2 hM_bc) hL3 hM_ab) (fun q hq => hComp4 q (hVt hq))
  have hY4_ana : ∀ r : Fin 3, f1ZIsAnalytic 0 U4 (phiOp a b (phiOp b c (phiOp c d (phiOp d a (f1ZCoordY r))))) := fun r =>
    (hSheaf4 U4_src U4 hOU4s hCU4s Subset.rfl hOU4 hCU4 Subset.rfl hMap_ad).2.2.2.2.1 0 _
      ((hPhi_sheaf d a U4 U4_src hOU4 hCU4 (hU4_Oad.trans (hOOp_sub_U a d)) hOU4s hCU4s Set.inter_subset_left hMap_da).2.2.2.2.1 0 _
        (h4c1_f1ZCoordY_analytic hOU4 hCU4 r)).1 |>.1
  obtain ⟨P4f, _, _, hP4_at⟩ := h4as.2 (Fin 0 → ℂ) Set.univ U4_src U4
    (fun _ => f1ContactSymplect (C1.phi a d) (C1.c a d)) (fun _ => f1ContactSymplect (C1.phi d a) (C1.c d a))
    (fun _ => phiOp a d) (fun _ => phiOp d a) (fun _ P => phiOp a b (phiOp b c (phiOp c d P)))
    isOpen_univ hOU4s hCU4s (Set.inter_subset_left.trans fun q hq => by rw [hOOp_eq] at hq; exact hq.1)
    hOU4 hCU4 (fun q hq => by have h := hU4_Oad hq; rw [hOOp_eq] at h; exact h.1)
    (fun _ _ => ⟨(hSym_cont a d).mono hU4_Oad, (hSym_cont d a).mono Set.inter_subset_left,
      fun _ _ _ hc => h4c1_symplect_conic _ _ hc, fun _ _ _ hc => h4c1_symplect_conic _ _ hc,
      hMap_ad, hMap_da, fun q hq => hSym_inv a d q (hU4_Oad hq), fun z hz => hSym_inv d a z hz.1⟩)
    (fun _ _ Vs Vt hOVs hCVs hVs hOVt hCVt hVt hM =>
      hPhi_sheaf a d Vs Vt hOVs hCVs (hVs.trans (Set.inter_subset_left.trans (hOOp_sub_U d a))) hOVt hCVt (hVt.trans hU4_Oad) hM)
    (fun _ _ Vt Vs hOVt hCVt hVt hOVs hCVs hVs hM =>
      hPhi_sheaf d a Vt Vs hOVt hCVt (hVt.trans (hU4_Oad.trans (hOOp_sub_U a d))) hOVs hCVs (hVs.trans Set.inter_subset_left) hM)
    (fun _ _ => hSheaf4)
    (fun _ _ V hOV hCV hV m P hP => by
      let V_s := U4_src ∩ (f1ContactSymplect (C1.phi d a) (C1.c d a)) ⁻¹' V
      have hOVs : IsOpen V_s := ((hSym_cont d a).mono Set.inter_subset_left).isOpen_inter_preimage hOU4s hOV
      have hCVs : f1IsConic V_s := fun z hz lam hlam =>
        ⟨hCU4s z hz.1 lam hlam, by show f1ContactSymplect (C1.phi d a) (C1.c d a) (z.1, lam • z.2) ∈ V; rw [h4c1_symplect_conic _ _ hlam]; exact hCV _ hz.2 lam hlam⟩
      exact hPhi_inv d a V V_s V hOV hCV (hV.trans (hU4_Oad.trans (hOOp_sub_U a d)))
        hOVs hCVs (Set.inter_subset_left.trans Set.inter_subset_left) hOV hCV Subset.rfl (hV.trans hU4_Oad)
        (fun z hz => hz.2) (fun q hq => ⟨hMap_ad (hV hq), by show f1ContactSymplect (C1.phi d a) (C1.c d a) (f1ContactSymplect (C1.phi a d) (C1.c a d) q) ∈ V; rw [hSym_inv a d q (hU4_Oad (hV hq))]; exact hq⟩) m P hP)
    (fun _ _ V hOV hCV hV m P hP => by
      let V_t := U4 ∩ (f1ContactSymplect (C1.phi a d) (C1.c a d)) ⁻¹' V
      have hOVt : IsOpen V_t := ((hSym_cont a d).mono hU4_Oad).isOpen_inter_preimage hOU4 hOV
      have hCVt : f1IsConic V_t := fun q hq lam hlam =>
        ⟨hCU4 q hq.1 lam hlam, by show f1ContactSymplect (C1.phi a d) (C1.c a d) (q.1, lam • q.2) ∈ V; rw [h4c1_symplect_conic _ _ hlam]; exact hCV _ hq.2 lam hlam⟩
      exact hPhi_inv a d V V_t V hOV hCV (hV.trans (Set.inter_subset_left.trans (hOOp_sub_U d a)))
        hOVt hCVt (Set.inter_subset_left.trans hU4_Oad) hOV hCV Subset.rfl (hV.trans Set.inter_subset_left)
        (fun q hq => hq.2) (fun z hz => ⟨hMap_da (hV hz), by show f1ContactSymplect (C1.phi a d) (C1.c a d) (f1ContactSymplect (C1.phi d a) (C1.c d a) z) ∈ V; rw [hSym_inv d a z (hV hz).1]; exact hz⟩) m P hP)
    (fun r => hFam_const0 (hY4_ana r))
  have hUniq4 := (hP4_at 0 trivial).2.2.2.2
  -- Show BOTH P1 := COp a b c ∘ COp a c d AND P2 := phiOp a b (COp b c d) ∘ COp a b d satisfy uniqueness!
  let C_abc := COp a b c; let C_acd := COp a c d; let C_bcd := COp b c d; let C_abd := COp a b d
  let P1 := f1ZProd 0 0 C_abc C_acd
  let P2 := f1ZProd 0 0 (phiOp a b C_bcd) C_abd
  have hCabc4 := h4c1_f1ZIsAnalytic_mono hOU4 hCU4 hU4_O3_abc (hCOp_all a b c).1
  have hCacd4 := h4c1_f1ZIsAnalytic_mono hOU4 hCU4 hU4_O3_acd (hCOp_all a c d).1
  have hCabd4 := h4c1_f1ZIsAnalytic_mono hOU4 hCU4 hU4_O3_abd (hCOp_all a b d).1
  have hL_ab4 := hPhi_sheaf a b (O3Op b c d) U4 (hO3_open b c d) (hO3_conic b c d)
    (fun q hq => by rw [hO3Op_eq] at hq; rw [hUOp_eq]; exact ⟨hq.1, (hAt.2.1 b c).2 hq.2.1⟩) hOU4 hCU4 hU4_Oab hU4_map_bcd
  have hPhiCbcd4 : f1ZIsAnalytic 0 U4 (phiOp a b C_bcd) := (hL_ab4.2.2.2.2.1 0 C_bcd (hCOp_all b c d).1).1
  have hPhiCbcd_F : f1FirstUnitClass U4 (phiOp a b C_bcd) :=
    ⟨hPhiCbcd4.1, fun q hq => by
      have h1 := (hL_ab4.2.2.2.2.1 0 C_bcd (hCOp_all b c d).1).2 q hq
      exact h1.trans ((hCOp_all b c d).2.1.2 _ (hU4_map_bcd hq))⟩
  have hPhiCbcd_U : f1ZEqOn U4 (f1ZProd 0 0 (f1ZAdjoint 0 (phiOp a b C_bcd)) (phiOp a b C_bcd)) f1ZOne := fun k q hq =>
    ((h4c1_f1ZProd_congr hOU4 (fun d' q' hq' => (hL_ab4.2.2.2.2.2.2 0 C_bcd (hCOp_all b c d).1 d' q' hq').symm) (fun _ _ _ => rfl) k q hq).trans
      ((hL_ab4.2.2.2.2.2.1 0 0 _ _ (h4c1_f1ZAdjoint_analytic hF1 (hCOp_all b c d).1) (hCOp_all b c d).1 k q hq).symm.trans
        (hL_ab4.1 _ _ (hCOp_all b c d).2.2.1 k q hq))).trans (hL_ab4.2.1 k q hq)
  have hP1_p := h4c1_f1ZProd_firstUnit_unitary hF1 hCabc4 hCacd4
    ⟨fun k hk q hq => (hCOp_all a b c).2.1.1 k hk q (hU4_O3_abc hq), fun q hq => (hCOp_all a b c).2.1.2 q (hU4_O3_abc hq)⟩
    ⟨fun k hk q hq => (hCOp_all a c d).2.1.1 k hk q (hU4_O3_acd hq), fun q hq => (hCOp_all a c d).2.1.2 q (hU4_O3_acd hq)⟩
    (fun k q hq => (hCOp_all a b c).2.2.1 k q (hU4_O3_abc hq))
    (fun k q hq => (hCOp_all a c d).2.2.1 k q (hU4_O3_acd hq))
  have hP2_p := h4c1_f1ZProd_firstUnit_unitary hF1 hPhiCbcd4 hCabd4 hPhiCbcd_F
    ⟨fun k hk q hq => (hCOp_all a b d).2.1.1 k hk q (hU4_O3_abd hq), fun q hq => (hCOp_all a b d).2.1.2 q (hU4_O3_abd hq)⟩
    hPhiCbcd_U (fun k q hq => (hCOp_all a b d).2.2.1 k q (hU4_O3_abd hq))
  have hAd_comp : ∀ (A B X : F1ZSym), f1ZIsAnalytic 0 U4 A → f1ZIsAnalytic 0 U4 B → f1ZIsAnalytic 0 U4 X →
      f1ZEqOn U4
        (f1ZProd 0 0 (f1ZProd 0 0 A (f1ZProd 0 0 (f1ZProd 0 0 B X) (f1ZAdjoint 0 B))) (f1ZAdjoint 0 A))
        (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 A B) X) (f1ZAdjoint 0 (f1ZProd 0 0 A B))) := by
    intro A B X hA hB hX
    have hAdjA := h4c1_f1ZAdjoint_analytic hF1 hA
    have hAdjB := h4c1_f1ZAdjoint_analytic hF1 hB
    have hAB := h4c1_f1ZProd_analytic hF1 hA hB
    have hBX := h4c1_f1ZProd_analytic hF1 hB hX
    have hBXB := h4c1_f1ZProd_analytic hF1 hBX hAdjB
    have hAss1 := (h4c1_f1ZProd_assoc_unit hF1 hA hBX hAdjB).2.2
    have hAss2 := (h4c1_f1ZProd_assoc_unit hF1 hA hB hX).2.2
    have hAss3 := (h4c1_f1ZProd_assoc_unit hF1 (h4c1_f1ZProd_analytic hF1 hAB hX) hAdjB hAdjA).2.2
    intro k q hq
    have hs1 := h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := f1ZAdjoint 0 A) (Q2 := f1ZAdjoint 0 A) hOU4 (fun k' z hz => (hAss1 k' z hz).symm) (fun _ _ _ => rfl) k q hq
    have hs2 := h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := f1ZAdjoint 0 A) (Q2 := f1ZAdjoint 0 A) hOU4 (h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := f1ZAdjoint 0 B) (Q2 := f1ZAdjoint 0 B) hOU4 (fun k' z hz => (hAss2 k' z hz).symm) (fun _ _ _ => rfl)) (fun _ _ _ => rfl) k q hq
    have hs3 := hAss3 k q hq
    have hs4 := h4c1_f1ZProd_congr (m := 0) (n := 0) (P1 := f1ZProd 0 0 (f1ZProd 0 0 A B) X) (P2 := f1ZProd 0 0 (f1ZProd 0 0 A B) X) hOU4 (fun _ _ _ => rfl) (fun k' z hz => (h4c1_f1ZAdjoint_prod hF1 hA hB k' z hz).symm) k q hq
    exact ((hs1.trans hs2).trans hs3).trans hs4
  have hP1_eq := hUniq4 P1 hP1_p.1 hP1_p.2.1 hP1_p.2.2 fun r => by
    let A := phiOp d a (f1ZCoordY r)
    have hY := h4c1_f1ZCoordY_analytic hOU4 hCU4 r
    have hA : f1ZIsAnalytic 0 U4_src A :=
      (hPhi_sheaf d a U4 U4_src hOU4 hCU4 (hU4_Oad.trans (hOOp_sub_U a d)) hOU4s hCU4s Set.inter_subset_left hMap_da).2.2.2.2.1 0 _ hY |>.1
    have hAd_A : f1ZEqOn U4 (phiOp a d A) (f1ZCoordY r) :=
      hPhi_inv d a U4 U4_src U4 hOU4 hCU4 (hU4_Oad.trans (hOOp_sub_U a d))
        hOU4s hCU4s Set.inter_subset_left hOU4 hCU4 Subset.rfl hU4_Oad hMap_da hMap_ad 0 _ hY
    let V_c := OOp c a ∩ (f1ContactSymplect (C1.phi c a) (C1.c c a)) ⁻¹' U4
    have hOVc : IsOpen V_c := (hSym_cont c a).isOpen_inter_preimage (hOOp_open c a) hOU4
    have hCVc : f1IsConic V_c := fun z hz lam hlam =>
      ⟨hOOp_conic c a z hz.1 lam hlam, by show f1ContactSymplect (C1.phi c a) (C1.c c a) (z.1, lam • z.2) ∈ U4; rw [h4c1_symplect_conic _ _ hlam]; exact hCU4 _ hz.2 lam hlam⟩
    have hMap_cd : Set.MapsTo (f1ContactSymplect (C1.phi c d) (C1.c c d)) V_c U4_src := fun z hz => by
      have h1 := hSym_comp3 a c d (f1ContactSymplect (C1.phi c a) (C1.c c a) z) (hU4_O3_acd hz.2)
      rw [hSym_inv c a z hz.1] at h1; rw [h1]; exact hMap_ad hz.2
    have hVc_Ocd : V_c ⊆ OOp c d := fun z hz => by
      have h := hO3_maps_bc a c d (hU4_O3_acd hz.2); rwa [hSym_inv c a z hz.1] at h
    have hA_cd : f1ZIsAnalytic 0 V_c (phiOp c d A) :=
      (hPhi_sheaf c d U4_src V_c hOU4s hCU4s (Set.inter_subset_left.trans (hOOp_sub_U d a)) hOVc hCVc hVc_Ocd hMap_cd).2.2.2.2.1 0 A hA |>.1
    have hMap_ac : Set.MapsTo (f1ContactSymplect (C1.phi a c) (C1.c a c)) U4 V_c := fun q hq =>
      have hOac : q ∈ OOp a c := by have h := hU4_O3_abc hq; rw [hO3Op_eq] at h; rw [hOOp_eq]; exact ⟨h.1, h.2.2.2⟩
      ⟨hSym_maps a c hOac, by show f1ContactSymplect (C1.phi c a) (C1.c c a) (f1ContactSymplect (C1.phi a c) (C1.c a c) q) ∈ U4; rw [hSym_inv a c q hOac]; exact hq⟩
    have hS1 := (hCOp_all a b c).2.2.2.2 V_c U4 hOVc hCVc (hVc_Ocd.trans (hOOp_sub_U c d)) hOU4 hCU4 hU4_O3_abc hMap_ac 0 _ hA_cd
    have hS2 := (hCOp_all a c d).2.2.2.2 U4_src U4 hOU4s hCU4s (Set.inter_subset_left.trans (hOOp_sub_U d a)) hOU4 hCU4 hU4_O3_acd hMap_ad 0 A hA
    have hS3 := hAd_comp C_abc C_acd (f1ZCoordY r) hCabc4 hCacd4 hY
    intro k q hq
    exact ((hS1 k q hq).trans
      (h4c1_f1ZProd_congr hOU4 (h4c1_f1ZProd_congr hOU4 (fun _ _ _ => rfl)
        (fun k' z hz => (hS2 k' z hz).trans (h4c1_f1ZProd_congr hOU4 (h4c1_f1ZProd_congr hOU4 (fun _ _ _ => rfl) hAd_A) (fun _ _ _ => rfl) k' z hz)))
        (fun _ _ _ => rfl) k q hq)).trans (hS3 k q hq)
  have hP2_eq := hUniq4 P2 hP2_p.1 hP2_p.2.1 hP2_p.2.2 fun r => by
    let A := phiOp d a (f1ZCoordY r)
    have hY := h4c1_f1ZCoordY_analytic hOU4 hCU4 r
    have hA : f1ZIsAnalytic 0 U4_src A :=
      (hPhi_sheaf d a U4 U4_src hOU4 hCU4 (hU4_Oad.trans (hOOp_sub_U a d)) hOU4s hCU4s Set.inter_subset_left hMap_da).2.2.2.2.1 0 _ hY |>.1
    have hAd_A : f1ZEqOn U4 (phiOp a d A) (f1ZCoordY r) :=
      hPhi_inv d a U4 U4_src U4 hOU4 hCU4 (hU4_Oad.trans (hOOp_sub_U a d))
        hOU4s hCU4s Set.inter_subset_left hOU4 hCU4 Subset.rfl hU4_Oad hMap_da hMap_ad 0 _ hY
    let V_b := OOp b a ∩ (f1ContactSymplect (C1.phi b a) (C1.c b a)) ⁻¹' U4
    have hOVb : IsOpen V_b := (hSym_cont b a).isOpen_inter_preimage (hOOp_open b a) hOU4
    have hCVb : f1IsConic V_b := fun z hz lam hlam =>
      ⟨hOOp_conic b a z hz.1 lam hlam, by show f1ContactSymplect (C1.phi b a) (C1.c b a) (z.1, lam • z.2) ∈ U4; rw [h4c1_symplect_conic _ _ hlam]; exact hCU4 _ hz.2 lam hlam⟩
    have hVb_O3 : V_b ⊆ O3Op b c d := fun z hz => by
      have h := hU4_map_bcd hz.2; rwa [hSym_inv b a z hz.1] at h
    have hMap_bd : Set.MapsTo (f1ContactSymplect (C1.phi b d) (C1.c b d)) V_b U4_src := fun z hz => by
      have h1 := hSym_comp3 a b d (f1ContactSymplect (C1.phi b a) (C1.c b a) z) (hU4_O3_abd hz.2)
      rw [hSym_inv b a z hz.1] at h1; rw [h1]; exact hMap_ad hz.2
    have hMap_ab : Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) U4 V_b := fun q hq =>
      ⟨hSym_maps a b (hU4_Oab hq), by show f1ContactSymplect (C1.phi b a) (C1.c b a) (f1ContactSymplect (C1.phi a b) (C1.c a b) q) ∈ U4; rw [hSym_inv a b q (hU4_Oab hq)]; exact hq⟩
    have hL_ab_vb := hPhi_sheaf a b V_b U4 hOVb hCVb (hVb_O3.trans fun z hz => by rw [hO3Op_eq] at hz; rw [hUOp_eq]; exact ⟨hz.1, (hAt.2.1 b c).2 hz.2.1⟩)
      hOU4 hCU4 hU4_Oab hMap_ab
    have hS1_vb := (hCOp_all b c d).2.2.2.2 U4_src V_b hOU4s hCU4s (Set.inter_subset_left.trans (hOOp_sub_U d a)) hOVb hCVb hVb_O3 hMap_bd 0 A hA
    have hPhi_bd_A : f1ZIsAnalytic 0 V_b (phiOp b d A) :=
      (hPhi_sheaf b d U4_src V_b hOU4s hCU4s (Set.inter_subset_left.trans (hOOp_sub_U d a)) hOVb hCVb
        (hVb_O3.trans fun z hz => by rw [hO3Op_eq] at hz; rw [hOOp_eq]; exact ⟨hz.1, hz.2.2.2⟩) hMap_bd).2.2.2.2.1 0 A hA |>.1
    have hCbcd_vb := h4c1_f1ZIsAnalytic_mono hOVb hCVb hVb_O3 (hCOp_all b c d).1
    have hS1 : f1ZEqOn U4 (phiOp a b (phiOp b c (phiOp c d A)))
        (f1ZProd 0 0 (f1ZProd 0 0 (phiOp a b C_bcd) (phiOp a b (phiOp b d A))) (f1ZAdjoint 0 (phiOp a b C_bcd))) := fun k q hq =>
      (((hL_ab_vb.1 _ _ hS1_vb k q hq).trans
        (hL_ab_vb.2.2.2.2.2.1 0 0 _ _ (h4c1_f1ZProd_analytic hF1 hCbcd_vb hPhi_bd_A) (h4c1_f1ZAdjoint_analytic hF1 hCbcd_vb) k q hq)).trans
        (h4c1_f1ZProd_congr hOU4 (hL_ab_vb.2.2.2.2.2.1 0 0 _ _ hCbcd_vb hPhi_bd_A) (hL_ab_vb.2.2.2.2.2.2 0 _ hCbcd_vb) k q hq))
    have hS2 := (hCOp_all a b d).2.2.2.2 U4_src U4 hOU4s hCU4s (Set.inter_subset_left.trans (hOOp_sub_U d a)) hOU4 hCU4 hU4_O3_abd hMap_ad 0 A hA
    have hS3 := hAd_comp (phiOp a b C_bcd) C_abd (f1ZCoordY r) hPhiCbcd4 hCabd4 hY
    intro k q hq
    exact ((hS1 k q hq).trans
      (h4c1_f1ZProd_congr hOU4 (h4c1_f1ZProd_congr hOU4 (fun _ _ _ => rfl)
        (fun k' z hz => (hS2 k' z hz).trans (h4c1_f1ZProd_congr hOU4 (h4c1_f1ZProd_congr hOU4 (fun _ _ _ => rfl) hAd_A) (fun _ _ _ => rfl) k' z hz)))
        (fun _ _ _ => rfl) k q hq)).trans (hS3 k q hq)
  intro k q hq; exact (hP1_eq k q hq).trans (hP2_eq k q hq).symm

theorem S_h_4c1_direct_rooted_quantizer_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (h2cf : T_h_2_contact_factor_v1)
    (h4as : T_h_4a_sheaf_contact_quant_v1)
    (h4b1 : T_h_4b1_darboux_refinement_v2)
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (h4c1a : T_h_4c1a_cal_restrict_and_comp_v1)
    (h4c1c : T_h_4c1c_tau_gluing_v1)
    (hGerm : T_h_1_generated_root_germ_coordinate_v1)
    (hRoot : T_h_1_generated_fixed_slit_root_atlas_v1) :
    T_h_4c1_direct_rooted_quantizer_v1 := by
  intro Lam ι C hC
  -- Step 1: Initial finite Darboux cover + sky framing via T_h_4b1 Part (3a)
  obtain ⟨n0, C_d, h_to_d, h_from_d, modPatch0, skyFrame0, W_sky0,
    hC_d, hDarb_d, hMark_d, hSquare_d, htod_b, hfromd_b, hCmp_tod, hCmp_fromd, hGerm_Cd, hGerm_dC,
    hWsky0_nhds, hWsky0_is, hCov_d, hSkyF_ana, hSkyF_tr⟩ := h4b1.2.2.1 Lam ι C hC
  have : Nonempty (Fin n0) := by
    obtain ⟨a, _⟩ := hCov_d 0 (mem_of_mem_nhds hWsky0_nhds) false false (0, 0); exact ⟨a⟩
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
  obtain ⟨C0, h_to_0, h_from_0, W_cov0, hC0, hDarb0_imp, hU0_eq', hO0_eq, hphi0_eq, halpha0_eq, hc0_eq, _, htau0_eq,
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
  -- Step 3A & 3B: Pairwise quantization + moving sky straightening at all (i, y0) on C0.Q 0
  have hPair_ex := fun (i j : Fin n0) (y0 : P9Pt) (hy0 : y0 ∈ C0.O i j) =>
    h4c1_part1_pair_quant h2cf h4as hC0 hDarb0 i j y0 hy0
  choose ρ_fwd_f ρ_rev_f k_pair kInv_pair hPair_prop using hPair_ex
  obtain ⟨W_sky_st, hWst_nhds, _, hB1_2⟩ := h4b1.2.1 Lam (Fin n0) C0 hC0 hDarb0
  have hSt_ex := fun (i : Fin n0) (q_i : ℂ × ℂ) (hIn : AtlasInChart C0.O (C0.Q 0 (modPatch0 i).1 (modPatch0 i).2 q_i) i) =>
    h4c1_part1_straight h2cf h4as hC0 hDarb0 (mem_of_mem_nhds hWst_nhds) hB1_2 (modPatch0 i) i q_i hIn
  choose Ω_st_f V_st_f rZ_st_f rTh_st_f ρ_st_f φ_st_f φInv_st_f straight_f straightInv_f hSt_prop using hSt_ex
  -- Define ρ_req i y0 > 0 as finite min over ρ_st AND all j with y0 ∈ C0.O i j of min(ρ_fwd(i, y0, j), ρ_rev(j, C0.phi i j y0, i))!
  let ρ_pair_j : Fin n0 → P9Pt → Fin n0 → ℝ := fun i y j =>
    if h : y ∈ C0.O i j then
      min (ρ_fwd_f i j y h) (ρ_rev_f j i (C0.phi i j y) (hAt0.2.2.2.2.1 i j h))
    else 1
  let ρ_st_y : Fin n0 → P9Pt → ℝ := fun i y =>
    if h : ∃ q_i : ℂ × ℂ, AtlasInChart C0.O (C0.Q 0 (modPatch0 i).1 (modPatch0 i).2 q_i) i ∧
        atlasCoord C0.phi (C0.Q 0 (modPatch0 i).1 (modPatch0 i).2 q_i) i = y then
      ρ_st_f i h.choose h.choose_spec.1
    else 1
  let ρ_req : Fin n0 → P9Pt → ℝ := fun i y =>
    min (ρ_st_y i y) ((Finset.univ : Finset (Fin n0)).inf' Finset.univ_nonempty (ρ_pair_j i y))
  have hρ_pos : ∀ (i : Fin n0) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) i → 0 < ρ_req i (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i) := by
    intro i ab1 ab2 z hi
    refine lt_min ?_ ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => ?_)
    · dsimp only [ρ_st_y]; split_ifs with h
      · exact (hSt_prop i h.choose h.choose_spec.1).2.2.2.2.2.2.2.1
      · exact zero_lt_one
    · dsimp only [ρ_pair_j]; split_ifs with h
      · exact lt_min (hPair_prop i j _ h).1 (hPair_prop j i _ (hAt0.2.2.2.2.1 i j h)).2.1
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
    have hle : ρ_req (ref a) (y_s a) ≤ ρ_st_f (ref a) (q_st a) (hq_st_in a) := by
      have hmin := min_le_left (ρ_st_y (ref a) (y_s a)) ((Finset.univ : Finset (Fin n0)).inf' Finset.univ_nonempty (ρ_pair_j (ref a) (y_s a)))
      have hEq_y : ρ_st_y (ref a) (y_s a) = ρ_st_f (ref a) (q_st a) (hq_st_in a) := by
        dsimp only [ρ_st_y]; rw [dite_eq_left (hSt_wit a)]
      rwa [← hEq_y]
    exact Metric.ball_subset_ball hle h1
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
  -- Step 5: Construct UOp, OOp, O3Op, O4Op, phiOp (literal two-sided inverses!), COp, u1Torsor, modAct, tauMod, skyFrame, rootTrans!
  let UOp : Fin n1 → Set F1PhasePt := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.U a}
  let OOp : Fin n1 → Fin n1 → Set F1PhasePt := fun a b => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.O a b}
  let O3Op : Fin n1 → Fin n1 → Fin n1 → Set F1PhasePt := fun a b c =>
    {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.O a b ∧ C1.phi a b (f1PhaseToContact q) ∈ C1.O b c ∧ f1PhaseToContact q ∈ C1.O a c}
  let O4Op : Fin n1 → Fin n1 → Fin n1 → Fin n1 → Set F1PhasePt := fun a b c d =>
    {q ∈ O3Op a b c | q ∈ O3Op a c d ∧ q ∈ O3Op a b d ∧ f1ContactSymplect (C1.phi a b) (C1.c a b) q ∈ O3Op b c d}
  -- Pairwise phiOp a b using smaller index so phiOp a b and phiOp b a are LITERAL two-sided inverses!
  have hStar_ov : ∀ a b : Fin n1, ∀ hne : (C1.O a b).Nonempty,
      y_s a ∈ C0.O (ref a) (ref b) ∧
      C0.phi (ref a) (ref b) (y_s a) = atlasCoord C0.phi (C0.Q 0 (ab1_s a) (ab2_s a) (z_s a)) (ref b) ∧
      C1.U a ⊆ Metric.ball (y_s a) (ρ_fwd_f (ref a) (ref b) (y_s a) (h4c1_atlas_in_overlap hAt0 (hStar_self a).1 (hStar_a a b hne).1).1) ∧
      C1.U b ⊆ Metric.ball (C0.phi (ref a) (ref b) (y_s a))
        (ρ_rev_f (ref a) (ref b) (y_s a) (h4c1_atlas_in_overlap hAt0 (hStar_self a).1 (hStar_a a b hne).1).1) := by
    intro a b hne
    have hSb := hStar_a a b hne
    have hOv := h4c1_atlas_in_overlap hAt0 (hStar_self a).1 hSb.1
    refine ⟨hOv.1, hOv.2, ?_, ?_⟩
    · intro y hy; rw [(hBall1 a).2.1] at hy
      have h1 := (hStar_self a).2 (Metric.ball_subset_closedBall hy)
      have hle : ρ_req (ref a) (y_s a) ≤ ρ_fwd_f (ref a) (ref b) (y_s a) hOv.1 :=
        (min_le_right _ _).trans ((Finset.inf'_le (ρ_pair_j (ref a) (y_s a)) (Finset.mem_univ (ref b))).trans
          (by dsimp only [ρ_pair_j]; rw [dite_eq_left hOv.1]; exact min_le_left _ _))
      exact Metric.ball_subset_ball hle h1
    · intro y hy; rw [(hBall1 b).2.1] at hy
      have h1 := hSb.2 (Metric.ball_subset_closedBall hy)
      rw [← hOv.2] at h1
      have hOv_ba : C0.phi (ref a) (ref b) (y_s a) ∈ C0.O (ref b) (ref a) := hAt0.2.2.2.2.1 (ref a) (ref b) hOv.1
      have hle : ρ_req (ref b) (C0.phi (ref a) (ref b) (y_s a)) ≤ ρ_rev_f (ref a) (ref b) (y_s a) hOv.1 := by
        have h2 : ρ_req (ref b) (C0.phi (ref a) (ref b) (y_s a)) ≤ ρ_pair_j (ref b) (C0.phi (ref a) (ref b) (y_s a)) (ref a) :=
          (min_le_right _ _).trans (Finset.inf'_le (ρ_pair_j (ref b) (C0.phi (ref a) (ref b) (y_s a))) (Finset.mem_univ (ref a)))
        dsimp only [ρ_pair_j] at h2; rw [dite_eq_left hOv_ba] at h2
        have hinv : C0.phi (ref b) (ref a) (C0.phi (ref a) (ref b) (y_s a)) = y_s a := hAt0.2.2.2.2.2.1 (ref a) (ref b) _ hOv.1
        have h2' := h2.trans (min_le_right _ _)
        simpa only [hinv] using h2'
      exact Metric.ball_subset_ball hle h1
  have hNe_symm : ∀ a b : Fin n1, (C1.O a b).Nonempty ↔ (C1.O b a).Nonempty := fun a b =>
    ⟨fun ⟨y, hy⟩ => ⟨C1.phi a b y, hAt1.2.2.2.2.1 a b hy⟩, fun ⟨y, hy⟩ => ⟨C1.phi b a y, hAt1.2.2.2.2.1 b a hy⟩⟩
  let phiOp : Fin n1 → Fin n1 → F1ZSym → F1ZSym := fun a b =>
    if hEq : a = b then id
    else if hLt : a < b then
      if hne : (C1.O a b).Nonempty then
        k_pair (ref a) (ref b) (y_s a) (hStar_ov a b hne).1
      else fun _ => f1ZZero
    else
      if hne : (C1.O b a).Nonempty then
        kInv_pair (ref b) (ref a) (y_s b) (hStar_ov b a hne).1
      else fun _ => f1ZZero
  have hPhi_id : ∀ a P, phiOp a a P = P := fun a P => by simp [phiOp]
  have hSym_C1_C0 : ∀ a b, ∀ q ∈ OOp a b,
      f1ContactSymplect (C1.phi a b) (C1.c a b) q = f1ContactSymplect (C0.phi (ref a) (ref b)) (C0.c (ref a) (ref b)) q := fun a b q hq => by
    have hR := hRef1.2.2.1 a b (f1PhaseToContact q) hq.2
    dsimp only [f1ContactSymplect]; rw [hR.1, hR.2.1]
  have hPhi_sheaf : ∀ a b, f1IsSheafLocalOpMap (UOp b) (OOp a b) (phiOp a b)
      (f1ContactSymplect (C1.phi a b) (C1.c a b)) := by
    intro a b Vs Vt hOVs hCVs hVs hOVt hCVt hVt hMap
    by_cases hEq : a = b
    · subst hEq
      have hId_map : ∀ q ∈ Vt, f1ContactSymplect (C1.phi a a) (C1.c a a) q = q := fun q hq => by
        have hqO := hVt hq
        have hyU : f1PhaseToContact q ∈ C1.U a := (hAt1.2.1 a a).2 hqO.2
        dsimp only [f1ContactSymplect]
        rw [(hAt1.2.2.1 a).2 _ hyU, hCon1.1.2.1 a _ hyU, inv_one, one_mul]
        exact Prod.ext (by ext m; fin_cases m <;> rfl)
          (by ext m; fin_cases m <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hqO.1])
      have hVt_sub_Vs : Vt ⊆ Vs := fun q hq => by rw [← hId_map q hq]; exact hMap hq
      dsimp only [phiOp]; rw [dite_eq_left rfl]
      exact ⟨fun P Q hPQ d q hq => hPQ d q (hVt_sub_Vs hq), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, fun m P hP => ⟨h4c1_f1ZIsAnalytic_mono hOVt hCVt hVt_sub_Vs hP,
          fun q hq => by dsimp only; rw [hId_map q hq]; rfl⟩,
        fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    · by_cases hLt : a < b
      · by_cases hne : (C1.O a b).Nonempty
        · have hP := hPair_prop (ref a) (ref b) (y_s a) (hStar_ov a b hne).1
          have hOv_s := hStar_ov a b hne
          have hVs_rev : Vs ⊆ {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball (C0.phi (ref a) (ref b) (y_s a)) (ρ_rev_f (ref a) (ref b) (y_s a) hOv_s.1)} :=
            fun q hq => ⟨(hVs hq).1, hOv_s.2.2.2 (hVs hq).2⟩
          have hVt_fwd : Vt ⊆ {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball (y_s a) (ρ_fwd_f (ref a) (ref b) (y_s a) hOv_s.1)} :=
            fun q hq => ⟨(hVt hq).1, hOv_s.2.2.1 ((hAt1.2.1 a b).2 (hVt hq).2)⟩
          have hM0 : Set.MapsTo (f1ContactSymplect (C0.phi (ref a) (ref b)) (C0.c (ref a) (ref b))) Vt Vs :=
            fun q hq => by rw [← hSym_C1_C0 a b q (hVt hq)]; exact hMap hq
          have hLoc := hP.2.2.2.2.1 Vs Vt hOVs hCVs hVs_rev hOVt hCVt hVt_fwd hM0
          dsimp only [phiOp]; rw [dite_eq_right hEq, dite_eq_left hLt, dite_eq_left hne]
          exact h4c1_localOpMap_congr_map hLoc (fun q hq => (hSym_C1_C0 a b q (hVt hq)).symm)
        · have hVt_empty : Vt = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq => hne ⟨f1PhaseToContact q, (hVt hq).2⟩
          subst hVt_empty
          exact ⟨fun _ _ _ _ _ h => False.elim h, fun _ _ h => False.elim h, fun _ _ _ _ h => False.elim h,
            fun _ _ _ _ h => False.elim h, fun m P _ => ⟨⟨fun _ _ _ h => False.elim h, isOpen_empty, fun _ h => False.elim h,
              fun _ => ⟨analyticOnNhd_empty, fun _ h => False.elim h⟩, fun K _ hK => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ hq => False.elim (hK hq)⟩⟩,
              fun _ h => False.elim h⟩, fun _ _ _ _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ h => False.elim h⟩
      · by_cases hne : (C1.O b a).Nonempty
        · have hP := hPair_prop (ref b) (ref a) (y_s b) (hStar_ov b a hne).1
          have hOv_s := hStar_ov b a hne
          have hVs_fwd : Vs ⊆ {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball (y_s b) (ρ_fwd_f (ref b) (ref a) (y_s b) hOv_s.1)} :=
            fun q hq => ⟨(hVs hq).1, hOv_s.2.2.1 (hVs hq).2⟩
          have hVt_rev : Vt ⊆ {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball (C0.phi (ref b) (ref a) (y_s b)) (ρ_rev_f (ref b) (ref a) (y_s b) hOv_s.1)} :=
            fun q hq => ⟨(hVt hq).1, hOv_s.2.2.2 ((hAt1.2.1 a b).2 (hVt hq).2)⟩
          have hM0 : Set.MapsTo (f1ContactSymplect (C0.phi (ref a) (ref b)) (C0.c (ref a) (ref b))) Vt Vs :=
            fun q hq => by rw [← hSym_C1_C0 a b q (hVt hq)]; exact hMap hq
          have hLoc := hP.2.2.2.2.2.1 Vs Vt hOVs hCVs hVs_fwd hOVt hCVt hVt_rev hM0
          dsimp only [phiOp]; rw [dite_eq_right hEq, dite_eq_right hLt, dite_eq_left hne]
          exact h4c1_localOpMap_congr_map hLoc (fun q hq => (hSym_C1_C0 a b q (hVt hq)).symm)
        · have hVt_empty : Vt = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq => hne ((hNe_symm a b).mp ⟨f1PhaseToContact q, (hVt hq).2⟩)
          subst hVt_empty
          exact ⟨fun _ _ _ _ _ h => False.elim h, fun _ _ h => False.elim h, fun _ _ _ _ h => False.elim h,
            fun _ _ _ _ h => False.elim h, fun m P _ => ⟨⟨fun _ _ _ h => False.elim h, isOpen_empty, fun _ h => False.elim h,
              fun _ => ⟨analyticOnNhd_empty, fun _ h => False.elim h⟩, fun K _ hK => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ hq => False.elim (hK hq)⟩⟩,
              fun _ h => False.elim h⟩, fun _ _ _ _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ h => False.elim h⟩
  have hPhi_inv : ∀ a b V_s V_t V_r,
      IsOpen V_s → f1IsConic V_s → V_s ⊆ UOp b →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ OOp a b →
      IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s → V_r ⊆ OOp b a →
      Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) V_t V_s →
      Set.MapsTo (f1ContactSymplect (C1.phi b a) (C1.c b a)) V_r V_t →
      ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (phiOp b a (phiOp a b P)) P := by
    intro a b Vs Vt Vr hOVs hCVs hVs hOVt hCVt hVt hOVr hCVr hVr hVrO hM1 hM2 m P hP
    by_cases hEq : a = b
    · subst hEq; simp only [hPhi_id]; exact fun _ _ _ => rfl
    · by_cases hLt : a < b
      · by_cases hne : (C1.O a b).Nonempty
        · have hP_p := hPair_prop (ref a) (ref b) (y_s a) (hStar_ov a b hne).1
          have hOv_s := hStar_ov a b hne
          have hNotLt : ¬ b < a := not_lt_of_gt hLt
          dsimp only [phiOp]; rw [dite_eq_right (Ne.symm hEq), dite_eq_right hNotLt, dite_eq_left hne, dite_eq_right hEq, dite_eq_left hLt, dite_eq_left hne]
          exact hP_p.2.2.2.2.2.2.1 Vs Vt Vr hOVs hCVs (fun q hq => ⟨(hVs hq).1, hOv_s.2.2.2 (hVs hq).2⟩)
            hOVt hCVt (fun q hq => ⟨(hVt hq).1, hOv_s.2.2.1 ((hAt1.2.1 a b).2 (hVt hq).2)⟩)
            hOVr hCVr hVr (fun q hq => by rw [← hSym_C1_C0 a b q (hVt hq)]; exact hM1 hq)
            (fun q hq => by rw [← hSym_C1_C0 b a q (hVrO hq)]; exact hM2 hq) m P hP
        · intro d q hq; exact absurd ((hNe_symm a b).mpr ⟨f1PhaseToContact q, (hVrO hq).2⟩) hne
      · by_cases hne : (C1.O b a).Nonempty
        · have hP_p := hPair_prop (ref b) (ref a) (y_s b) (hStar_ov b a hne).1
          have hOv_s := hStar_ov b a hne
          have hLt_ba : b < a := lt_of_le_of_ne (le_of_not_gt hLt) (Ne.symm hEq)
          dsimp only [phiOp]; rw [dite_eq_right (Ne.symm hEq), dite_eq_left hLt_ba, dite_eq_left hne, dite_eq_right hEq, dite_eq_right hLt, dite_eq_left hne]
          exact hP_p.2.2.2.2.2.2.2 Vs Vt Vr hOVs hCVs (fun q hq => ⟨(hVs hq).1, hOv_s.2.2.1 (hVs hq).2⟩)
            hOVt hCVt (fun q hq => ⟨(hVt hq).1, hOv_s.2.2.2 ((hAt1.2.1 a b).2 (hVt hq).2)⟩)
            hOVr hCVr hVr (fun q hq => by rw [← hSym_C1_C0 a b q (hVt hq)]; exact hM1 hq)
            (fun q hq => by rw [← hSym_C1_C0 b a q (hVrO hq)]; exact hM2 hq) m P hP
        · intro d q hq; exact absurd ⟨f1PhaseToContact q, (hVrO hq).2⟩ hne
  -- Glue COp a b c and prove quadruple algebroid cocycle via h4c1_part1_glue_COp!
  obtain ⟨COp, hCOp_ana, hCOp_conj, hCOp_quad⟩ :=
    h4c1_part1_glue_COp hF1 h4as hC1 phiOp UOp OOp O3Op O4Op
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) hPhi_sheaf hPhi_inv
  -- Define u1Torsor, modPatch, modDom, modAct, skyFrame, rootTrans, coneLocSys, coneFrame
  let u1Torsor : Fin n1 → Fin n1 → F1ZSym := fun a b =>
    f1UnitOfNeg1 fun q => C1.c a b (f1PhaseToContact q) * (q.2 0)⁻¹ * C1.a a b (f1PhaseToContact q)
  let modPatch : Fin n1 → P1P1Chart := fun a => modPatch0 (ref a)
  let modDom : MPt → Fin n1 → Set ((ℂ × ℂ) × ℂ) := fun x a =>
    {pt | pt.2 ≠ 0 ∧ AtlasInChart C1.O (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a}
  let modAct : MPt → Fin n1 → F1ZSym → OpModSec → OpModSec := fun x a P v =>
    h4GermStdModAct (straight_f (ref a) (q_st a) (hq_st_in a) x P) v
  let rootTrans : Fin n1 → Fin n1 → MPt → Bool → Bool → ℂ × ℂ → ℂ := fun a b _ ab1 ab2 p =>
    h4P1RootTrans (modPatch a) (modPatch b) (p1p1Coord (ab1, ab2) (modPatch a) p)
  let rootSquareId : Fin n1 → Fin n1 → MPt → Bool → Bool → ℂ × ℂ → ℂ := fun a b x ab1 ab2 p =>
    (rootTrans a b x ab1 ab2 p) ^ 2
  let O_pre : IndependentOperatorTuple (Fin n1) :=
    { UOp := UOp, OOp := OOp, O3Op := O3Op, O4Op := O4Op,
      phiOp := phiOp, COp := COp,
      UY := C1.U, OY := C1.O, phiY := C1.phi, alphaY := C1.alpha, cY := C1.c,
      u1Torsor := u1Torsor, u1Shift := C1.a, Q := C1.Q, tau := C1.tau, e0 := C1.e0, beta0 := C1.beta0,
      modPatch := modPatch, modDom := modDom, modAct := modAct,
      tauMod := fun _ _ _ _ => opModGen0,
      rootTrans := rootTrans, rootSquareId := rootSquareId,
      baseCanonFactor := fun _ _ _ => 1, totalCanonCocycle := rootSquareId,
      coneLocSys := fun _ => f1TrivialConeLocalSystem, coneFrame := fun _ => 1,
      skyFrame := fun x a => skyFrame0 x (ref a) }
  have hOpToCal_pre : opToCalibratedAffine O_pre = C1 := by cases C1; rfl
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
  -- For each x ∈ W_good, glue tauMod x via h4c1_part1_glue_tau!
  have hTau_ex : ∀ x (hx : x ∈ W_good), ∃ tau_x : Fin n1 → Fin n1 → OpModSec → OpModSec,
      (∀ a b W_src W_tgt, OpModOvPair O_pre x a b W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (tau_x a b m1) (tau_x a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (tau_x a b (opModAdd m1 m2)) (opModAdd (tau_x a b m1) (tau_x a b m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (tau_x a b (opModSmul c v)) (opModSmul c (tau_x a b v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (tau_x a b v))) ∧
      (∀ a b, ∃ inv : OpModSec → OpModSec,
        ∀ W_src W_tgt, OpModOvPair O_pre x a b W_src W_tgt → OpModOvPair O_pre x b a W_tgt W_src →
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
            opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (tau_x a b v)) v) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (tau_x a b (inv v)) v)) ∧
      (∀ a b U_src U_tgt W_src W_tgt,
        OpModOvPair O_pre x a b W_src W_tgt →
        OpModDomLiftsInto O_pre x b U_src W_src →
        OpModDomLiftsInto O_pre x a U_tgt W_tgt →
        U_tgt ⊆ O_pre.OOp a b →
        Set.MapsTo (f1ContactSymplect (O_pre.phiY a b) (O_pre.cY a b)) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (tau_x a b (O_pre.modAct x b P v)) (O_pre.modAct x a (O_pre.phiOp a b P) (tau_x a b v))) ∧
      (∀ a W d v, OpModOvPair O_pre x a a W W → opModIsAnalytic d W v → opModEqOn W (tau_x a a v) v) ∧
      (∀ a b c W_k W_3,
        IsOpen W_k ∧ (∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_k) →
        W_k ⊆ opModDomOv O_pre x c b ∩ opModDomOv O_pre x c a →
        IsOpen W_3 ∧ (∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_3) →
        W_3 ⊆ opModDom3 O_pre x a b c →
        (∀ pt ∈ W_3, (p1p1Coord (O_pre.modPatch a) (O_pre.modPatch c) pt.1, pt.2) ∈ W_k) →
        ∀ d v, opModIsAnalytic d W_k v →
          opModEqOn W_3 (tau_x a b (tau_x b c v)) (O_pre.modAct x a (O_pre.COp a b c) (tau_x a c v))) ∧
      (∀ a b (q : ℂ × ℂ) (t : ℂ), (q, t) ∈ opModDomOv O_pre x a b →
        opModPrincipal 0 (tau_x a b opModGen0) q t = O_pre.rootTrans a b x (O_pre.modPatch a).1 (O_pre.modPatch a).2 q) := by
    intro x hx
    refine h4c1c.2 Lam n1 O_pre x W_hol1_o
      (fun a => V_st_f (ref a) (q_st a) (hq_st_in a)) (fun a => rZ_st_f (ref a) (q_st a) (hq_st_in a))
      (fun a => rTh_st_f (ref a) (q_st a) (hq_st_in a)) (fun a => φ_st_f (ref a) (q_st a) (hq_st_in a) x)
      (fun a => φInv_st_f (ref a) (q_st a) (hq_st_in a) x) (fun a => straight_f (ref a) (q_st a) (hq_st_in a) x)
      (fun a => straightInv_f (ref a) (q_st a) (hq_st_in a) x)
      (by rw [hOpToCal_pre]; exact hC1) (by rw [hOpToCal_pre]; exact hDarb1)
      hWhol1_open hx.1.2 (fun ab1 ab2 p hp => hQ1_hol ab1 ab2 p ⟨hWhol1_sub hp.1, trivial⟩) (hWsky1c_sub hx.2)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl)
      hPhi_sheaf hPhi_id hPhi_inv hCOp_ana hCOp_conj
      (fun _ _ _ => rfl) (fun a b q => by dsimp only [O_pre, rootTrans]; rw [h4c1_p1p1Coord_self]) ?_
    intro a
    have hS := hSt_x x hx a
    refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    intro q ⟨hq1, hq2⟩ q2 hIn
    obtain ⟨t', ht'_ne, hφ⟩ := hS.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨hq1, hq2⟩
    exact ⟨t', ht'_ne, by rw [hφ, ← (hRef1_Q x hx _ _ _ a hIn).2]⟩
  choose tau_fn hTau_fn using hTau_ex
  let Q_C : IndependentOperatorTuple (Fin n1) :=
    { O_pre with tauMod := fun x => if hx : x ∈ W_good then tau_fn x hx else fun _ _ _ => opModGen0 }
  have hOpToCal : opToCalibratedAffine Q_C = C1 := hOpToCal_pre
  -- Assemble IsIndependentOperatorObjectV2 Lam Q_C, h4HasOrder0SymbolLaw Q_C, and unit C ↔ opToCalibratedAffine Q_C!
  have hSec_open : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hUOp_oc : ∀ a, IsOpen (UOp a) ∧ f1IsConic (UOp a) := fun a =>
    ⟨h4c1_phaseToContact_continuousOn.isOpen_inter_preimage hSec_open (hAt1.1 a),
     fun q hq c hc => ⟨mul_ne_zero hc hq.1, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩⟩
  have hOOp_oc : ∀ a b, IsOpen (OOp a b) ∧ f1IsConic (OOp a b) ∧ OOp a b ⊆ UOp a := fun a b =>
    ⟨h4c1_phaseToContact_continuousOn.isOpen_inter_preimage hSec_open (hAt1.2.1 a b).1,
     fun q hq c hc => ⟨mul_ne_zero hc hq.1, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩,
     fun q hq => ⟨hq.1, (hAt1.2.1 a b).2 hq.2⟩⟩
  have hSym_maps1 : ∀ a b, Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) (OOp a b) (OOp b a) := fun a b q hq => by
    have hnz := hcnz1 a b _ hq.2
    exact ⟨mul_ne_zero (inv_ne_zero hnz) hq.1, by rw [h4c1_phaseToContact_symplect _ _ hq.1 hnz]; exact hAt1.2.2.2.2.1 a b hq.2⟩
  have hO3_oc : ∀ a b c, IsOpen (O3Op a b c) ∧ f1IsConic (O3Op a b c) ∧ O3Op a b c ⊆ OOp a b ∧ O3Op a b c ⊆ OOp a c ∧
      Set.MapsTo (f1ContactSymplect (C1.phi a b) (C1.c a b)) (O3Op a b c) (OOp b c) := fun a b c => by
    have hO : IsOpen (O3Op a b c) := by
      have h1 := (hOOp_oc a b).1.inter (hOOp_oc a c).1
      have hCont : ContinuousOn (fun q => C1.phi a b (f1PhaseToContact q)) (OOp a b ∩ OOp a c) :=
        (hAt1.2.2.2.1 a b).continuousOn.comp (h4c1_phaseToContact_continuousOn.mono fun _ h => h.1.1) (fun _ h => h.1.2)
      have hEq : O3Op a b c = (OOp a b ∩ OOp a c) ∩ (fun q => C1.phi a b (f1PhaseToContact q)) ⁻¹' C1.O b c := by
        ext q; simp only [O3Op, OOp, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, ⟨h1, h4⟩⟩, h3⟩, fun ⟨⟨⟨h1, h2⟩, ⟨_, h4⟩⟩, h3⟩ => ⟨h1, h2, h3, h4⟩⟩
      rw [hEq]; exact hCont.isOpen_inter_preimage h1 (hAt1.2.1 b c).1
    exact ⟨hO, fun q hq lam hlam => ⟨mul_ne_zero hlam hq.1, by simpa only [h4c1_phaseToContact_conic hlam] using hq.2⟩,
      fun _ h => ⟨h.1, h.2.1⟩, fun _ h => ⟨h.1, h.2.2.2⟩, fun q hq => by
        have hnz := hcnz1 a b _ hq.2.1
        exact ⟨mul_ne_zero (inv_ne_zero hnz) hq.1, by rw [h4c1_phaseToContact_symplect _ _ hq.1 hnz]; exact hq.2.2.1⟩⟩
  have hO4_oc : ∀ a b c d, IsOpen (O4Op a b c d) ∧ f1IsConic (O4Op a b c d) := fun a b c d => by
    have h1 := ((hO3_oc a b c).1.inter (hO3_oc a c d).1).inter (hO3_oc a b d).1
    have hSymC := h4c1_symplect_continuousOn (U := O3Op a b c ∩ O3Op a c d ∩ O3Op a b d)
      (fun _ h => h.1.1.1) (fun _ h => h.1.1.2.1)
      (hAt1.2.2.2.1 a b).continuousOn (hCon1.1.1 a b).continuousOn (hcnz1 a b)
    have hEq : O4Op a b c d = (O3Op a b c ∩ O3Op a c d ∩ O3Op a b d) ∩ (f1ContactSymplect (C1.phi a b) (C1.c a b)) ⁻¹' O3Op b c d := by
      ext q; simp only [O4Op, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    exact ⟨by rw [hEq]; exact hSymC.isOpen_inter_preimage h1 (hO3_oc b c d).1,
      fun q hq lam hlam => ⟨(hO3_oc a b c).2.1 q hq.1 lam hlam, (hO3_oc a c d).2.1 q hq.2.1 lam hlam,
        (hO3_oc a b d).2.1 q hq.2.2.1 lam hlam, by rw [h4c1_symplect_conic _ _ hlam]; exact (hO3_oc b c d).2.1 _ hq.2.2.2 lam hlam⟩⟩
  have hSQ : f1IsStructuredQuantization Q_C.UOp Q_C.OOp Q_C.O3Op Q_C.O4Op Q_C.phiOp Q_C.COp
      (opClassicalSymbolMap Q_C.phiY Q_C.cY) :=
    ⟨hUOp_oc, hOOp_oc, fun a b c => ⟨(hO3_oc a b c).1, (hO3_oc a b c).2.1, (hO3_oc a b c).2.2.1, (hO3_oc a b c).2.2.2.1⟩,
     fun a b c d => ⟨(hO4_oc a b c d).1, (hO4_oc a b c d).2, fun _ h => h.1, fun _ h => h.2.1, fun _ h => h.2.2.1⟩,
     fun a b => hPhi_sheaf a b (UOp b) (OOp a b) (hUOp_oc b).1 (hUOp_oc b).2 Subset.rfl (hOOp_oc a b).1 (hOOp_oc a b).2.1 Subset.rfl (fun q hq => (hOOp_oc b a).2.2 (hSym_maps1 a b hq)),
     fun a b c => hPhi_sheaf a b (OOp b c) (O3Op a b c) (hOOp_oc b c).1 (hOOp_oc b c).2.1 (hOOp_oc b c).2.2 (hO3_oc a b c).1 (hO3_oc a b c).2.1 (hO3_oc a b c).2.2.1 (hO3_oc a b c).2.2.2.2,
     fun a b c d => hPhi_sheaf a b (O3Op b c d) (O4Op a b c d) (hO3_oc b c d).1 (hO3_oc b c d).2.1 ((hO3_oc b c d).2.2.1.trans (hOOp_oc b c).2.2) (hO4_oc a b c d).1 (hO4_oc a b c d).2 (fun _ h => (hO3_oc a b c).2.2.1 h.1) (fun _ h => h.2.2.2),
     hCOp_ana, fun a b c m P hP => hCOp_conj a b c (UOp c) (O3Op a b c) (hUOp_oc c).1 (hUOp_oc c).2 Subset.rfl (hO3_oc a b c).1 (hO3_oc a b c).2.1 Subset.rfl
       (fun q hq => (hOOp_oc c a).2.2 (hSym_maps1 a c ((hO3_oc a b c).2.2.2.1 hq))) m P hP, hCOp_quad⟩
  have hPhaseCov : ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a, AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) a → f1ContactToPhase (atlasCoord Q_C.phiY (Q_C.Q x ab1 ab2 z) a) t ∈ Q_C.UOp a) ∧
      (∀ a b, AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) a → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) b → f1ContactToPhase (atlasCoord Q_C.phiY (Q_C.Q x ab1 ab2 z) a) t ∈ Q_C.OOp a b) ∧
      (∀ a b c, AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) a → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) b → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) c → f1ContactToPhase (atlasCoord Q_C.phiY (Q_C.Q x ab1 ab2 z) a) t ∈ Q_C.O3Op a b c) ∧
      (∀ a b c d, AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) a → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) b → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) c → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) d → f1ContactToPhase (atlasCoord Q_C.phiY (Q_C.Q x ab1 ab2 z) a) t ∈ Q_C.O4Op a b c d) := by
    refine ⟨W_good, hWg_nhds, hOWg, fun x _ ab1 ab2 z t ht => ?_⟩
    have hIn3 : ∀ a b c, AtlasInChart C1.O (C1.Q x ab1 ab2 z) a → AtlasInChart C1.O (C1.Q x ab1 ab2 z) b → AtlasInChart C1.O (C1.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord C1.phi (C1.Q x ab1 ab2 z) a) t ∈ O3Op a b c := fun a b c ha hb hc => by
      have hab := h4c1_atlas_in_overlap hAt1 ha hb; have hbc := h4c1_atlas_in_overlap hAt1 hb hc; have hac := h4c1_atlas_in_overlap hAt1 ha hc
      exact ⟨h4c1_contactToPhase_in_sector _ ht, by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact hab.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht, hab.2]; exact hbc.1, by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact hac.1⟩
    refine ⟨fun a ha => ⟨h4c1_contactToPhase_in_sector _ ht, by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ ha)⟩,
      fun a b ha hb => ⟨h4c1_contactToPhase_in_sector _ ht, by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (h4c1_atlas_in_overlap hAt1 ha hb).1⟩,
      hIn3, fun a b c d ha hb hc hd => ⟨hIn3 a b c ha hb hc, hIn3 a c d ha hc hd, hIn3 a b d ha hb hd, ?_⟩⟩
    have hab := h4c1_atlas_in_overlap hAt1 ha hb
    have hnz := hcnz1 a b _ hab.1
    have hSym_eq : f1ContactSymplect (C1.phi a b) (C1.c a b) (f1ContactToPhase (atlasCoord C1.phi (C1.Q x ab1 ab2 z) a) t) =
        f1ContactToPhase (atlasCoord C1.phi (C1.Q x ab1 ab2 z) b) ((C1.c a b (atlasCoord C1.phi (C1.Q x ab1 ab2 z) a))⁻¹ * t) := by
      dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht, hab.2]; rfl
    rw [hSym_eq]
    have ht' := mul_ne_zero (inv_ne_zero hnz) ht
    have hbc := h4c1_atlas_in_overlap hAt1 hb hc; have hcd := h4c1_atlas_in_overlap hAt1 hc hd; have hbd := h4c1_atlas_in_overlap hAt1 hb hd
    exact ⟨h4c1_contactToPhase_in_sector _ ht', by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact hbc.1,
      by rw [h4c1_phaseToContact_contactToPhase _ ht', hbc.2]; exact hcd.1, by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact hbd.1⟩
  -- u1Torsor clauses
  have hTor1 := hC1.2.2.2.1
  have hU1_mem : ∀ a b, f1ZIsAnalytic 0 (Q_C.OOp a b) (Q_C.u1Torsor a b) ∧ f1FirstUnitClass (Q_C.OOp a b) (Q_C.u1Torsor a b) ∧
      ∀ q ∈ Q_C.OOp a b, f1UnitLog (Q_C.u1Torsor a b) q = Q_C.cY a b (f1PhaseToContact q) * (q.2 0)⁻¹ * Q_C.u1Shift a b (f1PhaseToContact q) := by
    intro a b
    have hf_ana : AnalyticOnNhd ℂ (fun y => C1.c a b y * C1.a a b y) (C1.O a b) :=
      h4c1_diffOn_to_analyticOnNhd (hAt1.2.1 a b).1 ((hCon1.1.1 a b).mul (hTor1.1 a b))
    have hU := h4c1_u1Torsor_analytic_and_cocycle (hOOp_oc a b).1 (hOOp_oc a b).2.1 (fun _ h => h.1) (fun _ h => h.2) hf_ana
    have hEq_g : u1Torsor a b = f1UnitOfNeg1 (fun q => (q.2 0)⁻¹ * (C1.c a b (f1PhaseToContact q) * C1.a a b (f1PhaseToContact q))) := by
      ext d y p; dsimp only [u1Torsor, f1UnitOfNeg1]; split_ifs <;> ring
    refine ⟨by dsimp only [Q_C, O_pre]; rw [hEq_g]; exact hU.1, by dsimp only [Q_C, O_pre]; rw [hEq_g]; exact hU.2.1, fun q _ => rfl⟩
  have hU1_diag : ∀ a, f1ModFNeg2 (Q_C.OOp a a) (Q_C.u1Torsor a a) f1ZOne := fun a =>
    ⟨fun _ _ => by simp [Q_C, O_pre, u1Torsor, f1UnitOfNeg1, f1ZOne, f1OfDrop, f1DropOne],
     fun q hq => by
       have hyU : f1PhaseToContact q ∈ C1.U a := (hAt1.2.1 a a).2 hq.2
       simp [Q_C, O_pre, u1Torsor, f1UnitOfNeg1, f1ZOne, f1OfDrop, f1DropOne, hTor1.2.1 a _ hyU]⟩
  have hU1_coc : ∀ a b c, f1ModFNeg2 (Q_C.O3Op a b c) (Q_C.u1Torsor a c) (f1ZProd 0 0 (Q_C.phiOp a b (Q_C.u1Torsor b c)) (Q_C.u1Torsor a b)) := by
    intro a b c
    let g_bc : F1PhasePt → ℂ := fun q => (q.2 0)⁻¹ * (C1.c b c (f1PhaseToContact q) * C1.a b c (f1PhaseToContact q))
    let R_bc : F1ZSym := fun d y p => if d = -1 then g_bc (y, p) else 0
    have hf_ana : AnalyticOnNhd ℂ (fun y => C1.c b c y * C1.a b c y) (C1.O b c) :=
      h4c1_diffOn_to_analyticOnNhd (hAt1.2.1 b c).1 ((hCon1.1.1 b c).mul (hTor1.1 b c))
    have hR_ana : f1ZIsAnalytic (-1) (OOp b c) R_bc :=
      (h4c1_u1Torsor_analytic_and_cocycle (hOOp_oc b c).1 (hOOp_oc b c).2.1 (fun _ h => h.1) (fun _ h => h.2) hf_ana).2.2
    have hSplit : f1ZEqOn (OOp b c) (u1Torsor b c) (f1ZAdd f1ZOne R_bc) := fun d q _ => by
      dsimp only [u1Torsor, f1UnitOfNeg1, f1ZAdd, f1ZOne, f1OfDrop, f1DropOne, R_bc, g_bc]
      by_cases h0 : d = 0
      · subst h0; simp
      · by_cases h1 : d = -1
        · subst h1; simp [show ¬ (-1 : ℤ) = 0 by omega]; ring
        · by_cases hle : d ≤ 0
          · simp [h0, h1, hle, show d < 0 by omega]
          · simp [h0, h1, hle]
    have hL_ab := hPhi_sheaf a b (OOp b c) (O3Op a b c) (hOOp_oc b c).1 (hOOp_oc b c).2.1 (hOOp_oc b c).2.2
      (hO3_oc a b c).1 (hO3_oc a b c).2.1 (hO3_oc a b c).2.2.1 (hO3_oc a b c).2.2.2.2
    have hPhiR := hL_ab.2.2.2.2.1 (-1) R_bc hR_ana
    have hPhiU_eq : f1ZEqOn (O3Op a b c) (phiOp a b (u1Torsor b c)) (f1ZAdd f1ZOne (phiOp a b R_bc)) := fun d q hq =>
      ((hL_ab.1 _ _ hSplit d q hq).trans (hL_ab.2.2.1 f1ZOne R_bc d q hq)).trans
        (by dsimp only [f1ZAdd]; rw [hL_ab.2.1 d q hq])
    have hP0 : ∀ q ∈ O3Op a b c, phiOp a b (u1Torsor b c) 0 q.1 q.2 = 1 := fun q hq => by
      rw [hPhiU_eq 0 q hq]; dsimp only [f1ZAdd]
      rw [hPhiR.1.1 0 (by omega) q hq]; simp [f1ZOne, f1OfDrop, f1DropOne]
    have hQ0 : ∀ q ∈ O3Op a b c, u1Torsor a b 0 q.1 q.2 = 1 := fun _ _ => by simp [u1Torsor, f1UnitOfNeg1]
    have hProd := h4c1_f1ZProd_firstUnit_modFNeg2 (hO3_oc a b c).1 hP0 hQ0
    refine ⟨fun q hq => by rw [show Q_C.u1Torsor a c 0 q.1 q.2 = 1 from by simp [Q_C, O_pre, u1Torsor, f1UnitOfNeg1], hProd.1 q hq],
      fun q hq => ?_⟩
    rw [hProd.2 q hq]
    have hPhi1 : phiOp a b (u1Torsor b c) (-1) q.1 q.2 = g_bc (f1ContactSymplect (C1.phi a b) (C1.c a b) q) := by
      rw [hPhiU_eq (-1) q hq]; dsimp only [f1ZAdd]
      have h1 : f1ZOne (-1) q.1 q.2 = 0 := by simp [f1ZOne, f1OfDrop, f1DropOne]
      rw [h1, zero_add]
      exact hPhiR.2 q hq
    dsimp only [Q_C, O_pre]; rw [hPhi1]
    have hnz_ab := hcnz1 a b _ hq.2.1; have hnz_bc := hcnz1 b c _ hq.2.2.1
    dsimp only [u1Torsor, f1UnitOfNeg1, g_bc]
    simp only [show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte]
    have hp2c_s : f1PhaseToContact (f1ContactSymplect (C1.phi a b) (C1.c a b) q) = C1.phi a b (f1PhaseToContact q) :=
      h4c1_phaseToContact_symplect _ _ hq.1 hnz_ab
    have hp0_s : (f1ContactSymplect (C1.phi a b) (C1.c a b) q).2 0 = (C1.c a b (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
    rw [hp2c_s, hp0_s, hTor1.2.2 a b c _ hq.2.1 hq.2.2.1, ← hCon1.1.2.2 a b c _ hq.2.1 hq.2.2.1]
    field_simp [hnz_ab, hnz_bc, hq.1]; ring
  -- Module family OpIsLocallyStandardModuleV2 Q_C and h4HasOrder0SymbolLaw Q_C on W_good!
  have hMod_and_sym : ∀ x (hx : x ∈ W_good), OpIsLocallyStandardModuleAtV2 Q_C x ∧ h4HasOrder0SymbolLawAt Q_C x := by
    intro x hx
    have hDom_open : ∀ a, IsOpen (Q_C.modDom x a) := fun a => by
      dsimp only [Q_C, O_pre, modDom]; rw [Metric.isOpen_iff]; rintro ⟨q, t⟩ ⟨ht, hIn⟩
      have hCont_q : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (x, p.1)) (q, t) :=
        continuousAt_const.prodMk continuous_fst.continuousAt
      have hIn_ev := hCont_q.eventually (h4c1_atlas_inChart_open hAt1 (hQ1_hol (modPatch a).1 (modPatch a).2) ⟨hWhol1_sub hx.1.2, trivial⟩ hIn)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (Filter.inter_mem ((continuous_snd.continuousAt (x := (q, t))).preimage_mem_nhds (isOpen_ne.mem_nhds ht)) hIn_ev)
      exact ⟨δ, hδ_pos, fun ⟨q', t'⟩ hqt' => hδ (Metric.mem_ball.mp hqt')⟩
    have hShrink_lift : ∀ a U W, OpModDomLiftsInto Q_C x a U W → ∀ pt ∈ W,
        ∃ (V0 : Set H3ModQ) (rZ0 rTh0 : ℝ), IsOpen V0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V0 ∧
          V0 ⊆ V_st_f (ref a) (q_st a) (hq_st_in a) ∧
          0 < rZ0 ∧ rZ0 ≤ rZ_st_f (ref a) (q_st a) (hq_st_in a) ∧
          0 < rTh0 ∧ rTh0 ≤ rTh_st_f (ref a) (q_st a) (hq_st_in a) ∧
          {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0} ⊆ W ∧
          Set.MapsTo (φ_st_f (ref a) (q_st a) (hq_st_in a) x) (h3Tube V0 rZ0 rTh0) U := by
      intro a U W hL pt hpt
      have hSa := hSt_x x hx a
      have hpt1 : (pt.1, (1 : ℂ)) ∈ W := by
        have h := (hL.2.2.2.2.1 pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hL.2.2.2.2.1 pt hpt).1)
        rwa [inv_mul_cancel₀ (hL.2.2.2.2.1 pt hpt).1] at h
      have hIn1 := hL.2.2.2.2.2.2 (pt.1, 1) hpt1
      let q0 : H3ModQ := ![pt.1.1, pt.1.2]
      have hq0V : q0 ∈ V_st_f (ref a) (q_st a) (hq_st_in a) := hDom_in_V x hx a pt.1 hIn1.1
      let pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
      have hpt0_mem : pt0 ∈ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
        ⟨one_ne_zero, by have : h3BaseQ pt0 = q0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact hq0V,
         by simp [pt0, hSa.2.1], by simp [pt0, hSa.2.2.1], by simp [pt0, hSa.2.2.1]⟩
      obtain ⟨t', ht'_ne, hφ0⟩ := hSa.2.2.2.2.2.2.2.2.2.2.2.2.1 pt0 ⟨hpt0_mem, ⟨by simp [pt0], by simp [pt0], by simp [pt0], by simp [pt0]⟩⟩
      have hφ0_U : φ_st_f (ref a) (q_st a) (hq_st_in a) x pt0 ∈ U := by
        rw [hφ0]; have hq2 : (h3BaseQ pt0 0, h3BaseQ pt0 1) = pt.1 := rfl; rw [hq2, ← (hRef1_Q x hx _ _ pt.1 a hIn1.1).2]
        have h1 := hL.2.1 _ hIn1.2 t' ht'_ne
        have heq : ((f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) 1).1,
            t' • (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) 1).2) =
            f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t' :=
          Prod.ext rfl (by ext m; fin_cases m <;> simp [f1ContactToPhase])
        rwa [heq] at h1
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp ((hSa.2.2.2.2.1 pt0 hpt0_mem).continuousAt.preimage_mem_nhds (hL.1.mem_nhds hφ0_U))
      obtain ⟨εW, hεW_pos, hεW⟩ := Metric.isOpen_iff.mp hL.2.2.2.1 (pt.1, 1) hpt1
      obtain ⟨εV, hεV_pos, hεV⟩ := Metric.isOpen_iff.mp hSa.1 q0 hq0V
      let ε := min (min εW εV) (δ / 2); let rZ0 := min (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (δ / 2); let rTh0 := min (rTh_st_f (ref a) (q_st a) (hq_st_in a)) (δ / 2)
      refine ⟨Metric.ball q0 ε, rZ0, rTh0, Metric.isOpen_ball, Metric.mem_ball_self (lt_min (lt_min hεW_pos hεV_pos) (half_pos hδ_pos)),
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hεV,
        lt_min hSa.2.1 (half_pos hδ_pos), min_le_left _ _, lt_min hSa.2.2.1 (half_pos hδ_pos), min_le_left _ _,
        fun p ⟨hpV, hpt0⟩ => by
          have hp1 : (p.1, (1 : ℂ)) ∈ W := by
            apply hεW; rw [Metric.mem_ball, Prod.dist_eq, dist_self]; refine max_lt ?_ hεW_pos
            rw [Prod.dist_eq]; refine max_lt ?_ ?_
            · exact ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) q0 0).trans_lt (Metric.mem_ball.mp hpV)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
            · exact ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) q0 1).trans_lt (Metric.mem_ball.mp hpV)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
          have h := (hL.2.2.2.2.1 _ hp1).2 p.2 hpt0; rwa [mul_one] at h,
        fun w hw => by
          have hwBig : w ∈ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
            ⟨hw.1, hεV (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw.2.1),
             lt_of_lt_of_le hw.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
          have hp0 := hw.1
          let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
          have hdist : dist wn pt0 < δ := by
            rw [Prod.dist_eq]; refine max_lt ?_ ?_
            · rw [dist_pi_lt_iff hδ_pos]; intro m; fin_cases m
              · simpa [wn, pt0, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · exact ((dist_le_pi_dist (h3BaseQ w) q0 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · exact ((dist_le_pi_dist (h3BaseQ w) q0 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · rw [dist_pi_lt_iff hδ_pos]; intro m; fin_cases m
              · simp [wn, pt0, inv_mul_cancel₀ hp0, hδ_pos]
              · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh0 := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
                simpa [wn, pt0, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh0 := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
                simpa [wn, pt0, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          have hMem := hδ hdist
          dsimp only [wn] at hMem; rw [hSa.2.2.2.2.2.2.2.2.2.1 w hwBig (w.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
          have hC := hL.2.1 _ hMem (w.2 0) hp0; simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC⟩
    have hSym0_x : h4HasOrder0SymbolLawAt Q_C x := by
      intro a U W P v hL hP hv pt hpt
      obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
      have hSa := hSt_x x hx a
      have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
      have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
        fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
      have hStP := (hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0).2.2.2.2.1 0 P hP
      let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
      have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
        continuous_pi fun m => by fin_cases m; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
      have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
      have hv0 := h4c1_opModIsAnalytic_mono hOW0 (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩) hW0sub hv
      have hpr := h4c1_germStdModAct_principal0 h4b2 hOV0 hrZ0 hrTh0 hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hStP.1 hv0 pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩
      let pt0 : F1PhasePt := (![0, pt.1.1, pt.1.2], ![1, 0, 0])
      have hpt0_mem : pt0 ∈ h3Tube V0 rZ0 rTh0 := ⟨one_ne_zero, hptV0, by simp [pt0, hrZ0], by simp [pt0, hrTh0], by simp [pt0, hrTh0]⟩
      have hSt_pr := hStP.2 pt0 hpt0_mem
      obtain ⟨t', ht'_ne, hφ0⟩ := hSa.2.2.2.2.2.2.2.2.2.2.2.2.1 pt0 ⟨hT0_st hpt0_mem, ⟨by simp [pt0], by simp [pt0], by simp [pt0], by simp [pt0]⟩⟩
      have hIn_pt := (hL.2.2.2.2.2.2 pt hpt).1
      have hq2 : (h3BaseQ pt0 0, h3BaseQ pt0 1) = pt.1 := rfl
      rw [hq2, ← (hRef1_Q x hx _ _ pt.1 a hIn_pt).2] at hφ0
      have hHom0 := (hP.2.2.2.1 0).2 (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t')
        (by rw [← hφ0]; exact hMap0 hpt0_mem) (pt.2 / t') (div_ne_zero (hL.2.2.2.2.1 pt hpt).1 ht'_ne)
      have hScale : ((f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t').1,
          (pt.2 / t') • (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t').2) =
          f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) pt.2 :=
        Prod.ext rfl (by ext m; fin_cases m <;> simp [f1ContactToPhase, div_mul_cancel₀ _ ht'_ne] <;> field_simp [ht'_ne])
      rw [hScale, Nat.cast_zero, sub_zero, zpow_zero, one_mul] at hHom0
      dsimp only [Q_C, O_pre, modAct]
      rw [hpr, hSt_pr]; dsimp only; rw [hφ0]
      have hP0_eq : f1Principal 0 P (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t') =
          f1Principal 0 P (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) pt.2) := by
        simpa [f1Piece, f1ToDrop, f1Principal] using hHom0.symm
      rw [hP0_eq]
    have hTau_x := hTau_fn x hx
    have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
      continuous_pi fun m => by fin_cases m; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
    refine ⟨⟨fun a => ⟨hDom_open a, fun pt hpt => ⟨hpt.1, fun c hc => ⟨mul_ne_zero hc hpt.1, hpt.2⟩⟩⟩,
      fun _ _ _ => Iff.rfl,
      fun a pt hpt => ⟨h4c1_contactToPhase_in_sector _ hpt.1, by rw [h4c1_phaseToContact_contactToPhase _ hpt.1]; exact (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ hpt.2)⟩,
      hWsky1_cov x hx.1.1.1.2,
      -- 9 modAct laws via hShrink_lift + h4c1_germStdModAct_laws + h4c1_opModIsAnalytic_of_local!
      fun a U W m d P1 P2 m1 m2 hL hP1 hP2 hm1 hm2 hPe hme k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        exact (h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)).1 m d _ _ m1 m2
          (hL_st.2.2.2.2.1 m P1 hP1).1 (hL_st.2.2.2.2.1 m P2 hP2).1
          (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm1) (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm2)
          (hL_st.1 P1 P2 hPe) (fun k' p hp => hme k' p (hW0sub hp)) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩,
      fun a U W m d P v hL hP hv => h4c1_opModIsAnalytic_of_local hL.2.2.2.1 hL.2.2.2.2.1 fun pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        exact ⟨W0, ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩, hW0sub,
          (h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)).2.1 m d _ v
            (hL_st.2.2.2.2.1 m P hP).1 (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv)⟩,
      fun a U W d v hL hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        have hLaws := h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)
        have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
        exact (hLaws.1 0 d _ f1ZOne v v (hL_st.2.2.2.2.1 0 f1ZOne (h4c1_f1ZOne_analytic hL.1 hL.2.1)).1 (h4c1_f1ZOne_analytic hT0.1 hT0.2.1) hv0 hv0 hL_st.2.1 (fun _ _ _ => rfl) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩).trans
          (hLaws.2.2.1 d v hv0 k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩),
      fun a U W m1 m2 d P Q v hL hP hQ hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        have hLaws := h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)
        have hP0 := (hL_st.2.2.2.2.1 m1 P hP).1; have hQ0 := (hL_st.2.2.2.2.1 m2 Q hQ).1
        have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
        exact (hLaws.1 (m1 + m2) d _ _ v v (hL_st.2.2.2.2.1 (m1 + m2) _ (h4c1_f1ZProd_analytic hF1 hP hQ)).1
            (h4c1_f1ZProd_analytic hF1 hP0 hQ0) hv0 hv0 (hL_st.2.2.2.2.2.1 m1 m2 P Q hP hQ) (fun _ _ _ => rfl) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩).trans
          (hLaws.2.2.2.1 m1 m2 d _ _ v hP0 hQ0 hv0 k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩),
      fun a U W m d P1 P2 v hL hP1 hP2 hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        have hLaws := h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)
        have hP10 := (hL_st.2.2.2.2.1 m P1 hP1).1; have hP20 := (hL_st.2.2.2.2.1 m P2 hP2).1
        have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
        exact (hLaws.1 m d _ _ v v (hL_st.2.2.2.2.1 m _ (h4c1_f1ZAdd_analytic hP1 hP2)).1
            (h4c1_f1ZAdd_analytic hP10 hP20) hv0 hv0 (hL_st.2.2.1 P1 P2) (fun _ _ _ => rfl) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩).trans
          (hLaws.2.2.2.2.1 m d _ _ v hP10 hP20 hv0 k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩),
      fun a U W m d c P v hL hP hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (p.1, c' * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c' hc' => ⟨hp.1, mul_ne_zero hc' hp.2⟩⟩
        have hLaws := h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)
        have hP0 := (hL_st.2.2.2.2.1 m P hP).1; have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
        exact (hLaws.1 m d _ _ v v (hL_st.2.2.2.2.1 m _ (h4c1_f1ZSmul_analytic hP)).1
            (h4c1_f1ZSmul_analytic hP0) hv0 hv0 (hL_st.2.2.2.1 c P) (fun _ _ _ => rfl) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩).trans
          (hLaws.2.2.2.2.2.1 m d c _ v hP0 hv0 k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩),
      fun a U W m d P m1 m2 hL hP hm1 hm2 k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        exact (h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)).2.2.2.2.2.2.1 m d _ m1 m2
          (hL_st.2.2.2.2.1 m P hP).1 (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm1) (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm2) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩,
      fun a U W m d c P v hL hP hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (p.1, c' * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c' hc' => ⟨hp.1, mul_ne_zero hc' hp.2⟩⟩
        exact (h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)).2.2.2.2.2.2.2 m d c _ v
          (hL_st.2.2.2.2.1 m P hP).1 (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩,
      fun a U W P v hL hP hFU hv pt hpt => by
        rw [hSym0_x a U W P v hL hP hv pt hpt]; dsimp only [f1Principal]; rw [hFU.2 _ (hL.2.2.2.2.2.2 pt hpt).2, one_mul],
      -- Clause (3): local straightening around every pt0 ∈ Q_C.modDom x a with iso = isoInv = id!
      fun a pt0 hpt0 => by
        have hL_full : OpModDomLiftsInto Q_C x a (UOp a) (Q_C.modDom x a) :=
          ⟨(hUOp_oc a).1, (hUOp_oc a).2, Subset.rfl, hDom_open a, fun p hp => ⟨hp.1, fun c hc => ⟨mul_ne_zero hc hp.1, hp.2⟩⟩,
           Subset.rfl, fun p hp => ⟨hp.2, ⟨h4c1_contactToPhase_in_sector _ hp.1, by rw [h4c1_phaseToContact_contactToPhase _ hp.1]; exact (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ hp.2)⟩⟩⟩
        obtain ⟨V0, rZ0, rTh0, hOV0, hpt0V0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a (UOp a) (Q_C.modDom x a) hL_full pt0 hpt0
        obtain ⟨ε0, hε0_pos, hε0⟩ := Metric.isOpen_iff.mp hOV0 ![pt0.1.1, pt0.1.2] hpt0V0
        let V' := Metric.ball ![pt0.1.1, pt0.1.2] ε0
        have hSa := hSt_x x hx a
        have hTube_st : h3Tube V' rZ0 rTh0 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
          fun w hw => ⟨hw.1, hV0st (hε0 hw.2.1), lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        refine ⟨V', rZ0, rTh0, φ_st_f (ref a) (q_st a) (hq_st_in a) x, straight_f (ref a) (q_st a) (hq_st_in a) x, id, id,
          Metric.isOpen_ball, (convex_ball _ _).isPreconnected, Metric.mem_ball_self hε0_pos, hrZ0, hrTh0,
          fun q hq t ht => hW0sub ⟨by have : (![q 0, q 1] : H3ModQ) = q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hε0 hq, ht⟩,
          hSa.2.2.2.2.1.mono hTube_st, fun w hw => hMap0 ⟨hw.1, hε0 hw.2.1, hw.2.2⟩,
          fun q hq => hSa.2.2.2.2.2.2.2.2.2.1 q (hTube_st hq), fun q hq => hSa.2.2.2.2.2.2.2.2.2.2.2.1 q (hTube_st hq),
          fun q ⟨hq1, hq2⟩ => by
            obtain ⟨t', ht'_ne, hφ⟩ := hSa.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨hTube_st hq1, hq2⟩
            have hIn_q := (hW0sub (a := ((h3BaseQ q 0, h3BaseQ q 1), 1)) ⟨by have : (![h3BaseQ q 0, h3BaseQ q 1] : H3ModQ) = h3BaseQ q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hε0 hq1.2.1, one_ne_zero⟩).2
            exact ⟨t', ht'_ne, by rw [hφ, ← (hRef1_Q x hx _ _ _ a hIn_q).2]⟩,
          fun V1 V2 hO1 hC1 hV1 hO2 hC2 hV2 hM => hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hO1 hC1 hV1 hO2 hC2 (hV2.trans hTube_st) hM,
          fun V'' hOV'' hV''sub => ⟨fun _ _ _ _ _ h => ⟨h, h⟩, fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
            fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ h => ⟨h, h⟩, fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
            fun U' rZ1 rTh1 hrZ1 hrZ1' hrTh1 hrTh1' hOU' hCU' hU'sub hM m d P v hP hv => by
              have hT1 := h4c1_h3Tube_open_conic hOV'' hrZ1 hrTh1
              have hT1_st : h3Tube V'' rZ1 rTh1 ⊆ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a)) (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) :=
                fun w hw => hTube_st ⟨hw.1, hV''sub hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ1', lt_of_lt_of_le hw.2.2.2.1 hrTh1', lt_of_lt_of_le hw.2.2.2.2 hrTh1'⟩
              have hP_st := (hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U' (h3Tube V'' rZ1 rTh1) hOU' hCU' hU'sub hT1.1 hT1.2.1 hT1_st hM).2.2.2.2.1 m P hP |>.1
              have hOW'' : IsOpen {pt ∈ Q_C.modDom x a | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} :=
                (hDom_open a).inter (hOV''.preimage hCont_q)
              exact h4b2.1.2.2 V'' rZ1 rTh1 _ m d _ v hOV'' hrZ1 hrTh1 hOW'' (fun p hp => ⟨hp.1.1, hp.2⟩) hP_st hv⟩⟩,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.2.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.2.2.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.2.2.2.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.2.2.2.2,
      -- Clause (5): skyFrame0 transition law
      fun a pt hpt => by
        have hC0_in := (hRef1_Q x hx _ _ pt.1 a hpt.2).1
        have hS0 := ((hWq0_sub (hWsky1_sub hx.1.1.1.2).2 _ _ pt.1).2 (ref a) hC0_in).1
        have hIn_d : AtlasInChart C_d.O (C_d.Q x (modPatch a).1 (modPatch a).2 pt.1) (ref a) := by
          have hm := hAt_d.2.2.2.2.1 (ref a) _ hS0.1; rwa [hS0.2] at hm
        have hD_mem : (x, pt.1) ∈ {p : MPt × (ℂ × ℂ) | p.1 ∈ W_sky0 ∧ AtlasInChart C_d.O (C_d.Q p.1 (modPatch0 (ref a)).1 (modPatch0 (ref a)).2 p.2) (ref a)} :=
          ⟨(hWsky1_sub hx.1.1.1.2).1.2, hIn_d⟩
        exact ⟨((hSkyF_ana (ref a)).2.1 (x, pt.1) hD_mem).comp (analyticAt_const.prod analyticAt_id), (hSkyF_ana (ref a)).2.2 (x, pt.1) hD_mem⟩,
      fun a b pt hpt => by
        have hCa := hRef1_Q x hx _ _ pt.1 a hpt.2.2.2.1
        have hCb := hRef1_Q x hx _ _ pt.1 b hpt.2.2.2.2.1
        have hSa0 := ((hWq0_sub (hWsky1_sub hx.1.1.1.2).2 _ _ pt.1).2 (ref a) hCa.1).1
        have hSb0 := ((hWq0_sub (hWsky1_sub hx.1.1.1.2).2 _ _ pt.1).2 (ref b) hCb.1).1
        have hIn_da : AtlasInChart C_d.O (C_d.Q x (modPatch a).1 (modPatch a).2 pt.1) (ref a) := by
          have hm := hAt_d.2.2.2.2.1 (ref a) _ hSa0.1; rwa [hSa0.2] at hm
        have hIn_db : AtlasInChart C_d.O (C_d.Q x (modPatch a).1 (modPatch a).2 pt.1) (ref b) := by
          have hm := hAt_d.2.2.2.2.1 (ref b) _ hSb0.1; rwa [hSb0.2] at hm
        have hCoord_d : atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a =
            atlasCoord C_d.phi (C_d.Q x (modPatch a).1 (modPatch a).2 pt.1) (ref a) := by
          rw [hCa.2]; have hi := hAt_d.2.2.2.2.2.1 (ref a) _ _ hSa0.1; rw [hSa0.2] at hi; exact hi.symm
        have hOv1 := (h4c1_atlas_in_overlap hAt1 hpt.2.2.2.1 hpt.2.2.2.2.1).1
        dsimp only [Q_C, O_pre, rootTrans]
        rw [h4c1_p1p1Coord_self, (hRef1.2.2.1 a b _ hOv1).2.1, hc0_eq, hCoord_d]
        exact hSkyF_tr x (ref a) (ref b) pt.1 (hWsky1_sub hx.1.1.1.2).1.2 hpt.2.1 hpt.2.2.1 hIn_da hIn_db⟩, hSym0_x⟩
  have hMod : OpIsLocallyStandardModuleV2 Q_C := by
    refine ⟨W_good, hWg_nhds, hOWg, fun x hx => (hMod_and_sym x hx).1,
      fun a x hx pt hpt => by
        have hC0_in := (hRef1_Q x hx _ _ pt.1 a hpt.2).1
        have hS0 := ((hWq0_sub (hWsky1_sub hx.1.1.1.2).2 _ _ pt.1).2 (ref a) hC0_in).1
        have hIn_d : AtlasInChart C_d.O (C_d.Q x (modPatch a).1 (modPatch a).2 pt.1) (ref a) := by
          have hm := hAt_d.2.2.2.2.1 (ref a) _ hS0.1; rwa [hS0.2] at hm
        exact (hSkyF_ana (ref a)).2.1 (x, pt.1) ⟨(hWsky1_sub hx.1.1.1.2).1.2, hIn_d⟩,
      fun a b ab1 ab2 x hx p ha hb => ?_,
      fun a ab1 ab2 x hx p ha => by dsimp only [Q_C, O_pre, rootTrans, rootSquareId]; rw [h4c1_rootTrans_self]; exact ⟨rfl, one_pow 2⟩,
      fun a b c ab1 ab2 x hx p ha hb hc => ?_,
      fun a b x σ τ p hx h1 h2 ha hb => ?_,
      fun _ _ => ⟨analyticOnNhd_const, fun _ _ => one_ne_zero⟩,
      fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul 1,
      fun _ _ => ⟨fun _ _ x _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩, fun _ _ _ _ => one_ne_zero, fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul 1⟩,
      fun _ _ _ _ => analyticOnNhd_const, analyticOnNhd_const, fun _ _ => one_ne_zero,
      ⟨fun _ _ _ => 1, fun _ _ => ⟨fun _ x _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩, fun _ _ _ => one_ne_zero, fun _ _ _ _ => by simp [Q_C, O_pre, f1TrivialConeLocalSystem]⟩,
       fun _ _ _ => analyticOnNhd_const, fun _ _ => rfl⟩⟩
    · -- Helper: p avoids D_inf(modPatch a) and D_inf(modPatch b)
      have hNz_ab : (ab1 ≠ (modPatch a).1 → p.1 ≠ 0) ∧ (ab2 ≠ (modPatch a).2 → p.2 ≠ 0) ∧
          ((modPatch a).1 ≠ (modPatch b).1 → (p1p1Coord (ab1, ab2) (modPatch a) p).1 ≠ 0) ∧
          ((modPatch a).2 ≠ (modPatch b).2 → (p1p1Coord (ab1, ab2) (modPatch a) p).2 ≠ 0) := by
        obtain ⟨ab1', ab2', w, hw1, hw2, hP⟩ := h4c1_p1p1_unit_rep ab1 ab2 p
        have hSame := (hWsky1c_sub hx.2).1 ab1 ab2 p ab1' ab2' w hP
        have ha' : AtlasInChart C1.O (C1.Q x ab1' ab2' w) a :=
          (hAt1.2.2.2.2.2.2.1 _ _ a _ (h4c1_atlas_same_symm hAt1 hSame).1 (by rw [(h4c1_atlas_same_symm hAt1 hSame).2]; exact ha)).1
        have hb' : AtlasInChart C1.O (C1.Q x ab1' ab2' w) b :=
          (hAt1.2.2.2.2.2.2.1 _ _ b _ (h4c1_atlas_same_symm hAt1 hSame).1 (by rw [(h4c1_atlas_same_symm hAt1 hSame).2]; exact hb)).1
        have hCa' := hRef1_Q x hx ab1' ab2' w a ha'; have hCb' := hRef1_Q x hx ab1' ab2' w b hb'
        have hCBa : atlasCoord C0.phi (C0.Q x ab1' ab2' w) (ref a) ∈ Metric.closedBall (center a) (rad a) := by
          rw [← hCa'.2]; have hU := (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ ha'); rw [(hBall1 a).2.1] at hU; exact Metric.ball_subset_closedBall hU
        have hCBb : atlasCoord C0.phi (C0.Q x ab1' ab2' w) (ref b) ∈ Metric.closedBall (center b) (rad b) := by
          rw [← hCb'.2]; have hU := (hAt1.2.1 b _).2 (hAt1.2.2.2.2.1 _ _ hb'); rw [(hBall1 b).2.1] at hU; exact Metric.ball_subset_closedBall hU
        have hAva := hAvoid_good x hx a ab1' ab2' w hw1 hw2 hCa'.1 hCBa
        have hAvb := hAvoid_good x hx b ab1' ab2' w hw1 hw2 hCb'.1 hCBb
        have h1 : ab1 ≠ (modPatch a).1 → p.1 ≠ 0 := by
          intro hne hp0
          rcases hP.1 with ⟨he, hz⟩ | ⟨_, hnz, _⟩
          · exact hAva.1 (he ▸ hne) (hz ▸ hp0)
          · exact hnz hp0
        have h2 : ab2 ≠ (modPatch a).2 → p.2 ≠ 0 := by
          intro hne hp0
          rcases hP.2 with ⟨he, hz⟩ | ⟨_, hnz, _⟩
          · exact hAva.2.1 (he ▸ hne) (hz ▸ hp0)
          · exact hnz hp0
        have h1b : ab1 ≠ (modPatch b).1 → p.1 ≠ 0 := by
          intro hne hp0
          rcases hP.1 with ⟨he, hz⟩ | ⟨_, hnz, _⟩
          · exact hAvb.1 (he ▸ hne) (hz ▸ hp0)
          · exact hnz hp0
        have h2b : ab2 ≠ (modPatch b).2 → p.2 ≠ 0 := by
          intro hne hp0
          rcases hP.2 with ⟨he, hz⟩ | ⟨_, hnz, _⟩
          · exact hAvb.2.1 (he ▸ hne) (hz ▸ hp0)
          · exact hnz hp0
        refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact h1b (he ▸ h); exact inv_ne_zero (h1 he)
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact h2b (he ▸ h); exact inv_ne_zero (h2 he)
      have hpc_ana : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => p1p1Coord (ab1, ab2) (modPatch a) xp.2) (x, p) := by
        refine AnalyticAt.prod ?_ ?_
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
          · exact analyticAt_fst.comp analyticAt_snd
          · exact (analyticAt_fst.comp analyticAt_snd).inv (hNz_ab.1 h)
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
          · exact analyticAt_snd.comp analyticAt_snd
          · exact (analyticAt_snd.comp analyticAt_snd).inv (hNz_ab.2.1 h)
      have hrt_ana : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => rootTrans a b xp.1 ab1 ab2 xp.2) (x, p) := by
        dsimp only [rootTrans, h4P1RootTrans]
        have hf1 : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => if (modPatch a).1 = (modPatch b).1 then (1 : ℂ) else h4P1Phase (modPatch a).1 / h4P1Phase (modPatch b).1 * (p1p1Coord (ab1, ab2) (modPatch a) xp.2).1⁻¹) (x, p) := by
          split_ifs with h; exact analyticAt_const; exact analyticAt_const.mul ((analyticAt_fst.comp hpc_ana).inv (hNz_ab.2.2.1 h))
        have hf2 : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => if (modPatch a).2 = (modPatch b).2 then (1 : ℂ) else h4P1Phase (modPatch a).2 / h4P1Phase (modPatch b).2 * (p1p1Coord (ab1, ab2) (modPatch a) xp.2).2⁻¹) (x, p) := by
          split_ifs with h; exact analyticAt_const; exact analyticAt_const.mul ((analyticAt_snd.comp hpc_ana).inv (hNz_ab.2.2.2 h))
        exact hf1.mul hf2
      exact ⟨hrt_ana, h4c1_rootTrans_ne_zero (modPatch a) (modPatch b) _ hNz_ab.2.2.1 hNz_ab.2.2.2, rfl, (mul_one _).symm⟩
    · have hNz_all : ∀ u : Fin n1, AtlasInChart C1.O (C1.Q x ab1 ab2 p) u →
          (ab1 ≠ (modPatch u).1 → p.1 ≠ 0) ∧ (ab2 ≠ (modPatch u).2 → p.2 ≠ 0) := fun u hu => by
        obtain ⟨ab1', ab2', w, hw1, hw2, hP⟩ := h4c1_p1p1_unit_rep ab1 ab2 p
        have hSame := (hWsky1c_sub hx.2).1 ab1 ab2 p ab1' ab2' w hP
        have hu' : AtlasInChart C1.O (C1.Q x ab1' ab2' w) u :=
          (hAt1.2.2.2.2.2.2.1 _ _ u _ (h4c1_atlas_same_symm hAt1 hSame).1 (by rw [(h4c1_atlas_same_symm hAt1 hSame).2]; exact hu)).1
        have hCu' := hRef1_Q x hx ab1' ab2' w u hu'
        have hCBu : atlasCoord C0.phi (C0.Q x ab1' ab2' w) (ref u) ∈ Metric.closedBall (center u) (rad u) := by
          rw [← hCu'.2]; have hU := (hAt1.2.1 u _).2 (hAt1.2.2.2.2.1 _ _ hu'); rw [(hBall1 u).2.1] at hU; exact Metric.ball_subset_closedBall hU
        have hAv := hAvoid_good x hx u ab1' ab2' w hw1 hw2 hCu'.1 hCBu
        exact ⟨fun hne hp0 => by rcases hP.1 with ⟨he, hz⟩ | ⟨_, hnz, _⟩; exact hAv.1 (he ▸ hne) (hz ▸ hp0); exact hnz hp0,
          fun hne hp0 => by rcases hP.2 with ⟨he, hz⟩ | ⟨_, hnz, _⟩; exact hAv.2.1 (he ▸ hne) (hz ▸ hp0); exact hnz hp0⟩
      have ha_n := hNz_all a ha; have hb_n := hNz_all b hb; have hc_n := hNz_all c hc
      have hCoc : rootTrans a b x ab1 ab2 p * rootTrans b c x ab1 ab2 p = rootTrans a c x ab1 ab2 p := by
        dsimp only [rootTrans]
        rw [← h4c1_p1p1Coord_comp (ab1, ab2) (modPatch a) (modPatch b) p ha_n.1 ha_n.2]
        exact h4c1_rootTrans_cocycle (modPatch a) (modPatch b) (modPatch c) (p1p1Coord (ab1, ab2) (modPatch a) p)
          (fun h => by dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hb_n.1 (he ▸ h); exact inv_ne_zero (ha_n.1 he))
          (fun h => by dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hb_n.2 (he ▸ h); exact inv_ne_zero (ha_n.2 he))
          (fun h => by dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hc_n.1 (he ▸ h); exact inv_ne_zero (ha_n.1 he))
          (fun h => by dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hc_n.2 (he ▸ h); exact inv_ne_zero (ha_n.2 he))
      exact ⟨hCoc, by dsimp only [Q_C, O_pre, rootSquareId]; rw [← mul_pow, hCoc]⟩
    · have hEq_c : p1p1Coord τ (modPatch a) (p1p1Coord σ τ p) = p1p1Coord σ (modPatch a) p :=
        h4c1_p1p1Coord_comp σ τ (modPatch a) p h1 h2
      dsimp only [Q_C, O_pre, rootTrans, rootSquareId]; rw [hEq_c]; exact ⟨rfl, rfl⟩
  have hMarg : OpHasSymbolAndRootMargins Q_C :=
    h4c1_part1_margins hC0 Q_C hAt1 ref center rad W_good hOWg h0Wg
      (fun a => ⟨(hBall1 a).2.1, (hBall1 a).2.2⟩) hRef1_Q
      (fun x hx a ab1 ab2 p hp1 hp2 hIn hCB => ⟨(hAvoid_good x hx a ab1 ab2 p hp1 hp2 hIn hCB).1, (hAvoid_good x hx a ab1 ab2 p hp1 hp2 hIn hCB).2.1⟩)
      hUOp_oc hSQ.2.2.2.2.1 (fun _ => rfl) (fun _ _ _ _ _ _ => rfl)
  have hQ_C_obj : IsIndependentOperatorObjectV2 Lam Q_C :=
    ⟨hSQ, hPhi_sheaf, hCOp_conj, hDarb1,
     fun a => ⟨fun _ h => h.1, fun _ h => h.2⟩,
     fun a b => ⟨fun _ h => h.2, hSym_maps1 a b⟩,
     fun a b c => (hO3_oc a b c).2.2.2.2,
     fun _ _ _ _ _ h => h.2.2.2,
     hPhaseCov, hU1_mem, hU1_diag, hU1_coc, by rw [hOpToCal]; exact hC1, hMod, hMarg⟩
  have hSym_law : h4HasOrder0SymbolLaw Q_C :=
    Filter.mem_of_superset hWg_nhds fun x hx => (hMod_and_sym x hx).2
  -- Compose unit comparisons: C ↔ C_d ↔ C0 ↔ C1 = opToCalibratedAffine Q_C
  obtain ⟨hto01_b, hfrom01_b, hCmp_d1, hCmp_1d, hGerm_d1, hGerm_1d⟩ :=
    h4c1a.2.2 Lam (Fin n0) (Fin n0) (Fin n1) C_d C0 C1 h_to_0 h_from_0 h_to_1 h_from_1 hC_d hC0 hC1 hto0_b hfrom0_b hto1_b hfrom1_b
      hCmp_to0 hCmp_from0 hCmp_to1 hCmp_from1 hGerm_d0 hGerm_0d hGerm_01 hGerm_10
  obtain ⟨hto_b, hfrom_b, hCmp_to, hCmp_from, hGerm_C, hGerm_1⟩ :=
    h4c1a.2.2 Lam ι (Fin n0) (Fin n1) C C_d C1 h_to_d h_from_d (h4CompAffHom C0 h_to_0 h_to_1) (h4CompAffHom C0 h_from_1 h_from_0) hC hC_d hC1 htod_b hfromd_b hto01_b hfrom01_b
      hCmp_tod hCmp_fromd hCmp_d1 hCmp_1d hGerm_Cd hGerm_dC hGerm_d1 hGerm_1d
  have hRoot_1 : C1.e0 = C0.e0 ∧ C1.beta0 = C0.beta0 := hRef1.2.2.2.2.2
  have hMark_Q : Q_C.e0 = C.e0 := by
    change C1.e0 = C.e0
    exact hRoot_1.1.trans (hMark_0.trans hMark_d)
  have hSquare_Q : Q_C.beta0 = C.beta0 := by
    change C1.beta0 = C.beta0
    exact hRoot_1.2.trans (hSquare_0.trans hSquare_d)
  refine ⟨n1, Q_C,
    h4CompAffHom C_d h_to_d (h4CompAffHom C0 h_to_0 h_to_1),
    h4CompAffHom C_d (h4CompAffHom C0 h_from_1 h_from_0) h_from_d,
    hQ_C_obj, hSym_law, by rw [hOpToCal]; exact hDarb1, hMark_Q, hSquare_Q,
    fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    hto_b, hfrom_b, by rw [hOpToCal]; exact hCmp_to, by rw [hOpToCal]; exact hCmp_from,
    by rw [hOpToCal]; exact hGerm_C, by rw [hOpToCal]; exact hGerm_1, ?_⟩
  have hStd := (hMod_and_sym 0 h0Wg).1
  have hLaw := (hMod_and_sym 0 h0Wg).2
  apply hRoot Lam Q_C hQ_C_obj hLaw
  · intro a b q
    change h4P1RootTrans (modPatch a) (modPatch b) (p1p1Coord (modPatch a) (modPatch a) q) =
      h4P1RootTrans (modPatch a) (modPatch b) q
    rw [h4c1_p1p1Coord_self]
  intro a
  let inv := φInv_st_f (ref a) (q_st a) (hq_st_in a) 0
  let forward := φ_st_f (ref a) (q_st a) (hq_st_in a) 0
  let angle := fun w : F1PhasePt => ((inv w).1 1,(inv w).1 2)
  obtain ⟨_,hrZ,hrTh,hV,_,hInvAn,_,hInvLeft,_,_,hInvScale,_,hAxis,_⟩ := hSt_x 0 h0Wg a
  have hAngle : AnalyticOnNhd ℂ angle (Q_C.UOp a) := by
    intro w hw
    have h := analyticAt_fst.comp (hInvAn w hw)
    exact (((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp h).prod
      (((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp h)
  have hScale (w : F1PhasePt) (hw : w ∈ Q_C.UOp a) (c : ℂ) (hc : c ≠ 0) :
      angle (w.1, c • w.2) = angle w := by
    unfold angle inv
    rw [hInvScale w hw c hc]
  have hAngleOnSky (p : (ℂ × ℂ) × ℂ) (hp : p ∈ Q_C.modDom 0 a) :
      angle (h1SymbolSkyLift Q_C 0 a p) = p.1 := by
    change p.2 ≠ 0 ∧ AtlasInChart C1.O (C1.Q 0 (modPatch a).1 (modPatch a).2 p.1) a at hp
    let y := atlasCoord C1.phi (C1.Q 0 (modPatch a).1 (modPatch a).2 p.1) a
    let w := h1SymbolAxis ![p.1.1,p.1.2]
    have hBas : h3BaseQ w = ![p.1.1,p.1.2] := by
      funext j
      fin_cases j <;> rfl
    have hw : w ∈ h3Tube (V_st_f (ref a) (q_st a) (hq_st_in a))
        (rZ_st_f (ref a) (q_st a) (hq_st_in a)) (rTh_st_f (ref a) (q_st a) (hq_st_in a)) := by
      refine ⟨one_ne_zero,by rw [hBas]; exact hV p.1 hp.2,?_,?_,?_⟩
      · simpa [w,h1SymbolAxis] using hrZ
      · simpa [w,h1SymbolAxis] using hrTh
      · simpa [w,h1SymbolAxis] using hrTh
    have hw₀ : w ∈ h3Lambda0Set := ⟨rfl,rfl,rfl,one_ne_zero⟩
    obtain ⟨t,ht,he⟩ := hAxis w ⟨hw,hw₀⟩
    simp only [hBas,Matrix.cons_val_zero,Matrix.cons_val_one] at he
    have hy := (hRef1_Q 0 h0Wg (modPatch a).1 (modPatch a).2 p.1 a hp.2).2
    rw [← hy] at he
    change forward w = f1ContactToPhase y t at he
    have hpU : f1ContactToPhase y p.2 ∈ UOp a := hStd.2.2.1 a p hp
    have hRescale (u v : ℂ) (hu : u ≠ 0) :
        ((f1ContactToPhase y u).1,(v / u) • (f1ContactToPhase y u).2) = f1ContactToPhase y v := by
      refine Prod.ext rfl ?_
      funext k
      fin_cases k <;> simp [f1ContactToPhase,← mul_assoc,div_mul_cancel₀ _ hu]
    have htU := (hUOp_oc a).2 _ hpU (t / p.2) (div_ne_zero ht hp.1)
    rw [hRescale p.2 t hp.1] at htU
    have hSection : angle (f1ContactToPhase y t) = p.1 := by
      unfold angle inv
      rw [← he,(hInvLeft w hw).2]
      rfl
    have hs := hScale (f1ContactToPhase y t) htU (p.2 / t) (div_ne_zero hp.1 ht)
    rw [hRescale t p.2 ht] at hs
    exact hs.trans hSection
  exact hGerm Q_C 0 a angle (hUOp_oc a).1 (hUOp_oc a).2 hAngle hScale hAngleOnSky hStd hLaw



end ProjectiveTwistorEinsteinGerms.Cards

end
