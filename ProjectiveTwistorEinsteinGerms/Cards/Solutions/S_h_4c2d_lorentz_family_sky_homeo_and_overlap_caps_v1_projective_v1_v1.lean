module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof of S3 Helper S3.2b0 (`S_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1_projective_v1_v1`)

Proves `T_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1_projective_v1` from
`T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1`:
1. Stereographic compactification `Y := S² × S²` of `ℙ¹ × ℙ¹`, `P1P1Same` bijection, and local
   continuous affine charts;
2. Joint analyticity of `(O p).cY i j y` on `h1RelativeContactOverlapV1`, moving sky continuity in
   `(p, s)`, and closed `labelledCore` covers `K_chart, K_chart_bar`;
3. Mutual-inverse continuous sky homeomorphisms `ψ_sky, ψ_sky_bar : Y → Y` via closed-graph
   continuity (`IsHoloAtlas` Hausdorffness + `IsSkyEmbedding`), strictly involutive when
   `h4ConjParamV1 p₀ = p₀ ∧ J_aff_orig_bar = J_aff_orig`;
4. Relative-Hausdorffness sky overlap limit lemma using total-space separatedness.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Compact Sky `Y = S² × S²` and `P1P1Same` Bijection -/

private abbrev S2 := {v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1}
private abbrev SkyY := S2 × S2

private def s2Pt (a : Bool) (z : ℂ) : S2 :=
  let d : ℝ := 1 + ‖z‖ ^ 2
  if a then
    ⟨((‖z‖ ^ 2 - 1) / d, ((2 / d : ℝ) : ℂ) * star z), by
      have hd : 0 < d := by positivity
      have hd0 : d ≠ 0 := ne_of_gt hd
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hd),
        norm_star]
      field_simp [hd0]; ring⟩
  else
    ⟨((1 - ‖z‖ ^ 2) / d, ((2 / d : ℝ) : ℂ) * z), by
      have hd : 0 < d := by positivity
      have hd0 : d ≠ 0 := ne_of_gt hd
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hd)]
      field_simp [hd0]; ring⟩

private def s2Rep (u : S2) : Bool × ℂ :=
  if 0 ≤ u.1.1 then (false, u.1.2 / ((1 + u.1.1 : ℝ) : ℂ))
  else (true, star u.1.2 / ((1 - u.1.1 : ℝ) : ℂ))

private def s2Conj (u : S2) : S2 :=
  ⟨(u.1.1, star u.1.2), by simpa [norm_star] using u.2⟩

private def yPt (a b : Bool) (z : ℂ × ℂ) : SkyY := (s2Pt a z.1, s2Pt b z.2)
private def yRep (s : SkyY) : Bool × Bool × (ℂ × ℂ) :=
  ((s2Rep s.1).1, (s2Rep s.2).1, ((s2Rep s.1).2, (s2Rep s.2).2))
private def yConj (s : SkyY) : SkyY := (s2Conj s.2, s2Conj s.1)

private lemma s2_compact : IsCompact (Set.univ : Set S2) := by
  have hcl : IsClosed {v : ℝ × ℂ | v.1 ^ 2 + ‖v.2‖ ^ 2 = 1} :=
    isClosed_eq ((continuous_fst.pow 2).add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hK : IsCompact {v : ℝ × ℂ | v.1 ^ 2 + ‖v.2‖ ^ 2 = 1} := by
    refine (isCompact_closedBall (0 : ℝ × ℂ) 1).of_isClosed_subset hcl fun v hv => ?_
    have hv' : v.1 ^ 2 + ‖v.2‖ ^ 2 = 1 := hv
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have h1 : v.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v.2‖]
    have h2 : ‖v.2‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg v.1]
    exact ⟨by rw [Real.norm_eq_abs]; nlinarith [sq_abs v.1], by nlinarith [norm_nonneg v.2]⟩
  exact isCompact_iff_isCompact_univ.mp hK

private lemma y_compact : IsCompact (Set.univ : Set SkyY) := by
  have h : (Set.univ : Set SkyY) = (Set.univ : Set S2) ×ˢ (Set.univ : Set S2) := Set.univ_prod_univ.symm
  rw [h]; exact s2_compact.prod s2_compact

private lemma s2Pt_cont (a : Bool) : Continuous (s2Pt a) := by
  cases a <;>
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun z => by positivity)).mul (by fun_prop)

private lemma yPt_cont (a b : Bool) : Continuous (yPt a b) :=
  ((s2Pt_cont a).comp continuous_fst).prodMk ((s2Pt_cont b).comp continuous_snd)

private lemma s2Conj_s2Pt (a : Bool) (z : ℂ) : s2Conj (s2Pt a z) = s2Pt a (star z) := by
  cases a <;> ext <;> simp [s2Conj, s2Pt]

private lemma yConj_yPt (a b : Bool) (z : ℂ × ℂ) : yConj (yPt a b z) = yPt b a (conjAngular z) :=
  Prod.ext (s2Conj_s2Pt b z.2) (s2Conj_s2Pt a z.1)

private def s2Inv (a : Bool) (u : S2) : ℂ :=
  if a then star u.1.2 / ((1 - u.1.1 : ℝ) : ℂ) else u.1.2 / ((1 + u.1.1 : ℝ) : ℂ)

private lemma s2Inv_s2Pt (a : Bool) (z : ℂ) : s2Inv a (s2Pt a z) = z := by
  have hd : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hd0 : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt hd
  have hne : ((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos two_pos hd))
  cases a
  · simp only [s2Inv, s2Pt, Bool.false_eq_true, ↓reduceIte]
    rw [show (1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) : ℝ) = 2 / (1 + ‖z‖ ^ 2) by field_simp [hd0]; ring, mul_div_cancel_left₀ z hne]
  · simp only [s2Inv, s2Pt, ↓reduceIte]
    rw [show (1 - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) : ℝ) = 2 / (1 + ‖z‖ ^ 2) by field_simp [hd0]; ring,
      star_mul', star_star, Complex.star_def, Complex.conj_ofReal, mul_div_cancel_left₀ z hne]

private lemma s2Inv_contAt (a : Bool) (z : ℂ) : ContinuousAt (s2Inv a) (s2Pt a z) := by
  have hd : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hd0 : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt hd
  have hne : ((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos two_pos hd))
  cases a
  · change ContinuousAt (fun u : S2 => u.1.2 / ((1 + u.1.1 : ℝ) : ℂ)) (s2Pt false z)
    refine ContinuousAt.div (continuous_snd.comp continuous_subtype_val).continuousAt
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add (continuous_fst.comp continuous_subtype_val).continuousAt)) ?_
    simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]
    rwa [show (1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) : ℝ) = 2 / (1 + ‖z‖ ^ 2) by field_simp [hd0]; ring]
  · change ContinuousAt (fun u : S2 => star u.1.2 / ((1 - u.1.1 : ℝ) : ℂ)) (s2Pt true z)
    refine ContinuousAt.div (continuous_star.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub (continuous_fst.comp continuous_subtype_val).continuousAt)) ?_
    simp only [s2Pt, ↓reduceIte]
    rwa [show (1 - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) : ℝ) = 2 / (1 + ‖z‖ ^ 2) by field_simp [hd0]; ring]

private lemma s2Rep_norm_le_one (u : S2) : ‖(s2Rep u).2‖ ≤ 1 := by
  rcases u with ⟨⟨t, w⟩, hu⟩
  dsimp only [s2Rep]
  split_ifs with ht
  · have hpos : 0 < 1 + t := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_one hpos]
    have hsq : ‖w‖ ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
    nlinarith [norm_nonneg w]
  · push Not at ht
    have hpos : 0 < 1 - t := by linarith
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_one hpos]
    have hsq : ‖w‖ ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
    nlinarith [norm_nonneg w]

private lemma s2Pt_s2Rep (u : S2) : s2Pt (s2Rep u).1 (s2Rep u).2 = u := by
  rcases u with ⟨⟨t, w⟩, hu⟩
  dsimp only [s2Rep]
  split_ifs with ht
  · have hpos : 0 < 1 + t := by linarith
    have hne : (1 + t : ℝ) ≠ 0 := ne_of_gt hpos
    have hneC : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hnw : ‖w / ((1 + t : ℝ) : ℂ)‖ ^ 2 = (1 - t) / (1 + t) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_pow]
      have hw : ‖w‖ ^ 2 = 1 - t ^ 2 := by linarith
      rw [hw]; field_simp [hne]; ring
    apply Subtype.ext; apply Prod.ext
    · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]; rw [hnw]; field_simp [hne]; ring
    · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]; rw [hnw]
      have hr : (2 : ℝ) / (1 + (1 - t) / (1 + t)) = 1 + t := by field_simp [hne]; ring
      rw [hr, mul_div_cancel₀ _ hneC]
  · push Not at ht
    have hpos : 0 < 1 - t := by linarith
    have hne : (1 - t : ℝ) ≠ 0 := ne_of_gt hpos
    have hneC : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hnw : ‖star w / ((1 - t : ℝ) : ℂ)‖ ^ 2 = (1 + t) / (1 - t) := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_pow]
      have hw : ‖w‖ ^ 2 = 1 - t ^ 2 := by linarith
      rw [hw]; field_simp [hne]; ring
    apply Subtype.ext; apply Prod.ext
    · simp only [s2Pt, ↓reduceIte]; rw [hnw]; field_simp [hne]; ring
    · simp only [s2Pt, ↓reduceIte]; rw [hnw]
      have hr : (2 : ℝ) / (1 + (1 + t) / (1 - t)) = 1 - t := by field_simp [hne]; ring
      rw [hr, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, mul_div_cancel₀ _ hneC]

private lemma s2Pt_eq_of_P1Same {a a' : Bool} {z z' : ℂ} (h : P1Same a z a' z') :
    s2Pt a z = s2Pt a' z' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · rfl
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hnz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnz
    have hd1 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
    have hst : star z⁻¹ = z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hC : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz2
      rw [eq_div_iff hC, ← hmul, star_inv₀, mul_comm z, ← mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hz), one_mul]
    cases a <;> cases a'
    · exact (hne rfl).elim
    · apply Subtype.ext; apply Prod.ext
      · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]; rw [norm_inv, inv_pow]; field_simp [hd1, hnz2]; ring
      · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]; rw [norm_inv, inv_pow, hst]
        have hr : (2 : ℝ) / (1 + (‖z‖ ^ 2)⁻¹) = (2 / (1 + ‖z‖ ^ 2)) * ‖z‖ ^ 2 := by field_simp [hd1, hnz2]; ring
        rw [hr, Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnz2)]
    · apply Subtype.ext; apply Prod.ext
      · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]; rw [norm_inv, inv_pow]; field_simp [hd1, hnz2]; ring
      · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]; rw [norm_inv, inv_pow]
        have hst2 : z⁻¹ = star z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          have := congrArg star hst; simpa [star_div₀] using this
        rw [hst2]
        have hr : (2 : ℝ) / (1 + (‖z‖ ^ 2)⁻¹) = (2 / (1 + ‖z‖ ^ 2)) * ‖z‖ ^ 2 := by field_simp [hd1, hnz2]; ring
        rw [hr, Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnz2)]
    · exact (hne rfl).elim

private lemma P1Same_of_s2Pt_eq {a a' : Bool} {z z' : ℂ} (h : s2Pt a z = s2Pt a' z') :
    P1Same a z a' z' := by
  have h1 := congrArg (fun u : S2 => u.1.1) h
  have h2 := congrArg (fun u : S2 => u.1.2) h
  have hd : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hd' : (1 + ‖z'‖ ^ 2 : ℝ) ≠ 0 := by positivity
  cases a <;> cases a'
  · left; refine ⟨rfl, ?_⟩
    simp only [s2Pt, Bool.false_eq_true, ↓reduceIte] at h1 h2
    have hnorm : ‖z‖ ^ 2 = ‖z'‖ ^ 2 := by have hm := (div_eq_div_iff hd hd').mp h1; linarith
    rw [hnorm] at h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos two_pos (by positivity)))) h2
  · right; refine ⟨by decide, ?_, ?_⟩
    · intro hz0
      simp only [s2Pt, Bool.false_eq_true, ↓reduceIte, hz0, norm_zero, zero_pow two_ne_zero, sub_zero, add_zero, div_one] at h1
      have hm := (eq_div_iff hd').mp h1; nlinarith [sq_nonneg ‖z'‖]
    · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hprod : ‖z‖ ^ 2 * ‖z'‖ ^ 2 = 1 := by have hm := (div_eq_div_iff hd hd').mp h1; nlinarith
      have hnz : ‖z‖ ^ 2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; norm_num at hprod
      have hnz1 : ‖z‖ ≠ 0 := fun h0 => hnz (by rw [h0, zero_pow two_ne_zero])
      have hrat : 2 / (1 + ‖z'‖ ^ 2) = (2 / (1 + ‖z‖ ^ 2)) * ‖z‖ ^ 2 := by
        have hnz' : ‖z'‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := (inv_eq_of_mul_eq_one_right hprod).symm
        rw [hnz']; field_simp [hd, hnz1]; ring
      rw [hrat, Complex.ofReal_mul, mul_assoc] at h2
      have hmul := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos two_pos (by positivity)))) h2
      have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1' : star z' = z / ((‖z‖ ^ 2 : ℝ) : ℂ) :=
        eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hnz) (by rw [mul_comm]; exact hmul.symm)
      have h2' : z' = star z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        have := congrArg star h1'; simpa [star_div₀] using this
      rw [h2']; apply (inv_eq_of_mul_eq_one_right _).symm
      calc z * (star z / ((‖z‖ ^ 2 : ℝ) : ℂ)) = (z * star z) / ((‖z‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
        _ = 1 := div_self (Complex.ofReal_ne_zero.mpr hnz)
  · right; refine ⟨by decide, ?_, ?_⟩
    · intro hz0
      simp only [s2Pt, Bool.false_eq_true, ↓reduceIte, hz0, norm_zero, zero_pow two_ne_zero, zero_sub, add_zero, div_one] at h1
      have hm := (eq_div_iff hd').mp h1; nlinarith [sq_nonneg ‖z'‖]
    · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hprod : ‖z‖ ^ 2 * ‖z'‖ ^ 2 = 1 := by have hm := (div_eq_div_iff hd hd').mp h1; nlinarith
      have hnz : ‖z‖ ^ 2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; norm_num at hprod
      have hnz1 : ‖z‖ ≠ 0 := fun h0 => hnz (by rw [h0, zero_pow two_ne_zero])
      have hrat : 2 / (1 + ‖z'‖ ^ 2) = (2 / (1 + ‖z‖ ^ 2)) * ‖z‖ ^ 2 := by
        have hnz' : ‖z'‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := (inv_eq_of_mul_eq_one_right hprod).symm
        rw [hnz']; field_simp [hd, hnz1]; ring
      rw [hrat, Complex.ofReal_mul, mul_assoc] at h2
      have hmul := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos two_pos (by positivity)))) h2
      have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1' : z' = star z / ((‖z‖ ^ 2 : ℝ) : ℂ) :=
        eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hnz) (by rw [mul_comm]; exact hmul.symm)
      rw [h1']; apply (inv_eq_of_mul_eq_one_right _).symm
      calc z * (star z / ((‖z‖ ^ 2 : ℝ) : ℂ)) = (z * star z) / ((‖z‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
        _ = 1 := div_self (Complex.ofReal_ne_zero.mpr hnz)
  · left; refine ⟨rfl, ?_⟩
    simp only [s2Pt, ↓reduceIte] at h1 h2
    have hnorm : ‖z‖ ^ 2 = ‖z'‖ ^ 2 := by have hm := (div_eq_div_iff hd hd').mp h1; linarith
    rw [hnorm] at h2
    have hst := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos two_pos (by positivity)))) h2
    simpa using congrArg star hst

private lemma s2_local_chart (u₀ : S2) :
    ∃ (a : Bool) (V : Set S2) (φ : S2 → ℂ),
      IsOpen V ∧ u₀ ∈ V ∧ ContinuousOn φ V ∧ ∀ u ∈ V, s2Pt a (φ u) = u := by
  by_cases ht : 0 ≤ u₀.1.1
  · refine ⟨false, {u : S2 | -1 < u.1.1}, fun u => u.1.2 / ((1 + u.1.1 : ℝ) : ℂ),
      isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val),
      show -1 < u₀.1.1 by linarith, ?_, ?_⟩
    · intro u hu
      have hu' : -1 < u.1.1 := hu
      exact ((continuous_snd.comp continuous_subtype_val).continuousWithinAt).div
        (Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.comp continuous_subtype_val))).continuousWithinAt
        (Complex.ofReal_ne_zero.mpr (by linarith : (1 + u.1.1 : ℝ) ≠ 0))
    · intro ⟨⟨t, w⟩, hu⟩ ht'
      have ht'' : -1 < t := ht'
      have hpos : 0 < 1 + t := by linarith
      have hne : (1 + t : ℝ) ≠ 0 := ne_of_gt hpos
      have hneC : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have hnw : ‖w / ((1 + t : ℝ) : ℂ)‖ ^ 2 = (1 - t) / (1 + t) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_pow]
        have hw : ‖w‖ ^ 2 = 1 - t ^ 2 := by linarith
        rw [hw]; field_simp [hne]; ring
      apply Subtype.ext; apply Prod.ext
      · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]; rw [hnw]; field_simp [hne]; ring
      · simp only [s2Pt, Bool.false_eq_true, ↓reduceIte]; rw [hnw]
        have hr : (2 : ℝ) / (1 + (1 - t) / (1 + t)) = 1 + t := by field_simp [hne]; ring
        rw [hr, mul_div_cancel₀ _ hneC]
  · push Not at ht
    refine ⟨true, {u : S2 | u.1.1 < 1}, fun u => star u.1.2 / ((1 - u.1.1 : ℝ) : ℂ),
      isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const,
      show u₀.1.1 < 1 by linarith, ?_, ?_⟩
    · intro u hu
      have hu' : u.1.1 < 1 := hu
      exact (Complex.continuous_conj.comp (continuous_snd.comp continuous_subtype_val)).continuousWithinAt.div
        (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.comp continuous_subtype_val))).continuousWithinAt
        (Complex.ofReal_ne_zero.mpr (by linarith : (1 - u.1.1 : ℝ) ≠ 0))
    · intro ⟨⟨t, w⟩, hu⟩ ht'
      have ht'' : t < 1 := ht'
      have hpos : 0 < 1 - t := by linarith
      have hne : (1 - t : ℝ) ≠ 0 := ne_of_gt hpos
      have hneC : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have hnw : ‖star w / ((1 - t : ℝ) : ℂ)‖ ^ 2 = (1 + t) / (1 - t) := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_pow]
        have hw : ‖w‖ ^ 2 = 1 - t ^ 2 := by linarith
        rw [hw]; field_simp [hne]; ring
      apply Subtype.ext; apply Prod.ext
      · simp only [s2Pt, ↓reduceIte]; rw [hnw]; field_simp [hne]; ring
      · simp only [s2Pt, ↓reduceIte]; rw [hnw]
        have hr : (2 : ℝ) / (1 + (1 + t) / (1 - t)) = 1 - t := by field_simp [hne]; ring
        rw [hr, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, mul_div_cancel₀ _ hneC]

/-! ### Section 2: Joint `cY` Analyticity, Atlas Primitives, Moving Sky Continuity, & `K_chart` -/

private lemma s32b0_conjVec_invol (v : P9Pt) : conjVec (conjVec v) = v := by
  funext l; simp [conjVec]

private lemma s32b0_conjVec_cont : Continuous (conjVec (N := 5)) :=
  continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)

private lemma s32b0_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hAt.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private lemma s32b0_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have ht := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨ht.1, by rw [← ht.2, h1.2, h2.2]⟩

private lemma s32b0_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (hp : AtlasInChart O p i) :
    AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hp, rfl⟩

private lemma s32b0_atlasSame_conj_iff {ι : Type} (C : CalibratedAffineTuple ι) (p q : ι × P9Pt) :
    AtlasSame (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi p q ↔
      AtlasSame C.O C.phi (conjAtlasPt p) (conjAtlasPt q) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := congrArg conjVec h2
    simpa [conjCalibratedAffineTuple, conjAtlasPt, s32b0_conjVec_invol] using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := congrArg conjVec h2
    simpa [conjCalibratedAffineTuple, conjAtlasPt, s32b0_conjVec_invol] using this

private lemma s32b0_atlasMapsTo_conj {ι κ : Type} (C₁ : CalibratedAffineTuple ι)
    (C₂ : CalibratedAffineTuple κ) (h : CalibratedAffineHom ι κ)
    {p : ι × P9Pt} {q : κ × P9Pt}
    (hM : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h.Vsrc h.f p q) :
    AtlasMapsTo (conjCalibratedAffineTuple C₁).O (conjCalibratedAffineTuple C₁).phi
      (conjCalibratedAffineTuple C₂).O (conjCalibratedAffineTuple C₂).phi
      (conjCalibratedAffineHom h).Vsrc (conjCalibratedAffineHom h).f
      (conjAtlasPt p) (conjAtlasPt q) := by
  obtain ⟨p₀, hS1, hV, hS2⟩ := hM
  refine ⟨conjAtlasPt p₀, (s32b0_atlasSame_conj_iff C₁ _ _).mpr ?_, ?_, (s32b0_atlasSame_conj_iff C₂ _ _).mpr ?_⟩
  · simpa [conjAtlasPt, s32b0_conjVec_invol] using hS1
  · simpa [conjCalibratedAffineHom, conjAtlasSets, conjAtlasPt, s32b0_conjVec_invol] using hV
  · simpa [conjCalibratedAffineHom, conjAtlasPt, s32b0_conjVec_invol] using hS2

private lemma s32b0_atlasCoord_of_atlasSame {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {i : ι}
    (hSame : AtlasSame O φ p q) (hp : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have htr := s32b0_atlasSame_trans hAt (s32b0_atlasSame_symm hAt hSame) (s32b0_atlasSame_coord hp)
  exact ⟨htr.1, htr.2⟩

private lemma s32b0_p1Spinor_ne_zero (a : Bool) (z : ℂ) : p1Spinor a z ≠ 0 := by
  intro h; have h1 := congrFun h (p1Hat a); simp [p1Spinor] at h1

private lemma s32b0_p1Spinor_cont (a : Bool) : Continuous (p1Spinor a) :=
  continuous_pi fun s => by dsimp only [p1Spinor]; split_ifs <;> fun_prop

private lemma s32b0_cY_analytic (hSkyBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (i j : ι) :
    AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => (O p.1.1 p.1.2).cY i j p.2)
      (h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2)) i j) := by
  obtain ⟨_, _, _, _, hRel, _⟩ := hSkyBridge a Tin Rrad D L O sites F
  let S := h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2)) i j
  let G : H1PassiveParameterV1 k × P9Pt → P9Pt := fun p => (O p.1.1 p.1.2).phiY i j p.2
  let e0 : P9Pt := ![1, 0, 0, 0, 0]
  have hEq : ∀ x ∈ S, (O x.1.1 x.1.2).cY i j x.2 =
      p81ContactForm (G x) (fderiv ℂ G x ((0 : H1PassiveParameterV1 k), e0)) := fun x hx => by
    have hO := F.base.fibre x.1 (F.param_subset hx.1)
    have hAt := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hContact := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    have hDarb := hO.2.2.2.1
    have hy : x.2 ∈ (O x.1.1 x.1.2).OY i j := hx.2
    have hIn : G x ∈ (O x.1.1 x.1.2).UY j := (hAt.2.1 j i).2 (hAt.2.2.2.2.1 i j hy)
    have hAlpha := hContact.2.2.2.2 i j x.2 hy e0
    dsimp only [opToCalibratedAffine] at hAlpha
    rw [hDarb j _ hIn, hDarb i x.2 ((hAt.2.1 i j).2 hy)] at hAlpha
    have he0 : p81ContactForm x.2 e0 = 1 := by simp [p81ContactForm, e0]
    rw [he0, mul_one] at hAlpha
    have hfd : fderiv ℂ ((O x.1.1 x.1.2).phiY i j) x.2 e0 =
        fderiv ℂ G x ((0 : H1PassiveParameterV1 k), e0) := by
      have hDG : DifferentiableAt ℂ G x := (F.transition_an i j x hx).differentiableAt
      let g : P9Pt → H1PassiveParameterV1 k × P9Pt := fun y => (x.1, y)
      have hg : HasFDerivAt g (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) P9Pt) x.2 :=
        (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
      have hcomp := hDG.hasFDerivAt.comp x.2 hg
      exact congrArg (fun L => L e0) hcomp.fderiv
    rw [← hfd, hAlpha]
  intro x hx
  have hDF : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × P9Pt =>
      fderiv ℂ G z ((0 : H1PassiveParameterV1 k), e0)) x :=
    ((ContinuousLinearMap.apply ℂ P9Pt ((0 : H1PassiveParameterV1 k), e0)).analyticAt _).comp
      (F.transition_an i j x hx).fderiv
  have hG2 : AnalyticAt ℂ (fun z => G z 2) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt _).comp (F.transition_an i j x hx)
  have hG3 : AnalyticAt ℂ (fun z => G z 3) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).analyticAt _).comp (F.transition_an i j x hx)
  have hD0 : AnalyticAt ℂ (fun z => fderiv ℂ G z (0, e0) 0) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt _).comp hDF
  have hD1 : AnalyticAt ℂ (fun z => fderiv ℂ G z (0, e0) 1) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt _).comp hDF
  have hD4 : AnalyticAt ℂ (fun z => fderiv ℂ G z (0, e0) 4) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt _).comp hDF
  have hForm : AnalyticAt ℂ (fun z => p81ContactForm (G z) (fderiv ℂ G z (0, e0))) x := by
    unfold p81ContactForm; exact (hD0.add (hG2.mul hD1)).add (hG3.mul hD4)
  exact hForm.congr (Filter.eventually_of_mem ((hRel.overlap_open i j).mem_nhds hx) fun z hz => (hEq z hz).symm)

private lemma s32b0_moving_sky_cont {k : ℕ} {ι : Type}
    {B : Set (H1PassiveParameterV1 k)} {P : Set (H1PassivePointV1 k)}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (hRel : H1RelativeContactSkyCoordinatesV1 B P
      (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O))
    {p_c : H1PassiveParameterV1 k} (hp_c : (p_c, (0 : MPt)) ∈ P) (i : ι) (s₀ : SkyY)
    (hIn₀ : AtlasInChart (O p_c.1 p_c.2).OY
      ((O p_c.1 p_c.2).Q 0 (yRep s₀).1 (yRep s₀).2.1 (yRep s₀).2.2) i) :
    (∀ᶠ x : H1PassiveParameterV1 k × SkyY in 𝓝 (p_c, s₀),
      let r := yRep x.2
      AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 r.1 r.2.1 r.2.2) i) ∧
    ContinuousAt (fun x : H1PassiveParameterV1 k × SkyY =>
      let r := yRep x.2
      atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 r.1 r.2.1 r.2.2) i) (p_c, s₀) := by
  obtain ⟨a1, V1, φ1, hV1o, hs1, hφ1c, hφ1eq⟩ := s2_local_chart s₀.1
  obtain ⟨a2, V2, φ2, hV2o, hs2, hφ2c, hφ2eq⟩ := s2_local_chart s₀.2
  let V : Set SkyY := V1 ×ˢ V2
  let ψ : H1PassiveParameterV1 k × SkyY → H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k) :=
    fun x => ((x.1, (0 : MPt)), (p1Spinor a1 (φ1 x.2.1), p1Spinor a2 (φ2 x.2.2)))
  have hFst : ContinuousAt (fun x : H1PassiveParameterV1 k × SkyY => x.2.1) (p_c, s₀) :=
    continuousAt_fst.comp continuousAt_snd
  have hSnd : ContinuousAt (fun x : H1PassiveParameterV1 k × SkyY => x.2.2) (p_c, s₀) :=
    continuousAt_snd.comp continuousAt_snd
  have hψ1 : ContinuousAt (fun x : H1PassiveParameterV1 k × SkyY => p1Spinor a1 (φ1 x.2.1)) (p_c, s₀) :=
    ContinuousAt.comp (g := fun u : S2 => p1Spinor a1 (φ1 u)) (f := fun x : H1PassiveParameterV1 k × SkyY => x.2.1)
      ((s32b0_p1Spinor_cont a1).continuousAt.comp ((hφ1c s₀.1 hs1).continuousAt (hV1o.mem_nhds hs1))) hFst
  have hψ2 : ContinuousAt (fun x : H1PassiveParameterV1 k × SkyY => p1Spinor a2 (φ2 x.2.2)) (p_c, s₀) :=
    ContinuousAt.comp (g := fun u : S2 => p1Spinor a2 (φ2 u)) (f := fun x : H1PassiveParameterV1 k × SkyY => x.2.2)
      ((s32b0_p1Spinor_cont a2).continuousAt.comp ((hφ2c s₀.2 hs2).continuousAt (hV2o.mem_nhds hs2))) hSnd
  have hψ_cont : ContinuousAt ψ (p_c, s₀) :=
    (continuousAt_fst.prodMk continuousAt_const).prodMk (hψ1.prodMk hψ2)
  obtain ⟨i₀, hEv_i₀, hAn_i₀⟩ := hRel.homogeneous_read (ψ (p_c, s₀)) hp_c
    (s32b0_p1Spinor_ne_zero a1 _) (s32b0_p1Spinor_ne_zero a2 _)
  have hSame_loc : ∀ x : H1PassiveParameterV1 k × SkyY, (x.1, (0 : MPt)) ∈ P → x.2 ∈ V →
      AtlasSame (O x.1.1 x.1.2).OY (O x.1.1 x.1.2).phiY (h1CanonicalHomogeneousSkyV1 O (ψ x))
        ((O x.1.1 x.1.2).Q 0 (yRep x.2).1 (yRep x.2).2.1 (yRep x.2).2.2) := fun x hxP hxV => by
    have h1 := hRel.same_sky (x.1, 0) hxP a1 a2 (φ1 x.2.1, φ2 x.2.2)
    have hp1 : P1P1Same a1 a2 (φ1 x.2.1, φ2 x.2.2) (yRep x.2).1 (yRep x.2).2.1 (yRep x.2).2.2 :=
      ⟨P1Same_of_s2Pt_eq ((hφ1eq x.2.1 hxV.1).trans (s2Pt_s2Rep x.2.1).symm),
       P1Same_of_s2Pt_eq ((hφ2eq x.2.2 hxV.2).trans (s2Pt_s2Rep x.2.2).symm)⟩
    have h2 := (hRel.sky (x.1, 0) hxP).1 a1 a2 (φ1 x.2.1, φ2 x.2.2) _ _ _ hp1
    exact s32b0_atlasSame_trans (hRel.atlas (x.1, 0) hxP) h1 h2
  have hAt0 := hRel.atlas (p_c, 0) hp_c
  have hSame0 := hSame_loc (p_c, s₀) hp_c ⟨hs1, hs2⟩
  have hIn_i₀0 : AtlasInChart (O p_c.1 p_c.2).OY (h1CanonicalHomogeneousSkyV1 O (ψ (p_c, s₀))) i₀ :=
    hEv_i₀.self_of_nhds
  have hIn_i0_h : AtlasInChart (O p_c.1 p_c.2).OY (h1CanonicalHomogeneousSkyV1 O (ψ (p_c, s₀))) i :=
    (s32b0_atlasCoord_of_atlasSame hAt0 (s32b0_atlasSame_symm hAt0 hSame0) hIn₀).1
  have hOv0 : (p_c, atlasCoord (O p_c.1 p_c.2).phiY (h1CanonicalHomogeneousSkyV1 O (ψ (p_c, s₀))) i₀) ∈
      h1RelativeContactOverlapV1 B (fun s => opToCalibratedAffine (O s.1 s.2)) i₀ i :=
    ⟨(hRel.parent hp_c).1, (s32b0_atlasSame_trans hAt0 (s32b0_atlasSame_symm hAt0 (s32b0_atlasSame_coord hIn_i₀0)) (s32b0_atlasSame_coord hIn_i0_h)).1⟩
  let coord0 : H1PassiveParameterV1 k × SkyY → P9Pt :=
    fun x => atlasCoord (O x.1.1 x.1.2).phiY (h1CanonicalHomogeneousSkyV1 O (ψ x)) i₀
  have hPair_cont : ContinuousAt (fun x : H1PassiveParameterV1 k × SkyY => (x.1, coord0 x)) (p_c, s₀) :=
    continuousAt_fst.prodMk (hAn_i₀.continuousAt.comp hψ_cont)
  have hEv_both : ∀ᶠ x : H1PassiveParameterV1 k × SkyY in 𝓝 (p_c, s₀),
      let r := yRep x.2
      AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 r.1 r.2.1 r.2.2) i ∧
      atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 r.1 r.2.1 r.2.2) i =
        (O x.1.1 x.1.2).phiY i₀ i (coord0 x) := by
    filter_upwards [(continuousAt_fst.prodMk continuousAt_const).eventually (hRel.open_base.mem_nhds hp_c),
      continuousAt_snd.eventually ((hV1o.prod hV2o).mem_nhds ⟨hs1, hs2⟩),
      hψ_cont.eventually hEv_i₀, hPair_cont.eventually ((hRel.overlap_open i₀ i).mem_nhds hOv0)]
      with x hxP hxV hxi₀ hxov
    have hAt := hRel.atlas (x.1, 0) hxP
    have htr := hAt.2.2.2.2.2.2.1 _ i₀ i _ hxi₀ hxov.2
    have hEq := s32b0_atlasCoord_of_atlasSame hAt (hSame_loc x hxP hxV) htr.1
    exact ⟨hEq.1, hEq.2.trans htr.2.symm⟩
  refine ⟨hEv_both.mono fun _ h => h.1, ?_⟩
  have hT_cont : ContinuousAt (fun q : H1PassiveParameterV1 k × P9Pt => (O q.1.1 q.1.2).phiY i₀ i q.2)
      (p_c, coord0 (p_c, s₀)) :=
    (hRel.transition_an i₀ i (p_c, coord0 (p_c, s₀)) hOv0).continuousAt
  have hComp_cont : ContinuousAt (fun x : H1PassiveParameterV1 k × SkyY =>
      (O x.1.1 x.1.2).phiY i₀ i (coord0 x)) (p_c, s₀) :=
    ContinuousAt.comp (g := fun q : H1PassiveParameterV1 k × P9Pt => (O q.1.1 q.1.2).phiY i₀ i q.2)
      (f := fun x : H1PassiveParameterV1 k × SkyY => (x.1, coord0 x)) hT_cont hPair_cont
  exact hComp_cont.congr (hEv_both.mono fun _ h => h.2.symm)

private def s32b0_Kchart {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (p_c : H1PassiveParameterV1 k) (i : ι) : Set SkyY :=
  let σ := (O p_c.1 p_c.2).modPatch i
  (fun v : H3ModQ => yPt σ.1 σ.2 (v 0, v 1)) '' {v : H3ModQ | ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i}

private lemma s32b0_Kchart_props {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {p_c : H1PassiveParameterV1 k} (hp_param : p_c ∈ F.param) (hp_core : (p_c, (0 : MPt)) ∈ F.base.pointCore) :
    (∀ i, IsClosed (s32b0_Kchart F p_c i)) ∧ (Set.univ ⊆ ⋃ i : ι, s32b0_Kchart F p_c i) ∧
    (∀ i s, s ∈ s32b0_Kchart F p_c i →
      let r := yRep s
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i ∧
      ∃ v : H3ModQ,
        P1P1Same r.1 r.2.1 r.2.2 ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (v 0, v 1) ∧
        ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i) := by
  have hO := F.base.fibre p_c (F.param_subset hp_param)
  have hAt := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSky := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hStd := F.base.locally_standard (p_c, 0) (F.base.pointCore_subset hp_core)
  refine ⟨fun i => ?_, fun s _ => ?_, fun i s hs => ?_⟩
  · have hFib_c : IsCompact {v : H3ModQ | ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i} := by
      have hClosed : IsClosed (({(p_c, (0 : MPt))} : Set (H1PassivePointV1 k)) ×ˢ (Set.univ : Set H3ModQ)) :=
        isClosed_singleton.prod isClosed_univ
      have hInter : IsCompact (F.base.labelledCore i ∩ ({(p_c, (0 : MPt))} ×ˢ Set.univ)) :=
        (F.base.labelledCore_compact i).inter_right hClosed
      have hEq : Prod.snd '' (F.base.labelledCore i ∩ ({(p_c, (0 : MPt))} ×ˢ Set.univ)) =
          {v : H3ModQ | ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i} := by
        ext v; simp
      rw [← hEq]; exact hInter.image continuous_snd
    have hCont : Continuous (fun v : H3ModQ => yPt ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (v 0, v 1)) :=
      (yPt_cont _ _).comp ((continuous_apply 0).prodMk (continuous_apply 1))
    exact (hFib_c.image hCont).isClosed
  · let r := yRep s
    obtain ⟨i, v, hP1, hv⟩ := F.base.whole_sky (p_c, 0) hp_core r.1 r.2.1 r.2.2
    refine Set.mem_iUnion.mpr ⟨i, v, hv, ?_⟩
    have heq : yPt ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (v 0, v 1) =
        yPt r.1 r.2.1 r.2.2 :=
      (Prod.ext (s2Pt_eq_of_P1Same hP1.1) (s2Pt_eq_of_P1Same hP1.2)).symm
    dsimp only; rw [heq]; exact Prod.ext (s2Pt_s2Rep s.1) (s2Pt_s2Rep s.2)
  · rcases hs with ⟨v, hv, rfl⟩
    let σ := (O p_c.1 p_c.2).modPatch i
    let s := yPt σ.1 σ.2 (v 0, v 1)
    have hDom : ((v 0, v 1), (1 : ℂ)) ∈ (O p_c.1 p_c.2).modDom 0 i := (F.base.labelledCore_actual i _ hv).2
    have hIn_v : AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (v 0, v 1)) i :=
      ((hStd.2.1 i (v 0, v 1) 1).mp hDom).2
    have heq : yPt (yRep s).1 (yRep s).2.1 (yRep s).2.2 = yPt σ.1 σ.2 (v 0, v 1) :=
      Prod.ext (s2Pt_s2Rep s.1) (s2Pt_s2Rep s.2)
    have hP1 : P1P1Same (yRep s).1 (yRep s).2.1 (yRep s).2.2 σ.1 σ.2 (v 0, v 1) :=
      ⟨P1Same_of_s2Pt_eq (congrArg Prod.fst heq), P1Same_of_s2Pt_eq (congrArg Prod.snd heq)⟩
    have hSame := hSky.1 _ _ _ _ _ _ hP1
    exact ⟨(s32b0_atlasCoord_of_atlasSame hAt (s32b0_atlasSame_symm hAt hSame) hIn_v).1, v, hP1, hv⟩

/-! ### Section 3: Sky Homeomorphisms `ψ_sky, ψ_sky_bar` -/

private def s32b0_skyMap {ι : Type} (O₁ O₂ : IndependentOperatorTuple ι)
    (J : CalibratedAffineHom ι ι) (s : SkyY) : SkyY :=
  open scoped Classical in
  let C₁ := opToCalibratedAffine O₁
  let C₂bar := conjCalibratedAffineTuple (opToCalibratedAffine O₂)
  let r := yRep s
  if h : ∃ t : SkyY,
      let rt := yRep t
      AtlasMapsTo C₁.O C₁.phi C₂bar.O C₂bar.phi J.Vsrc J.f
        (O₁.Q 0 r.1 r.2.1 r.2.2) (conjAtlasPt (O₂.Q 0 rt.1 rt.2.1 rt.2.2)) then
    h.choose
  else s

private lemma s32b0_skyMap_spec {ι : Type}
    (O₁ O₂ : IndependentOperatorTuple ι) (Λ₁ Λ₂ : ℂ)
    (hO₁ : IsIndependentOperatorObjectV2 Λ₁ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ₂ O₂)
    (J : CalibratedAffineHom ι ι)
    (hJ : IsCalibratedAffineComparison (opToCalibratedAffine O₁)
      (conjCalibratedAffineTuple (opToCalibratedAffine O₂)) J) :
    (∀ s : SkyY,
      let r := yRep s; let rt := yRep (s32b0_skyMap O₁ O₂ J s)
      AtlasMapsTo (opToCalibratedAffine O₁).O (opToCalibratedAffine O₁).phi
        (conjCalibratedAffineTuple (opToCalibratedAffine O₂)).O
        (conjCalibratedAffineTuple (opToCalibratedAffine O₂)).phi J.Vsrc J.f
        (O₁.Q 0 r.1 r.2.1 r.2.2) (conjAtlasPt (O₂.Q 0 rt.1 rt.2.1 rt.2.2))) ∧
    (∀ s t : SkyY,
      let r := yRep s; let rt := yRep t
      AtlasMapsTo (opToCalibratedAffine O₁).O (opToCalibratedAffine O₁).phi
        (conjCalibratedAffineTuple (opToCalibratedAffine O₂)).O
        (conjCalibratedAffineTuple (opToCalibratedAffine O₂)).phi J.Vsrc J.f
        (O₁.Q 0 r.1 r.2.1 r.2.2) (conjAtlasPt (O₂.Q 0 rt.1 rt.2.1 rt.2.2)) →
      t = s32b0_skyMap O₁ O₂ J s) := by
  let C₁ := opToCalibratedAffine O₁; let C₂ := opToCalibratedAffine O₂
  let C₂bar := conjCalibratedAffineTuple C₂
  have hAt₁ := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt₂ := hO₂.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSky₂ := hO₂.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  obtain ⟨r1, r2, hR⟩ := hJ.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
  have hEx : ∀ s : SkyY, ∃ t : SkyY,
      let r := yRep s; let rt := yRep t
      AtlasMapsTo C₁.O C₁.phi C₂bar.O C₂bar.phi J.Vsrc J.f
        (O₁.Q 0 r.1 r.2.1 r.2.2) (conjAtlasPt (O₂.Q 0 rt.1 rt.2.1 rt.2.2)) := fun s => by
    let r := yRep s
    let a' := (r1 r.1 r.2.2.1).1; let b' := (r2 r.2.1 r.2.2.2).1
    let z' := ((r1 r.1 r.2.2.1).2, (r2 r.2.1 r.2.2.2).2)
    let t : SkyY := yConj (yPt a' b' z')
    refine ⟨t, ?_⟩
    have hM0 := (hR r.1 r.2.1 r.2.2).1; rw [hJ.2.1] at hM0
    have hP1 : P1P1Same b' a' (conjAngular z') (yRep t).1 (yRep t).2.1 (yRep t).2.2 := by
      have heq : yPt b' a' (conjAngular z') = yPt (yRep t).1 (yRep t).2.1 (yRep t).2.2 := by
        rw [← yConj_yPt]; exact (Prod.ext (s2Pt_s2Rep t.1) (s2Pt_s2Rep t.2)).symm
      exact ⟨P1Same_of_s2Pt_eq (congrArg Prod.fst heq), P1Same_of_s2Pt_eq (congrArg Prod.snd heq)⟩
    have hQ2_same := hSky₂.1 b' a' (conjAngular z') _ _ _ hP1
    have hsig0 : LorentzWavePair.sigma (0 : MPt) = 0 := by
      funext l; fin_cases l <;> simp [LorentzWavePair.sigma]
    have hBar_same : AtlasSame C₂bar.O C₂bar.phi (C₂bar.Q 0 a' b' z')
        (conjAtlasPt (O₂.Q 0 (yRep t).1 (yRep t).2.1 (yRep t).2.2)) :=
      (s32b0_atlasSame_conj_iff C₂ _ _).mpr (by
        simpa [C₂bar, conjCalibratedAffineTuple, conjAtlasPt, C₂, opToCalibratedAffine,
          hsig0, s32b0_conjVec_invol] using hQ2_same)
    obtain ⟨p₀, hS1, hV, hS2⟩ := hM0
    refine ⟨p₀, hS1, hV, (s32b0_atlasSame_conj_iff C₂ _ _).mpr ?_⟩
    exact s32b0_atlasSame_trans hAt₂ ((s32b0_atlasSame_conj_iff C₂ _ _).mp hS2)
      ((s32b0_atlasSame_conj_iff C₂ _ _).mp hBar_same)
  have hProp : ∀ s : SkyY,
      let r := yRep s; let rt := yRep (s32b0_skyMap O₁ O₂ J s)
      AtlasMapsTo C₁.O C₁.phi C₂bar.O C₂bar.phi J.Vsrc J.f
        (O₁.Q 0 r.1 r.2.1 r.2.2) (conjAtlasPt (O₂.Q 0 rt.1 rt.2.1 rt.2.2)) := fun s => by
    unfold s32b0_skyMap; dsimp only; split_ifs with h
    · exact h.choose_spec
    · exact (h (hEx s)).elim
  refine ⟨hProp, fun s t hMt => ?_⟩
  obtain ⟨p₁, hS1, hV1, hT1⟩ := hMt
  obtain ⟨p₂, hS2, hV2, hT2⟩ := hProp s
  have hP12 : AtlasSame C₁.O C₁.phi p₁ p₂ := s32b0_atlasSame_trans hAt₁ (s32b0_atlasSame_symm hAt₁ hS1) hS2
  have hF12 : AtlasSame C₂bar.O C₂bar.phi (J.f p₁) (J.f p₂) := hJ.2.2.2.2.2.1.1 p₁ p₂ hV1 hV2 hP12
  have hQ2 := s32b0_atlasSame_trans hAt₂
    (s32b0_atlasSame_symm hAt₂ ((s32b0_atlasSame_conj_iff C₂ _ _).mp hT1))
    (s32b0_atlasSame_trans hAt₂ ((s32b0_atlasSame_conj_iff C₂ _ _).mp hF12)
      ((s32b0_atlasSame_conj_iff C₂ _ _).mp hT2))
  simp only [conjAtlasPt, s32b0_conjVec_invol] at hQ2
  have hp1 := hSky₂.2.1.1 _ _ _ _ _ _ hQ2
  have heq : yPt (yRep t).1 (yRep t).2.1 (yRep t).2.2 =
      yPt (yRep (s32b0_skyMap O₁ O₂ J s)).1 (yRep (s32b0_skyMap O₁ O₂ J s)).2.1
        (yRep (s32b0_skyMap O₁ O₂ J s)).2.2 :=
    Prod.ext (s2Pt_eq_of_P1Same hp1.1) (s2Pt_eq_of_P1Same hp1.2)
  simpa [yPt, yRep, s2Pt_s2Rep] using heq

private lemma s32b0_skyMap_cont {k : ℕ} {ι : Type}
    {B : Set (H1PassiveParameterV1 k)} {P : Set (H1PassivePointV1 k)}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (hRel : H1RelativeContactSkyCoordinatesV1 B P
      (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O))
    {p₁ p₂ : H1PassiveParameterV1 k} (hp₁ : (p₁, (0 : MPt)) ∈ P) (hp₂ : (p₂, (0 : MPt)) ∈ P)
    {Λ₁ Λ₂ : ℂ} (hO₁ : IsIndependentOperatorObjectV2 Λ₁ (O p₁.1 p₁.2))
    (hO₂ : IsIndependentOperatorObjectV2 Λ₂ (O p₂.1 p₂.2))
    (J : CalibratedAffineHom ι ι)
    (hJ : IsCalibratedAffineComparison (opToCalibratedAffine (O p₁.1 p₁.2))
      (conjCalibratedAffineTuple (opToCalibratedAffine (O p₂.1 p₂.2))) J) :
    Continuous (s32b0_skyMap (O p₁.1 p₁.2) (O p₂.1 p₂.2) J) := by
  let O₁ := O p₁.1 p₁.2; let O₂ := O p₂.1 p₂.2
  let C₁ := opToCalibratedAffine O₁; let C₂ := opToCalibratedAffine O₂
  let C₂bar := conjCalibratedAffineTuple C₂
  let ψ := s32b0_skyMap O₁ O₂ J
  have hAt₁ := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt₂ := hO₂.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSpec := s32b0_skyMap_spec O₁ O₂ Λ₁ Λ₂ hO₁ hO₂ J hJ
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  by_contra hNot; push Not at hNot
  obtain ⟨ε, hε, hBad⟩ := hNot
  choose sn hsn_dist hsn_far using fun n : ℕ => hBad (1 / (n + 1 : ℝ)) (by positivity)
  have hsn_lim : Tendsto sn atTop (𝓝 s₀) :=
    Metric.tendsto_atTop.mpr fun δ hδ => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => (hsn_dist n).trans_le (le_trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)) (le_of_lt hN))⟩
  obtain ⟨t, _, φ, hφ_mono, htn_lim⟩ := y_compact.tendsto_subseq (fun n => Set.mem_univ (ψ (sn n)))
  have hsn'_lim : Tendsto (sn ∘ φ) atTop (𝓝 s₀) := hsn_lim.comp hφ_mono.tendsto_atTop
  obtain ⟨p_s, hS_s, hV_s, _⟩ := hSpec.1 s₀
  let i := p_s.1
  have hCont_s := s32b0_moving_sky_cont hRel hp₁ i s₀ hS_s.1
  have hy_lim : Tendsto (fun n =>
      let r := yRep (sn (φ n))
      atlasCoord O₁.phiY (O₁.Q 0 r.1 r.2.1 r.2.2) i) atTop (𝓝 p_s.2) := by
    rw [← hS_s.2]; exact hCont_s.2.tendsto.comp (tendsto_const_nhds.prodMk_nhds hsn'_lim)
  have hIn_sn : ∀ᶠ n in atTop,
      AtlasInChart O₁.OY (O₁.Q 0 (yRep (sn (φ n))).1 (yRep (sn (φ n))).2.1 (yRep (sn (φ n))).2.2) i :=
    (tendsto_const_nhds.prodMk_nhds hsn'_lim).eventually hCont_s.1
  obtain ⟨j', hHol_j'⟩ := hJ.2.2.2.2.2.1.2 p_s hV_s
  let j := (O₂.Q 0 (yRep t).1 (yRep t).2.1 (yRep t).2.2).1
  have hIn_t : AtlasInChart O₂.OY (O₂.Q 0 (yRep t).1 (yRep t).2.1 (yRep t).2.2) j :=
    (hO₂.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
  let u_t := atlasCoord O₂.phiY (O₂.Q 0 (yRep t).1 (yRep t).2.1 (yRep t).2.2) j
  have hCont_t := s32b0_moving_sky_cont hRel hp₂ j t hIn_t
  have hu_lim : Tendsto (fun n =>
      let rt := yRep (ψ (sn (φ n)))
      atlasCoord O₂.phiY (O₂.Q 0 rt.1 rt.2.1 rt.2.2) j) atTop (𝓝 u_t) :=
    hCont_t.2.tendsto.comp (tendsto_const_nhds.prodMk_nhds htn_lim)
  have hIn_tn : ∀ᶠ n in atTop,
      AtlasInChart O₂.OY (O₂.Q 0 (yRep (ψ (sn (φ n)))).1 (yRep (ψ (sn (φ n)))).2.1 (yRep (ψ (sn (φ n)))).2.2) j :=
    (tendsto_const_nhds.prodMk_nhds htn_lim).eventually hCont_t.1
  have hEv_V : ∀ᶠ n in atTop,
      atlasCoord O₁.phiY (O₁.Q 0 (yRep (sn (φ n))).1 (yRep (sn (φ n))).2.1 (yRep (sn (φ n))).2.2) i ∈ J.Vsrc i :=
    hy_lim.eventually ((hJ.2.2.2.1.1 i).1.mem_nhds hV_s)
  have hEv_j' : ∀ᶠ n in atTop,
      AtlasInChart C₂bar.O (J.f (i, atlasCoord O₁.phiY
        (O₁.Q 0 (yRep (sn (φ n))).1 (yRep (sn (φ n))).2.1 (yRep (sn (φ n))).2.2) i)) j' :=
    hy_lim.eventually hHol_j'.1
  have hw_lim : Tendsto (fun n =>
      conjVec (atlasCoord C₂bar.phi (J.f (i, atlasCoord O₁.phiY
        (O₁.Q 0 (yRep (sn (φ n))).1 (yRep (sn (φ n))).2.1 (yRep (sn (φ n))).2.2) i)) j')) atTop
      (𝓝 (conjVec (atlasCoord C₂bar.phi (J.f p_s) j'))) :=
    s32b0_conjVec_cont.continuousAt.tendsto.comp (hHol_j'.2.continuousAt.tendsto.comp hy_lim)
  have hEv_ov : ∀ᶠ n in atTop,
      let yn := atlasCoord O₁.phiY (O₁.Q 0 (yRep (sn (φ n))).1 (yRep (sn (φ n))).2.1 (yRep (sn (φ n))).2.2) i
      let wn := conjVec (atlasCoord C₂bar.phi (J.f (i, yn)) j')
      let un := atlasCoord O₂.phiY (O₂.Q 0 (yRep (ψ (sn (φ n)))).1 (yRep (ψ (sn (φ n)))).2.1 (yRep (ψ (sn (φ n)))).2.2) j
      wn ∈ O₂.OY j' j ∧ O₂.phiY j' j wn = un := by
    filter_upwards [hIn_sn, hIn_tn, hEv_V, hEv_j'] with n h1 h2 h3 h4
    obtain ⟨qn, hSqn, hVqn, hTqn⟩ := hSpec.1 (sn (φ n))
    have hSame1 := s32b0_atlasSame_trans hAt₁ (s32b0_atlasSame_symm hAt₁ (s32b0_atlasSame_coord h1)) hSqn
    have hF1 := hJ.2.2.2.2.2.1.1 _ qn h3 hVqn hSame1
    have hF2 := s32b0_atlasSame_trans hAt₂
      (s32b0_atlasSame_symm hAt₂ ((s32b0_atlasSame_conj_iff C₂ _ _).mp (s32b0_atlasSame_coord h4)))
      (s32b0_atlasSame_trans hAt₂ ((s32b0_atlasSame_conj_iff C₂ _ _).mp hF1)
        ((s32b0_atlasSame_conj_iff C₂ _ _).mp hTqn))
    simp only [conjAtlasPt, s32b0_conjVec_invol] at hF2
    exact s32b0_atlasSame_trans hAt₂ hF2 (s32b0_atlasSame_coord h2)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hEv_ov
  have hw0_in : conjVec (atlasCoord C₂bar.phi (J.f p_s) j') ∈ O₂.UY j' := by
    simpa [C₂bar, C₂, opToCalibratedAffine, conjCalibratedAffineTuple, atlasCoord, s32b0_conjVec_invol] using
      (hAt₂.2.1 j' _).2 (hAt₂.2.2.2.2.1 _ j' hHol_j'.1.self_of_nhds)
  have hu_in : u_t ∈ O₂.UY j := (hAt₂.2.1 j _).2 (hAt₂.2.2.2.2.1 _ j hIn_t)
  have hHaus : AtlasSame C₂.O C₂.phi (j', conjVec (atlasCoord C₂bar.phi (J.f p_s) j')) (j, u_t) :=
    hAt₂.2.2.2.2.2.2.2 j' j _ hw0_in u_t hu_in
      ⟨fun m => conjVec (atlasCoord C₂bar.phi (J.f (i, atlasCoord O₁.phiY
          (O₁.Q 0 (yRep (sn (φ (m + N0)))).1 (yRep (sn (φ (m + N0)))).2.1 (yRep (sn (φ (m + N0)))).2.2) i)) j'),
        fun m => (hN0 (m + N0) (Nat.le_add_left N0 m)).1,
        hw_lim.comp (tendsto_add_atTop_nat N0),
        (hu_lim.comp (tendsto_add_atTop_nat N0)).congr fun m => (hN0 (m + N0) (Nat.le_add_left N0 m)).2.symm⟩
  have hMt : AtlasMapsTo C₁.O C₁.phi C₂bar.O C₂bar.phi J.Vsrc J.f
      (O₁.Q 0 (yRep s₀).1 (yRep s₀).2.1 (yRep s₀).2.2)
      (conjAtlasPt (O₂.Q 0 (yRep t).1 (yRep t).2.1 (yRep t).2.2)) := by
    refine ⟨p_s, hS_s, hV_s, (s32b0_atlasSame_conj_iff C₂ _ _).mpr ?_⟩
    have h1 := (s32b0_atlasSame_conj_iff C₂ _ _).mp (s32b0_atlasSame_coord hHol_j'.1.self_of_nhds)
    have h1' : AtlasSame C₂.O C₂.phi (conjAtlasPt (J.f p_s)) (j', conjVec (atlasCoord C₂bar.phi (J.f p_s) j')) := h1
    have h3 := s32b0_atlasSame_symm hAt₂ (s32b0_atlasSame_coord hIn_t)
    simpa [conjAtlasPt, s32b0_conjVec_invol] using s32b0_atlasSame_trans hAt₂ h1' (s32b0_atlasSame_trans hAt₂ hHaus h3)
  have ht_eq : t = ψ s₀ := hSpec.2 s₀ t hMt
  rw [ht_eq] at htn_lim
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htn_lim ε hε
  have hm0 := hm m le_rfl
  dsimp only [Function.comp_apply, ψ, O₁, O₂] at hm0
  linarith [hm0, hsn_far (φ m)]

private lemma s32b0_skyMap_inv {ι : Type}
    (O₁ O₂ : IndependentOperatorTuple ι) (Λ₁ Λ₂ : ℂ)
    (hO₁ : IsIndependentOperatorObjectV2 Λ₁ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ₂ O₂)
    (J₁ J₂ : CalibratedAffineHom ι ι)
    (hJ₁ : IsCalibratedAffineComparison (opToCalibratedAffine O₁)
      (conjCalibratedAffineTuple (opToCalibratedAffine O₂)) J₁)
    (hJ₂ : IsCalibratedAffineComparison (opToCalibratedAffine O₂)
      (conjCalibratedAffineTuple (opToCalibratedAffine O₁)) J₂)
    (hJ₂_conj : IsCalibratedAffineComparison (conjCalibratedAffineTuple (opToCalibratedAffine O₂))
      (opToCalibratedAffine O₁) (conjCalibratedAffineHom J₂))
    (hGerm : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₁)
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O₂)) J₁ (conjCalibratedAffineHom J₂))
      (idCalibratedAffineHom (opToCalibratedAffine O₁))) :
    ∀ s : SkyY, s32b0_skyMap O₂ O₁ J₂ (s32b0_skyMap O₁ O₂ J₁ s) = s := by
  let C₁ := opToCalibratedAffine O₁; let C₂ := opToCalibratedAffine O₂
  let C₂bar := conjCalibratedAffineTuple C₂
  let J_rev := conjCalibratedAffineHom J₂
  have hAt₁ := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt₂ := hO₂.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSky₁ := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hSpec1 := (s32b0_skyMap_spec O₁ O₂ Λ₁ Λ₂ hO₁ hO₂ J₁ hJ₁).1
  have hSpec2 := (s32b0_skyMap_spec O₂ O₁ Λ₂ Λ₁ hO₂ hO₁ J₂ hJ₂).1
  intro s
  let t := s32b0_skyMap O₁ O₂ J₁ s
  let s' := s32b0_skyMap O₂ O₁ J₂ t
  obtain ⟨p1, hSp1, hVp1, hTp1⟩ := hSpec1 s
  have hM2' := s32b0_atlasMapsTo_conj C₂ (conjCalibratedAffineTuple C₁) J₂ (hSpec2 t)
  obtain ⟨q2, hSq2, hVq2, hTq2⟩ := hM2'
  have hQ12 : AtlasSame C₂bar.O C₂bar.phi (J₁.f p1) q2 :=
    (s32b0_atlasSame_conj_iff C₂ _ _).mpr (s32b0_atlasSame_trans hAt₂
      ((s32b0_atlasSame_conj_iff C₂ _ _).mp hTp1)
      ((s32b0_atlasSame_conj_iff C₂ _ _).mp hSq2))
  have hEx_k : ∃ k : ι, AtlasInChart C₂bar.O (J₁.f p1) k ∧ atlasCoord C₂bar.phi (J₁.f p1) k ∈ J_rev.Vsrc k :=
    ⟨q2.1, hQ12.1, by simpa [atlasCoord, hQ12.2] using hVq2⟩
  have hp1_comp : p1.2 ∈ (h4CompAffHom C₂bar J₁ J_rev).Vsrc p1.1 := ⟨hVp1, hEx_k⟩
  let k0 := hEx_k.choose
  have hk0_in : AtlasInChart C₂bar.O (J₁.f p1) k0 := hEx_k.choose_spec.1
  have hk0_V : atlasCoord C₂bar.phi (J₁.f p1) k0 ∈ J_rev.Vsrc k0 := hEx_k.choose_spec.2
  have hk0_q2 : AtlasSame C₂bar.O C₂bar.phi (k0, atlasCoord C₂bar.phi (J₁.f p1) k0) q2 :=
    (s32b0_atlasSame_conj_iff C₂ _ _).mpr (s32b0_atlasSame_trans hAt₂
      (s32b0_atlasSame_symm hAt₂ ((s32b0_atlasSame_conj_iff C₂ _ _).mp (s32b0_atlasSame_coord hk0_in)))
      ((s32b0_atlasSame_conj_iff C₂ _ _).mp hQ12))
  have hF_comp : (h4CompAffHom C₂bar J₁ J_rev).f p1 = J_rev.f (k0, atlasCoord C₂bar.phi (J₁.f p1) k0) := by
    dsimp only [h4CompAffHom]; split_ifs; rfl
  have hF_same : AtlasSame C₁.O C₁.phi ((h4CompAffHom C₂bar J₁ J_rev).f p1)
      (O₁.Q 0 (yRep s').1 (yRep s').2.1 (yRep s').2.2) := by
    rw [hF_comp]
    have h1 := hJ₂_conj.2.2.2.2.2.1.1 _ q2 hk0_V hVq2 hk0_q2
    have h2 : AtlasSame C₁.O C₁.phi (J_rev.f q2) (O₁.Q 0 (yRep s').1 (yRep s').2.1 (yRep s').2.2) := by
      have h2' := (s32b0_atlasSame_conj_iff C₁ _ _).mp
        ((s32b0_atlasSame_conj_iff (conjCalibratedAffineTuple C₁) _ _).mp hTq2)
      simpa [J_rev, conjAtlasPt, s32b0_conjVec_invol] using h2'
    exact s32b0_atlasSame_trans hAt₁ h1 h2
  have hCompMaps : AtlasMapsTo C₁.O C₁.phi C₁.O C₁.phi
      (h4CompAffHom C₂bar J₁ J_rev).Vsrc (h4CompAffHom C₂bar J₁ J_rev).f
      (O₁.Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2)
      (O₁.Q 0 (yRep s').1 (yRep s').2.1 (yRep s').2.2) :=
    ⟨p1, hSp1, hp1_comp, hF_same⟩
  obtain ⟨_, W, hW, _, hGerm_iff, _⟩ := hGerm
  have hInW : AtlasIn C₁.O C₁.phi W (O₁.Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2) :=
    hW.2 _ ⟨(yRep s).1, (yRep s).2.1, (yRep s).2.2, rfl⟩
  have hIdMaps := (hGerm_iff _ _ hInW).mp hCompMaps
  obtain ⟨r0, hSr0, _, hTr0⟩ := hIdMaps
  have hSS' : AtlasSame C₁.O C₁.phi (O₁.Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2)
      (O₁.Q 0 (yRep s').1 (yRep s').2.1 (yRep s').2.2) :=
    s32b0_atlasSame_trans hAt₁ hSr0 hTr0
  have hp1 := hSky₁.2.1.1 _ _ _ _ _ _ hSS'
  have heq : yPt (yRep s').1 (yRep s').2.1 (yRep s').2.2 = yPt (yRep s).1 (yRep s).2.1 (yRep s).2.2 :=
    (Prod.ext (s2Pt_eq_of_P1Same hp1.1) (s2Pt_eq_of_P1Same hp1.2)).symm
  simpa [yPt, yRep, s2Pt_s2Rep] using heq

/-! ### Section 4: Relative-Hausdorffness Sky Overlap Limit & Main Theorem -/

private lemma s32b0_sky_overlap_limit {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {P_sky : Set (H1PassivePointV1 k)}
    (hRel : H1RelativeContactSkyCoordinatesV1 F.param P_sky
      (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O))
    (Ω_u : Set (H1PassiveParameterV1 k)) (hΩ_u_o : IsOpen Ω_u) (hΩ_u_sub : Ω_u ⊆ F.param)
    (cap : H1PassiveParameterV1 k → ι → Set P9Pt)
    (hRelHaus : ∀ (i j : ι) (p : H1PassiveParameterV1 k), p ∈ Ω_u →
      ∀ (y₁ : P9Pt), y₁ ∈ cap p i →
      ∀ (y₂ : P9Pt), y₂ ∈ cap p j →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_u ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
        Filter.Tendsto ps Filter.atTop (nhds p) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂)
    (p_c : H1PassiveParameterV1 k) (hp_c : p_c ∈ Ω_u) (hp_cP : (p_c, (0 : MPt)) ∈ P_sky)
    (hKeep : ∀ (i : ι) (b c : Bool) (w : ℂ × ℂ),
      let q := (O p_c.1 p_c.2).Q 0 b c w
      AtlasInChart (O p_c.1 p_c.2).OY q i →
      atlasCoord (O p_c.1 p_c.2).phiY q i ∈ cap p_c i)
    (i₁ i₂ : ι) (K₁ K₂ W_ov : Set P9Pt)
    (hK₁c : IsCompact K₁) (hK₁sub : K₁ ⊆ cap p_c i₁)
    (hK₂c : IsCompact K₂) (hK₂sub : K₂ ⊆ cap p_c i₂)
    (hWov : IsOpen W_ov)
    (hSky_in : ∀ s : SkyY,
      let r := yRep s
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₁ →
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₂ →
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₁ ∈ K₁ →
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₂ ∈ K₂ →
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₁ ∈ W_ov) :
    ∃ Ω_ov : Set (H1PassiveParameterV1 k),
      IsOpen Ω_ov ∧ p_c ∈ Ω_ov ∧ Ω_ov ⊆ Ω_u ∧
      ∀ p ∈ Ω_ov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ →
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ K₁ →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ ∈ K₂ →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ W_ov := by
  by_contra hNo
  have hBall : ∀ n : ℕ, ∃ p ∈ Ω_u ∩ Metric.ball p_c (1 / (n + 1 : ℝ)),
      ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∧
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ K₁ ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ ∈ K₂ ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∉ W_ov := fun n => by
    by_contra hAll
    push Not at hAll
    exact hNo ⟨Ω_u ∩ Metric.ball p_c (1 / (n + 1 : ℝ)), hΩ_u_o.inter Metric.isOpen_ball,
      ⟨hp_c, Metric.mem_ball_self (by positivity)⟩, fun _ h => h.1, hAll⟩
  choose pn hpn ab1n ab2n zn hIn1n hIn2n hK1n hK2n hNotWn using hBall
  let sn : ℕ → SkyY := fun n => yPt (ab1n n) (ab2n n) (zn n)
  let y1n : ℕ → P9Pt := fun n => atlasCoord (O (pn n).1 (pn n).2).phiY ((O (pn n).1 (pn n).2).Q 0 (ab1n n) (ab2n n) (zn n)) i₁
  let y2n : ℕ → P9Pt := fun n => atlasCoord (O (pn n).1 (pn n).2).phiY ((O (pn n).1 (pn n).2).Q 0 (ab1n n) (ab2n n) (zn n)) i₂
  have hpn_lim : Tendsto pn atTop (𝓝 p_c) :=
    Metric.tendsto_atTop.mpr fun δ hδ => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => (Metric.mem_ball.mp (hpn n).2).trans_le
        (le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) (le_of_lt hN))⟩
  have hProd_c : IsCompact ((Set.univ : Set SkyY) ×ˢ (K₁ ×ˢ K₂)) := y_compact.prod (hK₁c.prod hK₂c)
  obtain ⟨⟨s, y₁, y₂⟩, ⟨_, hy₁K, hy₂K⟩, φ, hφ_mono, hLim⟩ :=
    hProd_c.tendsto_subseq (x := fun n => (sn n, (y1n n, y2n n))) (fun n => ⟨Set.mem_univ (sn n), hK1n n, hK2n n⟩)
  have hpn'_lim : Tendsto (pn ∘ φ) atTop (𝓝 p_c) := hpn_lim.comp hφ_mono.tendsto_atTop
  have hsn'_lim : Tendsto (sn ∘ φ) atTop (𝓝 s) := (continuous_fst.continuousAt.tendsto).comp hLim
  have hy1'_lim : Tendsto (y1n ∘ φ) atTop (𝓝 y₁) := ((continuous_fst.comp continuous_snd).continuousAt.tendsto).comp hLim
  have hy2'_lim : Tendsto (y2n ∘ φ) atTop (𝓝 y₂) := ((continuous_snd.comp continuous_snd).continuousAt.tendsto).comp hLim
  have hO_c := F.base.fibre p_c (F.param_subset (hΩ_u_sub hp_c))
  have hAt_c := hO_c.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  let j := ((O p_c.1 p_c.2).Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2).1
  have hIn_j : AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2) j :=
    (hO_c.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
  have hCont_j := s32b0_moving_sky_cont hRel hp_cP j s hIn_j
  let w_c := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2) j
  have hw_lim : Tendsto (fun m =>
      let p := pn (φ m); let r := yRep (sn (φ m))
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 r.1 r.2.1 r.2.2) j) atTop (𝓝 w_c) :=
    hCont_j.2.tendsto.comp (hpn'_lim.prodMk_nhds hsn'_lim)
  have hEv_j : ∀ᶠ m in atTop,
      let p := pn (φ m); let r := yRep (sn (φ m))
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 r.1 r.2.1 r.2.2) j :=
    (hpn'_lim.prodMk_nhds hsn'_lim).eventually hCont_j.1
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hEv_j
  have hLink : ∀ m, let idx := φ (m + N0); let p := pn idx; let r := yRep (sn idx)
      let wm := atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 r.1 r.2.1 r.2.2) j
      (wm ∈ (O p.1 p.2).OY j i₁ ∧ (O p.1 p.2).phiY j i₁ wm = y1n idx) ∧
      (wm ∈ (O p.1 p.2).OY j i₂ ∧ (O p.1 p.2).phiY j i₂ wm = y2n idx) := fun m => by
    let idx := φ (m + N0); let p := pn idx; let r := yRep (sn idx)
    have hOp := F.base.fibre p (F.param_subset (hΩ_u_sub (hpn idx).1))
    have hAtp := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hSkyp := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
    have heq : yPt r.1 r.2.1 r.2.2 = yPt (ab1n idx) (ab2n idx) (zn idx) :=
      Prod.ext (s2Pt_s2Rep (sn idx).1) (s2Pt_s2Rep (sn idx).2)
    have hP1 : P1P1Same r.1 r.2.1 r.2.2 (ab1n idx) (ab2n idx) (zn idx) :=
      ⟨P1Same_of_s2Pt_eq (congrArg Prod.fst heq), P1Same_of_s2Pt_eq (congrArg Prod.snd heq)⟩
    have hSame := hSkyp.1 _ _ _ _ _ _ hP1
    have hj_in := hN0 (m + N0) (Nat.le_add_left N0 m)
    have h1 := s32b0_atlasSame_trans hAtp (s32b0_atlasSame_symm hAtp (s32b0_atlasSame_coord hj_in))
      (s32b0_atlasSame_trans hAtp hSame (s32b0_atlasSame_coord (hIn1n idx)))
    have h2 := s32b0_atlasSame_trans hAtp (s32b0_atlasSame_symm hAtp (s32b0_atlasSame_coord hj_in))
      (s32b0_atlasSame_trans hAtp hSame (s32b0_atlasSame_coord (hIn2n idx)))
    exact ⟨h1, h2⟩
  have hwc_in : w_c ∈ cap p_c j :=
    hKeep j (yRep s).1 (yRep s).2.1 (yRep s).2.2 hIn_j
  have hH1 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (j, w_c) (i₁, y₁) :=
    hRelHaus j i₁ p_c hp_c w_c hwc_in y₁ (hK₁sub hy₁K)
      ⟨fun m => pn (φ (m + N0)),
       fun m => let p := pn (φ (m + N0)); let r := yRep (sn (φ (m + N0)))
         atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 r.1 r.2.1 r.2.2) j,
       fun m => ⟨(hpn (φ (m + N0))).1, (hLink m).1.1⟩,
       hpn'_lim.comp (tendsto_add_atTop_nat N0),
       hw_lim.comp (tendsto_add_atTop_nat N0),
       (hy1'_lim.comp (tendsto_add_atTop_nat N0)).congr fun m => (hLink m).1.2.symm⟩
  have hH2 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (j, w_c) (i₂, y₂) :=
    hRelHaus j i₂ p_c hp_c w_c hwc_in y₂ (hK₂sub hy₂K)
      ⟨fun m => pn (φ (m + N0)),
       fun m => let p := pn (φ (m + N0)); let r := yRep (sn (φ (m + N0)))
         atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 r.1 r.2.1 r.2.2) j,
       fun m => ⟨(hpn (φ (m + N0))).1, (hLink m).2.1⟩,
       hpn'_lim.comp (tendsto_add_atTop_nat N0),
       hw_lim.comp (tendsto_add_atTop_nat N0),
       (hy2'_lim.comp (tendsto_add_atTop_nat N0)).congr fun m => (hLink m).2.2.symm⟩
  have hIn1_c := s32b0_atlasSame_trans hAt_c (s32b0_atlasSame_coord hIn_j) hH1
  have hIn2_c := s32b0_atlasSame_trans hAt_c (s32b0_atlasSame_coord hIn_j) hH2
  dsimp only [opToCalibratedAffine] at hIn1_c hIn2_c
  have hy1_W : y₁ ∈ W_ov := by
    have h := hSky_in s hIn1_c.1 hIn2_c.1 (by simpa [atlasCoord, hIn1_c.2] using hy₁K)
      (by simpa [atlasCoord, hIn2_c.2] using hy₂K)
    simpa [atlasCoord, hIn1_c.2] using h
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hy1'_lim.eventually (hWov.mem_nhds hy1_W))
  exact hNotWn (φ m) (hm m le_rfl)

private lemma s32b0_root_ball {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites) {P_sky : Set (H1PassivePointV1 k)}
    (hRel : H1RelativeContactSkyCoordinatesV1 F.param P_sky (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O))
    (Ω_u : Set (H1PassiveParameterV1 k)) (hΩ_u_o : IsOpen Ω_u) (hΩ_u_sub : Ω_u ⊆ F.param)
    (cap : H1PassiveParameterV1 k → ι → Set P9Pt)
    (hRelHaus : ∀ (i j : ι) (p : H1PassiveParameterV1 k), p ∈ Ω_u →
      ∀ (y₁ : P9Pt), y₁ ∈ cap p i → ∀ (y₂ : P9Pt), y₂ ∈ cap p j →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt), (∀ m, ps m ∈ Ω_u ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
        Filter.Tendsto ps Filter.atTop (nhds p) ∧ Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂)
    (p_c : H1PassiveParameterV1 k) (hp_c : p_c ∈ Ω_u) (hp_cP : (p_c, (0 : MPt)) ∈ P_sky) (i : ι) (s₀ : SkyY)
    (hKeep : ∀ (i : ι) (b c : Bool) (w : ℂ × ℂ),
      let q := (O p_c.1 p_c.2).Q 0 b c w
      AtlasInChart (O p_c.1 p_c.2).OY q i →
      atlasCoord (O p_c.1 p_c.2).phiY q i ∈ cap p_c i)
    (hIn₀ : AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (yRep s₀).1 (yRep s₀).2.1 (yRep s₀).2.2) i)
    (hLabEx : ∃ v : H3ModQ, P1P1Same (yRep s₀).1 (yRep s₀).2.1 (yRep s₀).2.2
        ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (v 0, v 1) ∧ ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i) :
    let r₀ := yRep s₀; let y₀ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r₀.1 r₀.2.1 r₀.2.2) i
    ∃ (c : α) (Ω_rt : Set (H1PassiveParameterV1 k)) (r_rt : ℝ), F.base.rootAtlas.index c = i ∧
      IsOpen Ω_rt ∧ p_c ∈ Ω_rt ∧ Ω_rt ⊆ Ω_u ∧ 0 < r_rt ∧
      ∀ p ∈ Ω_rt, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ ∀ q : H3ModQ,
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) i →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) i ∈
          Metric.ball y₀ r_rt → q ∈ F.base.rootAtlas.V c := by
  intro r₀ y₀; obtain ⟨v₀, hSv₀, hLab₀⟩ := hLabEx
  obtain ⟨c, hci, hrc⟩ := F.base.rootCore_covers i ((p_c, 0), v₀) hLab₀
  have hXc : (p_c, (0 : MPt)) ∈ F.base.rootAtlas.X c := (F.base.rootCore_actual c hrc).2.1
  have hVc : v₀ ∈ F.base.rootAtlas.V c := (F.base.rootCore_actual c hrc).2.2
  let τ := (O p_c.1 p_c.2).modPatch i
  let Ω_X : Set (H1PassiveParameterV1 k) := {p | (p, (0 : MPt)) ∈ F.base.rootAtlas.X c}
  have hΩXo : IsOpen Ω_X := (F.base.rootAtlas.open_base c).preimage (continuous_id.prodMk continuous_const)
  have hEvMP : ∀ᶠ p : H1PassiveParameterV1 k in 𝓝 p_c, (O p.1 p.2).modPatch i = τ := by
    have h := F.modPatch_locally_constant c (p_c, 0) hXc; rw [hci] at h; exact (continuousAt_id.prodMk continuousAt_const).eventually h
  let Ω_0 : Set (H1PassiveParameterV1 k) := Ω_u ∩ Ω_X ∩ interior {p | (O p.1 p.2).modPatch i = τ}
  have hΩ0o : IsOpen Ω_0 := (hΩ_u_o.inter hΩXo).inter isOpen_interior
  have hp_0 : p_c ∈ Ω_0 := ⟨⟨hp_c, hXc⟩, mem_interior_iff_mem_nhds.mpr hEvMP⟩
  refine ⟨c, ?_⟩; by_contra hNo
  have hSeq : ∀ n : ℕ, ∃ p ∈ Ω_0 ∩ Metric.ball p_c (1 / (n + 1 : ℝ)), ∃ q : H3ModQ,
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) i ∈
        Metric.ball y₀ (1 / (n + 1 : ℝ)) ∧ q ∉ F.base.rootAtlas.V c := fun n => by
    by_contra hAll; push Not at hAll
    exact hNo ⟨Ω_0 ∩ Metric.ball p_c (1 / (n + 1 : ℝ)), 1 / (n + 1 : ℝ), hci, hΩ0o.inter Metric.isOpen_ball,
      ⟨hp_0, Metric.mem_ball_self (by positivity)⟩, fun _ h => h.1.1.1, by positivity, fun p hp => ⟨hp.1.1.2, hAll p hp⟩⟩
  choose pn hpn qn hIn_n hB_n hNotV_n using hSeq
  have hMP_n : ∀ n, (O (pn n).1 (pn n).2).modPatch i = τ := fun n =>
    interior_subset (s := {p : H1PassiveParameterV1 k | (O p.1 p.2).modPatch i = τ}) (hpn n).1.2
  let sn : ℕ → SkyY := fun n => yPt τ.1 τ.2 (qn n 0, qn n 1)
  have hpn_lim : Tendsto pn atTop (𝓝 p_c) := Metric.tendsto_atTop.mpr fun δ hδ => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun n hn => (Metric.mem_ball.mp (hpn n).2).trans_le
      (le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) (le_of_lt hN))⟩
  have hy_lim : Tendsto (fun n => atlasCoord (O (pn n).1 (pn n).2).phiY ((O (pn n).1 (pn n).2).Q 0 τ.1 τ.2 (qn n 0, qn n 1)) i) atTop (𝓝 y₀) :=
    Metric.tendsto_atTop.mpr fun δ hδ => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => (Metric.mem_ball.mp (by simpa only [hMP_n n] using hB_n n)).trans_le
        (le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) (le_of_lt hN))⟩
  obtain ⟨s, _, φ, hφ_mono, hsn'_lim⟩ := y_compact.tendsto_subseq (x := sn) (fun n => Set.mem_univ (sn n))
  have hpn'_lim : Tendsto (pn ∘ φ) atTop (𝓝 p_c) := hpn_lim.comp hφ_mono.tendsto_atTop
  have hy'_lim := hy_lim.comp hφ_mono.tendsto_atTop
  have hO_c := F.base.fibre p_c (F.param_subset (hΩ_u_sub hp_c)); have hAt_c := hO_c.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  let j := ((O p_c.1 p_c.2).Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2).1
  have hIn_j : AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2) j :=
    (hO_c.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
  have hCont_j := s32b0_moving_sky_cont hRel hp_cP j s hIn_j
  let w_c := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (yRep s).1 (yRep s).2.1 (yRep s).2.2) j
  have hw_lim := hCont_j.2.tendsto.comp (hpn'_lim.prodMk_nhds hsn'_lim)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ((hpn'_lim.prodMk_nhds hsn'_lim).eventually hCont_j.1)
  have hLink : ∀ m, let idx := φ (m + N0); let p := pn idx; let r := yRep (sn idx)
      let wm := atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 r.1 r.2.1 r.2.2) j
      wm ∈ (O p.1 p.2).OY j i ∧ (O p.1 p.2).phiY j i wm = atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 τ.1 τ.2 (qn idx 0, qn idx 1)) i := fun m => by
    let idx := φ (m + N0); let p := pn idx; let r := yRep (sn idx)
    have hOp := F.base.fibre p (F.param_subset (hΩ_u_sub (hpn idx).1.1.1))
    have hAtp := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hSkyp := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
    have heq : yPt r.1 r.2.1 r.2.2 = yPt τ.1 τ.2 (qn idx 0, qn idx 1) := Prod.ext (s2Pt_s2Rep (sn idx).1) (s2Pt_s2Rep (sn idx).2)
    have hP1 : P1P1Same r.1 r.2.1 r.2.2 τ.1 τ.2 (qn idx 0, qn idx 1) := ⟨P1Same_of_s2Pt_eq (congrArg Prod.fst heq), P1Same_of_s2Pt_eq (congrArg Prod.snd heq)⟩
    exact s32b0_atlasSame_trans hAtp (s32b0_atlasSame_symm hAtp (s32b0_atlasSame_coord (hN0 (m + N0) (Nat.le_add_left N0 m))))
      (s32b0_atlasSame_trans hAtp (hSkyp.1 _ _ _ _ _ _ hP1) (s32b0_atlasSame_coord (by simpa only [opToCalibratedAffine, p, hMP_n idx] using hIn_n idx)))
  have hH : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (j, w_c) (i, y₀) :=
    hRelHaus j i p_c hp_c w_c (hKeep j (yRep s).1 (yRep s).2.1 (yRep s).2.2 hIn_j)
      y₀ (hKeep i r₀.1 r₀.2.1 r₀.2.2 hIn₀)
      ⟨fun m => pn (φ (m + N0)), fun m => let p := pn (φ (m + N0)); let r := yRep (sn (φ (m + N0)))
         atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 r.1 r.2.1 r.2.2) j,
       fun m => ⟨(hpn (φ (m + N0))).1.1.1, (hLink m).1⟩, hpn'_lim.comp (tendsto_add_atTop_nat N0),
       hw_lim.comp (tendsto_add_atTop_nat N0), (hy'_lim.comp (tendsto_add_atTop_nat N0)).congr fun m => (hLink m).2.symm⟩
  have hSame_s := s32b0_atlasSame_trans hAt_c (s32b0_atlasSame_trans hAt_c (s32b0_atlasSame_coord hIn_j) hH)
    (s32b0_atlasSame_symm hAt_c (s32b0_atlasSame_coord hIn₀))
  have hp1 := hO_c.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hSame_s
  have hs_eq : s = yPt τ.1 τ.2 (v₀ 0, v₀ 1) := by
    have h1 : s = s₀ := by
      have heq : yPt (yRep s).1 (yRep s).2.1 (yRep s).2.2 = yPt r₀.1 r₀.2.1 r₀.2.2 := Prod.ext (s2Pt_eq_of_P1Same hp1.1) (s2Pt_eq_of_P1Same hp1.2)
      simpa [yPt, yRep, r₀, s2Pt_s2Rep] using heq
    rw [h1]
    have heq2 : yPt r₀.1 r₀.2.1 r₀.2.2 = yPt τ.1 τ.2 (v₀ 0, v₀ 1) := Prod.ext (s2Pt_eq_of_P1Same hSv₀.1) (s2Pt_eq_of_P1Same hSv₀.2)
    simpa [yPt, yRep, r₀, s2Pt_s2Rep] using heq2
  let invMap : SkyY → H3ModQ := fun u => ![s2Inv τ.1 u.1, s2Inv τ.2 u.2]
  have hInvCont : ContinuousAt invMap (yPt τ.1 τ.2 (v₀ 0, v₀ 1)) := continuousAt_pi.mpr fun l => by
    fin_cases l
    · exact ContinuousAt.comp (g := s2Inv τ.1) (f := Prod.fst) (x := (s2Pt τ.1 (v₀ 0), s2Pt τ.2 (v₀ 1))) (s2Inv_contAt τ.1 (v₀ 0)) continuousAt_fst
    · exact ContinuousAt.comp (g := s2Inv τ.2) (f := Prod.snd) (x := (s2Pt τ.1 (v₀ 0), s2Pt τ.2 (v₀ 1))) (s2Inv_contAt τ.2 (v₀ 1)) continuousAt_snd
  have hq_lim : Tendsto (qn ∘ φ) atTop (𝓝 v₀) := by
    have h : Tendsto (qn ∘ φ) atTop (𝓝 (invMap (yPt τ.1 τ.2 (v₀ 0, v₀ 1)))) :=
      (hInvCont.tendsto.comp (hs_eq ▸ hsn'_lim)).congr fun m => by funext l; fin_cases l <;> simp [invMap, sn, yPt, s2Inv_s2Pt]
    rwa [show invMap (yPt τ.1 τ.2 (v₀ 0, v₀ 1)) = v₀ by funext l; fin_cases l <;> simp [invMap, yPt, s2Inv_s2Pt]] at h
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hq_lim.eventually ((F.base.rootAtlas.open_angle c).mem_nhds hVc))
  exact hNotV_n (φ m) (hm m le_rfl)

/-- Final solution theorem for S3 Helper S3.2b0. -/
theorem S_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1_projective_v1_v1
    (hSkyBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1) :
    T_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1_projective_v1 := by
  refine ⟨fun F i j => s32b0_cY_analytic hSkyBridge F i j, ?_⟩
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀
  dsimp only
  intro hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar Ω_g r_g W_g hKeep hRelHaus
  let cap (p : H1PassiveParameterV1 k) (i : ι) : Set P9Pt :=
    {x | (p, x) ∈ h4c2dActualGermCapV1 O Ω_g r_g W_g i}
  obtain ⟨P_sky, _, hPcore, _, hRel, _⟩ := hSkyBridge a Tin Rrad D L O sites F
  let p₀bar := h4ConjParamV1 p₀
  have hConjInv : ∀ p : H1PassiveParameterV1 k, h4ConjParamV1 (h4ConjParamV1 p) = p :=
    fun p => Prod.ext (by funext l; simp [h4ConjParamV1, conjVec]) (by simp [h4ConjParamV1])
  have hp₀bar_mem : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_m := by simpa [Set.mem_preimage, p₀bar, hConjInv] using hp₀
  have hO0 := F.base.fibre p₀ (F.param_subset (hΩsub hp₀))
  have hO0bar := F.base.fibre p₀bar (F.param_subset (hΩbar_sub hp₀bar_mem))
  have hK0 := s32b0_Kchart_props F (hΩsub hp₀) hp₀_core
  have hK0bar := s32b0_Kchart_props F (hΩbar_sub hp₀bar_mem) hp₀bar_core
  let ψ_sky := s32b0_skyMap (O p₀.1 p₀.2) (O p₀bar.1 p₀bar.2) (J_aff_orig p₀)
  let ψ_sky_bar := s32b0_skyMap (O p₀bar.1 p₀bar.2) (O p₀.1 p₀.2) (J_aff_orig_bar p₀bar)
  have hComp0 := hPaired.2.2.2.1 p₀ hp₀
  have hComp0bar := hPairedBar.2.2.2.1 p₀bar hp₀bar_mem
  have hSpec1 := (s32b0_skyMap_spec _ _ _ _ hO0 hO0bar (J_aff_orig p₀) hComp0.1).1
  have hSpec2 := (s32b0_skyMap_spec _ _ _ _ hO0bar hO0 (J_aff_orig_bar p₀bar)
    (by simpa [p₀bar, hConjInv] using hComp0bar.1)).1
  have hConjCont : Continuous (h4ConjParamV1 (k := k)) :=
    (continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l) |>.comp continuous_fst).prodMk
      (Complex.continuous_conj.comp continuous_snd)
  refine ⟨yRep, yPt, s32b0_Kchart F p₀, s32b0_Kchart F p₀bar, ψ_sky, ψ_sky_bar,
    ⟨y_compact, ⟨yPt false false (0, 0), Set.mem_univ _⟩⟩,
    fun s => ⟨s2Rep_norm_le_one s.1, s2Rep_norm_le_one s.2⟩,
    fun ab1 ab2 z =>
      have heq : yPt ab1 ab2 z = yPt (yRep (yPt ab1 ab2 z)).1 (yRep (yPt ab1 ab2 z)).2.1 (yRep (yPt ab1 ab2 z)).2.2 :=
        (Prod.ext (s2Pt_s2Rep (yPt ab1 ab2 z).1) (s2Pt_s2Rep (yPt ab1 ab2 z).2)).symm
      ⟨P1Same_of_s2Pt_eq (congrArg Prod.fst heq), P1Same_of_s2Pt_eq (congrArg Prod.snd heq)⟩,
    fun s => Prod.ext (s2Pt_s2Rep s.1) (s2Pt_s2Rep s.2),
    fun _ _ _ _ _ _ h => Prod.ext (s2Pt_eq_of_P1Same h.1) (s2Pt_eq_of_P1Same h.2),
    hK0.1, hK0.2.1, hK0bar.1, hK0bar.2.1,
    fun heq => by dsimp only [p₀bar]; rw [heq],
    hK0.2.2, hK0bar.2.2,
    fun p_c hp_c i s₀ hIn => s32b0_moving_sky_cont hRel (hPcore hp_c) i s₀ hIn,
    s32b0_skyMap_cont hRel (hPcore hp₀_core) (hPcore hp₀bar_core) hO0 hO0bar (J_aff_orig p₀) hComp0.1,
    s32b0_skyMap_cont hRel (hPcore hp₀bar_core) (hPcore hp₀_core) hO0bar hO0 (J_aff_orig_bar p₀bar)
      (by simpa [p₀bar, hConjInv] using hComp0bar.1),
    fun s => ⟨s32b0_skyMap_inv _ _ _ _ hO0 hO0bar (J_aff_orig p₀) (J_aff_orig_bar p₀bar)
        hComp0.1 (by simpa [p₀bar, hConjInv] using hComp0bar.1) hComp0.2.1 hComp0.2.2.2.2.1 s,
      s32b0_skyMap_inv _ _ _ _ hO0bar hO0 (J_aff_orig_bar p₀bar) (J_aff_orig p₀)
        (by simpa [p₀bar, hConjInv] using hComp0bar.1) hComp0.1
        (by simpa [p₀bar, hConjInv] using hComp0bar.2.1)
        (by simpa [p₀bar, hConjInv] using hComp0bar.2.2.2.2.1) s⟩,
    fun hp_eq hJ_eq => by dsimp only [ψ_sky_bar, ψ_sky, p₀bar]; rw [hp_eq, hJ_eq],
    hSpec1, fun s => by simpa [p₀bar, hConjInv] using hSpec2 s,
    fun p_c hp_c hp_core => s32b0_sky_overlap_limit F hRel (Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m)
      (hPaired.1.union (hPaired.1.preimage hConjCont)) (Set.union_subset hΩsub hΩbar_sub) cap hRelHaus
      p_c hp_c (hPcore hp_core) (hKeep p_c hp_c hp_core),
    fun p_c hp_c hp_core i s₀ => s32b0_root_ball F hRel (Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m)
      (hPaired.1.union (hPaired.1.preimage hConjCont)) (Set.union_subset hΩsub hΩbar_sub) cap hRelHaus
      p_c hp_c (hPcore hp_core) i s₀ (hKeep p_c hp_c hp_core)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
