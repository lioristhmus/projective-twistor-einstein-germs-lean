module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_point_objects_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0_coeff_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0_poly_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H1_vanish
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Proposition H.3: Complete 4D Support Germ, Segre First-Jet Evaluation,
4-Grid Classifying-Map Uniqueness, and Calibrated Supported-Module Family
(`S_h_3_complete_point_objects_v1_v1`)

Constructive proof of `T_h_3_complete_point_objects_v1` from the registered Čech cohomology
cards `T_p1p1_cech_*`, `T_f_1_local_model_and_finite_descent_v1`, and
`T_f_3_fixed_quantization_and_sky_points_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators Matrix

/-! ### Private Helpers for Part 1 (Contact & Parameterized Total Normal Cohomology) -/

private def h3CoeffsOfFin4 (c : Fin 4 → ℂ) : ℕ → ℕ → ℂ :=
  fun m n =>
    if m = 0 ∧ n = 0 then c 0
    else if m = 1 ∧ n = 0 then c 1
    else if m = 0 ∧ n = 1 then c 2
    else if m = 1 ∧ n = 1 then c 3
    else 0

private lemma h3_p1p1Domain_mono {R R' : ℝ} {c1 c2 : Prop} (h1 : 1 < R') (hR : R' < R) :
    p1p1Domain R' c1 c2 ⊆ p1p1Domain R c1 c2 := by
  intro p hp
  have hR'pos : 0 < R' := by linarith
  have hinv : R⁻¹ < R'⁻¹ := inv_strictAnti₀ hR'pos hR
  exact ⟨⟨lt_trans hp.1.1 hR, fun h => lt_trans hinv (hp.1.2 h)⟩,
    ⟨lt_trans hp.2.1 hR, fun h => lt_trans hinv (hp.2.2 h)⟩⟩

private lemma h3_p1p1Overlap3_sub_overlap {R : ℝ} (σ τ υ : P1P1Chart) :
    p1p1Overlap3 R σ τ υ ⊆ p1p1Overlap R σ τ := by
  intro p hp
  exact ⟨⟨hp.1.1, fun h => hp.1.2 (Or.inl h)⟩, ⟨hp.2.1, fun h => hp.2.2 (Or.inl h)⟩⟩

private lemma h3_p1p1Overlap3_sub_overlap_su {R : ℝ} (σ τ υ : P1P1Chart) :
    p1p1Overlap3 R σ τ υ ⊆ p1p1Overlap R σ υ := by
  intro p hp
  exact ⟨⟨hp.1.1, fun h => hp.1.2 (Or.inr h)⟩, ⟨hp.2.1, fun h => hp.2.2 (Or.inr h)⟩⟩

private lemma h3_p1p1Coord_maps_chart {R : ℝ} (hR : 1 < R) (σ τ : P1P1Chart) :
    Set.MapsTo (p1p1Coord σ τ) (p1p1Overlap R σ τ) (p1p1ChartDomain R) := by
  intro p hp
  have hRpos : 0 < R := by linarith
  refine ⟨⟨?_, False.elim⟩, ⟨?_, False.elim⟩⟩
  · simp only [p1p1Coord, p1FactorCoord]
    split_ifs with h
    · exact hp.1.1
    · have hgt : R⁻¹ < ‖p.1‖ := hp.1.2 h
      have hpos : 0 < ‖p.1‖ := lt_trans (inv_pos.mpr hRpos) hgt
      rw [norm_inv]
      exact (inv_lt_comm₀ hpos hRpos).mpr hgt
  · simp only [p1p1Coord, p1FactorCoord]
    split_ifs with h
    · exact hp.2.1
    · have hgt : R⁻¹ < ‖p.2‖ := hp.2.2 h
      have hpos : 0 < ‖p.2‖ := lt_trans (inv_pos.mpr hRpos) hgt
      rw [norm_inv]
      exact (inv_lt_comm₀ hpos hRpos).mpr hgt

private lemma h3_p1p1Coord_maps_overlap {R : ℝ} (hR : 1 < R) (σ τ υ : P1P1Chart) :
    Set.MapsTo (p1p1Coord σ τ) (p1p1Overlap3 R σ τ υ) (p1p1Overlap R τ υ) := by
  intro p hp
  have hRpos : 0 < R := by linarith
  have hchart := h3_p1p1Coord_maps_chart hR σ τ (h3_p1p1Overlap3_sub_overlap σ τ υ hp)
  refine ⟨⟨hchart.1.1, fun hne => ?_⟩, ⟨hchart.2.1, fun hne => ?_⟩⟩
  · simp only [p1p1Coord, p1FactorCoord]
    split_ifs with h1
    · exact hp.1.2 (Or.inr (h1 ▸ hne))
    · have hlt : ‖p.1‖ < R := hp.1.1
      have hpos : 0 < ‖p.1‖ := lt_trans (inv_pos.mpr hRpos) (hp.1.2 (Or.inl h1))
      rw [norm_inv]
      exact inv_strictAnti₀ hpos hlt
  · simp only [p1p1Coord, p1FactorCoord]
    split_ifs with h2
    · exact hp.2.2 (Or.inr (h2 ▸ hne))
    · have hlt : ‖p.2‖ < R := hp.2.1
      have hpos : 0 < ‖p.2‖ := lt_trans (inv_pos.mpr hRpos) (hp.2.2 (Or.inl h2))
      rw [norm_inv]
      exact inv_strictAnti₀ hpos hlt

private lemma h3_p1p1Coord_comp {σ τ υ : P1P1Chart} {p : ℂ × ℂ} :
    p1p1Coord τ υ (p1p1Coord σ τ p) = p1p1Coord σ υ p := by
  rcases σ with ⟨s1, s2⟩
  rcases τ with ⟨t1, t2⟩
  rcases υ with ⟨u1, u2⟩
  ext <;> cases s1 <;> cases t1 <;> cases u1 <;> cases s2 <;> cases t2 <;> cases u2 <;>
    simp [p1p1Coord, p1FactorCoord]

private lemma h3_p1p1Coord_diff {R : ℝ} (hR : 1 < R) (σ τ : P1P1Chart) :
    DifferentiableOn ℂ (p1p1Coord σ τ) (p1p1Overlap R σ τ) := by
  have hRpos : 0 < R := by linarith
  refine DifferentiableOn.prodMk ?_ ?_
  · simp only [p1FactorCoord]
    split_ifs with h
    · exact differentiableOn_fst
    · exact differentiableOn_fst.inv fun p hp =>
        norm_pos_iff.mp (lt_trans (inv_pos.mpr hRpos) (hp.1.2 h))
  · simp only [p1FactorCoord]
    split_ifs with h
    · exact differentiableOn_snd
    · exact differentiableOn_snd.inv fun p hp =>
        norm_pos_iff.mp (lt_trans (inv_pos.mpr hRpos) (hp.2.2 h))

private lemma h3_p1p1Mult_diff {R : ℝ} (hR : 1 < R) (a b : ℤ) (σ τ : P1P1Chart) :
    DifferentiableOn ℂ (p1p1Mult a b σ τ) (p1p1Overlap R σ τ) := by
  have hRpos : 0 < R := by linarith
  refine DifferentiableOn.mul ?_ ?_
  · simp only [p1FactorMult]
    split_ifs with h
    · exact differentiableOn_const 1
    · intro p hp
      have hp0 : p.1 ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hRpos) (hp.1.2 h))
      exact (((differentiableAt_zpow (m := a)).mpr (Or.inl hp0)).comp p
        differentiableAt_fst).differentiableWithinAt
  · simp only [p1FactorMult]
    split_ifs with h
    · exact differentiableOn_const 1
    · intro p hp
      have hp0 : p.2 ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hRpos) (hp.2.2 h))
      exact (((differentiableAt_zpow (m := b)).mpr (Or.inl hp0)).comp p
        differentiableAt_snd).differentiableWithinAt

private lemma h3_p1p1Read_diff {R : ℝ} (hR : 1 < R) (a b : ℤ) {f : P1P1Chart → ℂ × ℂ → ℂ}
    (hf : IsP1P1Cochain0 R f) (σ τ : P1P1Chart) :
    DifferentiableOn ℂ (p1p1Read a b σ τ (f τ)) (p1p1Overlap R σ τ) :=
  (h3_p1p1Mult_diff hR a b σ τ).mul
    ((hf τ).comp (h3_p1p1Coord_diff hR σ τ) (h3_p1p1Coord_maps_chart hR σ τ))

private lemma h3_p1p1Mult_comp {R : ℝ} (hR : 1 < R) (a b : ℤ) (σ τ υ : P1P1Chart)
    {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap3 R σ τ υ) :
    p1p1Mult a b σ τ p * p1p1Mult a b τ υ (p1p1Coord σ τ p) = p1p1Mult a b σ υ p := by
  have hRpos : 0 < R := by linarith
  have hfac : ∀ (k : ℤ) (s t u : Bool) (z : ℂ),
      ((s ≠ t ∨ s ≠ u) → R⁻¹ < ‖z‖) →
      p1FactorMult k s t z * p1FactorMult k t u (p1FactorCoord s t z) = p1FactorMult k s u z := by
    intro k s t u z hz
    cases s <;> cases t <;> cases u <;> simp [p1FactorMult, p1FactorCoord]
    · have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hRpos) (hz (Or.inl (by decide))))
      exact mul_inv_cancel₀ (zpow_ne_zero k hz0)
    · have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hRpos) (hz (Or.inl (by decide))))
      exact mul_inv_cancel₀ (zpow_ne_zero k hz0)
  have h1 := hfac a σ.1 τ.1 υ.1 p.1 hp.1.2
  have h2 := hfac b σ.2 τ.2 υ.2 p.2 hp.2.2
  simp only [p1p1Mult, p1p1Coord]
  calc
    (p1FactorMult a σ.1 τ.1 p.1 * p1FactorMult b σ.2 τ.2 p.2) *
        (p1FactorMult a τ.1 υ.1 (p1FactorCoord σ.1 τ.1 p.1) *
          p1FactorMult b τ.2 υ.2 (p1FactorCoord σ.2 τ.2 p.2))
      = (p1FactorMult a σ.1 τ.1 p.1 * p1FactorMult a τ.1 υ.1 (p1FactorCoord σ.1 τ.1 p.1)) *
          (p1FactorMult b σ.2 τ.2 p.2 * p1FactorMult b τ.2 υ.2 (p1FactorCoord σ.2 τ.2 p.2)) := by
        ring
    _ = p1FactorMult a σ.1 υ.1 p.1 * p1FactorMult b σ.2 υ.2 p.2 := by rw [h1, h2]

private lemma h3_poly_O11_eq (C : ℕ → ℕ → ℂ) :
    p1p1PolyChart 1 1 (h3CoeffsOfFin4 ![C 0 0, C 1 0, C 0 1, C 1 1]) = p1p1PolyChart 1 1 C := by
  funext σ p
  simp [p1p1PolyChart, h3CoeffsOfFin4, Finset.sum_range_succ]

private lemma h3_part1a
    (hH0 : T_p1p1_cech_H0)
    (hH1 : T_p1p1_cech_H1_vanish) :
    (∀ (R : ℝ) (f1 f2 : P1P1Chart → ℂ × ℂ → ℂ), 1 < R →
      IsP1P1Cochain0 R f1 → IsP1P1Cocycle0 (-1) 1 R f1 →
      IsP1P1Cochain0 R f2 → IsP1P1Cocycle0 1 (-1) R f2 →
      ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f1 σ p = 0 ∧ f2 σ p = 0) ∧
    (∀ (R R' : ℝ) (c1 c2 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ), 1 < R' → R' < R →
      IsP1P1Cochain1 R c1 → IsP1P1Cocycle1 (-1) 1 R c1 →
      IsP1P1Cochain1 R c2 → IsP1P1Cocycle1 1 (-1) R c2 →
      IsP1P1Coboundary1 (-1) 1 R' c1 ∧ IsP1P1Coboundary1 1 (-1) R' c2) := by
  refine ⟨?_, ?_⟩
  · intro R f1 f2 hR hf1 hc1 hf2 hc2 σ p hp
    obtain ⟨C1, hC1⟩ := hH0 (-1) 1 R f1 hR hf1 hc1
    obtain ⟨C2, hC2⟩ := hH0 1 (-1) R f2 hR hf2 hc2
    refine ⟨?_, ?_⟩
    · rw [hC1 σ p hp]; simp [p1p1PolyChart]
    · rw [hC2 σ p hp]; simp [p1p1PolyChart]
  · intro R R' c1 c2 hR' hRR' hc1 hcc1 hc2 hcc2
    exact ⟨hH1 (-1) 1 R R' c1 (le_refl _) (by norm_num) hR' hRR' hc1 hcc1,
      hH1 1 (-1) R R' c2 (by norm_num) (le_refl _) hR' hRR' hc2 hcc2⟩

private lemma h3_part1b
    (hH0 : T_p1p1_cech_H0)
    (hCoeffUnique : T_p1p1_cech_H0_coeff_unique)
    (hPoly : T_p1p1_cech_H0_poly_section)
    (hH1 : T_p1p1_cech_H1_vanish) :
    ∀ (R R' : ℝ) (E : H3ContactNormalExt), 1 < R' → R' < R → IsH3ContactNormalExt R E →
      (∀ c : Fin 4 → ℂ,
        let C : ℕ → ℕ → ℂ := h3CoeffsOfFin4 c
        ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ,
          IsH3NormalSection R' E v1 v2 (p1p1PolyChart 1 1 C)) ∧
      (∀ v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ, IsH3NormalSection R E v1 v2 v3 →
        ∃! c : Fin 4 → ℂ,
          let C : ℕ → ℕ → ℂ := h3CoeffsOfFin4 c
          ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = p1p1PolyChart 1 1 C σ p) ∧
      (∀ v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ,
        IsH3NormalSection R E v1 v2 v3 → IsH3NormalSection R E v1' v2' v3' →
        (∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = v3' σ p) →
        ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v1 σ p = v1' σ p ∧ v2 σ p = v2' σ p) ∧
      (∀ c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ,
        IsH3NormalCocycle1 R E c1 c2 c3 → IsH3NormalCoboundary1 R' E c1 c2 c3) := by
  intro R R' E hR' hRR' hE
  have hR : 1 < R := lt_trans hR' hRR'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Existence of lift for any c : Fin 4 → ℂ
    intro c
    let v3 := p1p1PolyChart 1 1 (h3CoeffsOfFin4 c)
    have ⟨hv3_diff, hv3_coc⟩ := hPoly 1 1 R (h3CoeffsOfFin4 c) hR
    let d1 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => -(E.ext1 σ τ p * v3 τ (p1p1Coord σ τ p))
    let d2 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => -(E.ext2 σ τ p * v3 τ (p1p1Coord σ τ p))
    have hd1_diff : IsP1P1Cochain1 R d1 := fun σ τ =>
      ((hE.1 σ τ).mul ((hv3_diff τ).comp (h3_p1p1Coord_diff hR σ τ)
        (h3_p1p1Coord_maps_chart hR σ τ))).neg
    have hd2_diff : IsP1P1Cochain1 R d2 := fun σ τ =>
      ((hE.2.1 σ τ).mul ((hv3_diff τ).comp (h3_p1p1Coord_diff hR σ τ)
        (h3_p1p1Coord_maps_chart hR σ τ))).neg
    have hd1_coc : IsP1P1Cocycle1 (-1) 1 R d1 := by
      intro σ τ υ p hp
      have hv3_eq : v3 τ (p1p1Coord σ τ p) =
          p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * v3 υ (p1p1Coord σ υ p) := by
        have h := hv3_coc τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR σ τ υ hp)
        simp only [p1p1CechDelta0, p1p1Read, sub_eq_zero] at h
        rw [h3_p1p1Coord_comp] at h
        exact h.symm
      have he1 := (hE.2.2 σ τ υ p hp).1
      simp only [p1p1CechDelta1, p1p1Read, d1, h3_p1p1Coord_comp]
      rw [hv3_eq]
      linear_combination -(v3 υ (p1p1Coord σ υ p)) * he1
    have hd2_coc : IsP1P1Cocycle1 1 (-1) R d2 := by
      intro σ τ υ p hp
      have hv3_eq : v3 τ (p1p1Coord σ τ p) =
          p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * v3 υ (p1p1Coord σ υ p) := by
        have h := hv3_coc τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR σ τ υ hp)
        simp only [p1p1CechDelta0, p1p1Read, sub_eq_zero] at h
        rw [h3_p1p1Coord_comp] at h
        exact h.symm
      have he2 := (hE.2.2 σ τ υ p hp).2
      simp only [p1p1CechDelta1, p1p1Read, d2, h3_p1p1Coord_comp]
      rw [hv3_eq]
      linear_combination -(v3 υ (p1p1Coord σ υ p)) * he2
    obtain ⟨v1, hv1_diff, hv1_eq⟩ := hH1 (-1) 1 R R' d1 (le_refl _) (by norm_num) hR' hRR' hd1_diff hd1_coc
    obtain ⟨v2, hv2_diff, hv2_eq⟩ := hH1 1 (-1) R R' d2 (by norm_num) (le_refl _) hR' hRR' hd2_diff hd2_coc
    refine ⟨v1, v2, hv1_diff, hv2_diff,
      fun σ => (hv3_diff σ).mono (h3_p1p1Domain_mono hR' hRR'), fun σ τ p hp => ?_⟩
    have h1 := hv1_eq σ τ p hp
    have h2 := hv2_eq σ τ p hp
    have h3 := hv3_coc σ τ p (h3_p1p1Domain_mono hR' hRR' hp)
    simp only [p1p1CechDelta0, d1, d2] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination -h3⟩
  · -- Unique c : Fin 4 → ℂ for any IsH3NormalSection
    intro v1 v2 v3 hv
    have hv3_coc : IsP1P1Cocycle0 1 1 R v3 := fun σ τ p hp => by
      simp only [p1p1CechDelta0, sub_eq_zero]
      exact (hv.2.2.2 σ τ p hp).2.2.symm
    obtain ⟨C, hC⟩ := hH0 1 1 R v3 hR hv.2.2.1 hv3_coc
    let c0 : Fin 4 → ℂ := ![C 0 0, C 1 0, C 0 1, C 1 1]
    refine ⟨c0, ?_, ?_⟩
    · intro σ p hp
      rw [hC σ p hp, ← h3_poly_O11_eq C]
    · intro c' hc'
      have hdiff : ∀ p ∈ p1p1ChartDomain R,
          p1p1PolyChart 1 1 (fun m n => h3CoeffsOfFin4 c' m n - h3CoeffsOfFin4 c0 m n)
            (false, false) p = 0 := by
        intro p hp
        have he1 := hc' (false, false) p hp
        have he0 := hC (false, false) p hp
        rw [← h3_poly_O11_eq C] at he0
        have hsub : p1p1PolyChart 1 1 (h3CoeffsOfFin4 c') (false, false) p -
            p1p1PolyChart 1 1 (h3CoeffsOfFin4 c0) (false, false) p = 0 := by
          rw [← he1, ← he0, sub_self]
        simpa only [p1p1PolyChart, sub_mul, Finset.sum_sub_distrib] using hsub
      have h0 := hCoeffUnique 1 1 R
        (fun m n => h3CoeffsOfFin4 c' m n - h3CoeffsOfFin4 c0 m n) (by linarith) hdiff
      funext i
      fin_cases i
      · exact sub_eq_zero.mp (h0 0 0 (by decide) (by decide))
      · exact sub_eq_zero.mp (h0 1 0 (by decide) (by decide))
      · exact sub_eq_zero.mp (h0 0 1 (by decide) (by decide))
      · exact sub_eq_zero.mp (h0 1 1 (by decide) (by decide))
  · -- Uniqueness of (v1, v2) given v3
    intro v1 v2 v3 v1' v2' v3' hv hv' hv3 σ p hp
    let g1 : P1P1Chart → ℂ × ℂ → ℂ := fun τ q => v1 τ q - v1' τ q
    let g2 : P1P1Chart → ℂ × ℂ → ℂ := fun τ q => v2 τ q - v2' τ q
    have hg1_diff : IsP1P1Cochain0 R g1 := fun τ => (hv.1 τ).sub (hv'.1 τ)
    have hg2_diff : IsP1P1Cochain0 R g2 := fun τ => (hv.2.1 τ).sub (hv'.2.1 τ)
    have hg1_coc : IsP1P1Cocycle0 (-1) 1 R g1 := fun τ υ q hq => by
      have ha := (hv.2.2.2 τ υ q hq).1
      have hb := (hv'.2.2.2 τ υ q hq).1
      have h3 := hv3 υ (p1p1Coord τ υ q) (h3_p1p1Coord_maps_chart hR τ υ hq)
      simp only [p1p1CechDelta0, p1p1Read, g1] at ha hb ⊢
      rw [h3] at ha
      linear_combination -(ha - hb)
    have hg2_coc : IsP1P1Cocycle0 1 (-1) R g2 := fun τ υ q hq => by
      have ha := (hv.2.2.2 τ υ q hq).2.1
      have hb := (hv'.2.2.2 τ υ q hq).2.1
      have h3 := hv3 υ (p1p1Coord τ υ q) (h3_p1p1Coord_maps_chart hR τ υ hq)
      simp only [p1p1CechDelta0, p1p1Read, g2] at ha hb ⊢
      rw [h3] at ha
      linear_combination -(ha - hb)
    have hzero := (h3_part1a hH0 hH1).1 R g1 g2 hR hg1_diff hg1_coc hg2_diff hg2_coc σ p hp
    exact ⟨sub_eq_zero.mp hzero.1, sub_eq_zero.mp hzero.2⟩
  · -- H^1(N_{Q/Y}) = 0
    intro c1 c2 c3 hc
    let R1 : ℝ := (R' + R) / 2
    have hR'1 : R' < R1 := by dsimp only [R1]; linarith
    have hR1R : R1 < R := by dsimp only [R1]; linarith
    have hR1 : 1 < R1 := lt_trans hR' hR'1
    have hc3_coc : IsP1P1Cocycle1 1 1 R c3 := fun σ τ υ p hp => (hc.2.2.2 σ τ υ p hp).2.2
    obtain ⟨f3, hf3_diff, hf3_eq⟩ := hH1 1 1 R R1 c3 (by norm_num) (by norm_num) hR1 hR1R hc.2.2.1 hc3_coc
    let c1' : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => c1 σ τ p - E.ext1 σ τ p * f3 τ (p1p1Coord σ τ p)
    let c2' : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => c2 σ τ p - E.ext2 σ τ p * f3 τ (p1p1Coord σ τ p)
    have hc1'_diff : IsP1P1Cochain1 R1 c1' := fun σ τ =>
      ((hc.1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).sub
        (((hE.1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).mul
          ((hf3_diff τ).comp (h3_p1p1Coord_diff hR1 σ τ) (h3_p1p1Coord_maps_chart hR1 σ τ)))
    have hc2'_diff : IsP1P1Cochain1 R1 c2' := fun σ τ =>
      ((hc.2.1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).sub
        (((hE.2.1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).mul
          ((hf3_diff τ).comp (h3_p1p1Coord_diff hR1 σ τ) (h3_p1p1Coord_maps_chart hR1 σ τ)))
    have hc1'_coc : IsP1P1Cocycle1 (-1) 1 R1 c1' := by
      intro σ τ υ p hp
      have hpR : p ∈ p1p1Overlap3 R σ τ υ := h3_p1p1Domain_mono hR1 hR1R hp
      have hcoc1 := (hc.2.2.2 σ τ υ p hpR).1
      have he1 := (hE.2.2 σ τ υ p hpR).1
      have h3 := hf3_eq τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR1 σ τ υ hp)
      simp only [p1p1CechDelta0, p1p1Read, h3_p1p1Coord_comp] at h3
      simp only [p1p1CechDelta1, p1p1Read, c1', h3_p1p1Coord_comp] at hcoc1 ⊢
      rw [h3] at hcoc1
      linear_combination hcoc1 - (f3 υ (p1p1Coord σ υ p)) * he1
    have hc2'_coc : IsP1P1Cocycle1 1 (-1) R1 c2' := by
      intro σ τ υ p hp
      have hpR : p ∈ p1p1Overlap3 R σ τ υ := h3_p1p1Domain_mono hR1 hR1R hp
      have hcoc2 := (hc.2.2.2 σ τ υ p hpR).2.1
      have he2 := (hE.2.2 σ τ υ p hpR).2
      have h3 := hf3_eq τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR1 σ τ υ hp)
      simp only [p1p1CechDelta0, p1p1Read, h3_p1p1Coord_comp] at h3
      simp only [p1p1CechDelta1, p1p1Read, c2', h3_p1p1Coord_comp] at hcoc2 ⊢
      rw [h3] at hcoc2
      linear_combination hcoc2 - (f3 υ (p1p1Coord σ υ p)) * he2
    obtain ⟨f1, hf1_diff, hf1_eq⟩ :=
      hH1 (-1) 1 R1 R' c1' (le_refl _) (by norm_num) hR' hR'1 hc1'_diff hc1'_coc
    obtain ⟨f2, hf2_diff, hf2_eq⟩ :=
      hH1 1 (-1) R1 R' c2' (by norm_num) (le_refl _) hR' hR'1 hc2'_diff hc2'_coc
    refine ⟨f1, f2, f3, hf1_diff, hf2_diff,
      fun σ => (hf3_diff σ).mono (h3_p1p1Domain_mono hR' hR'1), fun σ τ p hp => ?_⟩
    have h1 := hf1_eq σ τ p hp
    have h2 := hf2_eq σ τ p hp
    have h3 := hf3_eq σ τ p (h3_p1p1Domain_mono hR' hR'1 hp)
    simp only [p1p1CechDelta0, c1', c2'] at h1 h2
    exact ⟨by linear_combination h1, by linear_combination h2, h3⟩

private lemma h3_part1c
    (hH0 : T_p1p1_cech_H0)
    (hCoeffUnique : T_p1p1_cech_H0_coeff_unique)
    (hPoly : T_p1p1_cech_H0_poly_section)
    (hH1 : T_p1p1_cech_H1_vanish) :
    ∀ (d : ℕ) (R R' : ℝ) (ET : H3TotalNormalExt d),
      1 < R' → R' < R → IsH3TotalNormalExt d R ET →
      (∀ b : Fin d → ℂ,
        ∃ v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ,
          IsH3TotalNormalSection d R' ET v1 v2 v3 (fun k _ _ => b k)) ∧
      (∀ (v1b v2b v3b : P1P1Chart → ℂ × ℂ → ℂ) (b : Fin d → ℂ),
        IsH3TotalNormalSection d R ET v1b v2b v3b (fun k _ _ => b k) →
        ∀ c : Fin 4 → ℂ,
          let C : ℕ → ℕ → ℂ := h3CoeffsOfFin4 c
          ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ,
            IsH3TotalNormalSection d R' ET v1 v2
              (fun σ p => v3b σ p + p1p1PolyChart 1 1 C σ p) (fun k _ _ => b k)) ∧
      (∀ (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) (w : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalSection d R ET v1 v2 v3 w →
        ∃! b : Fin d → ℂ, ∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = b k) ∧
      (∀ (v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ)
          (w w' : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalSection d R ET v1 v2 v3 w →
        IsH3TotalNormalSection d R ET v1' v2' v3' w' →
        (∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = w' k σ p) →
        ∃! c : Fin 4 → ℂ,
          let C : ℕ → ℕ → ℂ := h3CoeffsOfFin4 c
          ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R,
            v3 σ p - v3' σ p = p1p1PolyChart 1 1 C σ p) ∧
      (∀ (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
          (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalCocycle1 d R ET c1 c2 c3 cw →
        IsH3TotalNormalCoboundary1 d R' ET c1 c2 c3 cw) := by
  intro d R R' ET hR' hRR' hET
  have hR : 1 < R := lt_trans hR' hRR'
  have hbase := h3_part1b hH0 hCoeffUnique hPoly hH1 R R' ET.base hR' hRR' hET.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Submersion: lift any b : Fin d → ℂ
    intro b
    let R1 : ℝ := (R' + R) / 2
    have hR'1 : R' < R1 := by dsimp only [R1]; linarith
    have hR1R : R1 < R := by dsimp only [R1]; linarith
    have hR1 : 1 < R1 := lt_trans hR' hR'1
    let d3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => -(∑ k : Fin d, ET.paramExt3 k σ τ p * b k)
    have hd3_diff : IsP1P1Cochain1 R d3 := fun σ τ =>
      (DifferentiableOn.fun_sum fun k _ => (hET.2.1 k).2.2 σ τ |>.mul (differentiableOn_const _)).neg
    have hd3_coc : IsP1P1Cocycle1 1 1 R d3 := by
      intro σ τ υ p hp
      simp only [p1p1CechDelta1, p1p1Read, d3, mul_neg, Finset.mul_sum, sub_neg_eq_add]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro k _
      have hk := (hET.2.2 k σ τ υ p hp).2.2
      simp only [p1p1Read] at hk
      linear_combination -(b k) * hk
    obtain ⟨v3, hv3_diff, hv3_eq⟩ := hH1 1 1 R R1 d3 (by norm_num) (by norm_num) hR1 hR1R hd3_diff hd3_coc
    let d1 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => -(ET.base.ext1 σ τ p * v3 τ (p1p1Coord σ τ p) +
        ∑ k : Fin d, ET.paramExt1 k σ τ p * b k)
    let d2 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => -(ET.base.ext2 σ τ p * v3 τ (p1p1Coord σ τ p) +
        ∑ k : Fin d, ET.paramExt2 k σ τ p * b k)
    have hd1_diff : IsP1P1Cochain1 R1 d1 := fun σ τ =>
      ((((hET.1.1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).mul
        ((hv3_diff τ).comp (h3_p1p1Coord_diff hR1 σ τ) (h3_p1p1Coord_maps_chart hR1 σ τ))).add
        (DifferentiableOn.fun_sum fun k _ =>
          (((hET.2.1 k).1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).mul (differentiableOn_const _))).neg
    have hd2_diff : IsP1P1Cochain1 R1 d2 := fun σ τ =>
      ((((hET.1.2.1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).mul
        ((hv3_diff τ).comp (h3_p1p1Coord_diff hR1 σ τ) (h3_p1p1Coord_maps_chart hR1 σ τ))).add
        (DifferentiableOn.fun_sum fun k _ =>
          (((hET.2.1 k).2.1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).mul (differentiableOn_const _))).neg
    have hd1_coc : IsP1P1Cocycle1 (-1) 1 R1 d1 := by
      intro σ τ υ p hp
      have hpR : p ∈ p1p1Overlap3 R σ τ υ := h3_p1p1Domain_mono hR1 hR1R hp
      have hv3τ := hv3_eq τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR1 σ τ υ hp)
      simp only [p1p1CechDelta0, p1p1Read, d3, h3_p1p1Coord_comp] at hv3τ
      have hv3_sub : v3 τ (p1p1Coord σ τ p) =
          p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * v3 υ (p1p1Coord σ υ p) +
            ∑ k : Fin d, ET.paramExt3 k τ υ (p1p1Coord σ τ p) * b k := by
        linear_combination hv3τ
      have he1 := (hET.1.2.2 σ τ υ p hpR).1
      simp only [p1p1CechDelta1, p1p1Read, d1, h3_p1p1Coord_comp]
      rw [hv3_sub]
      have hsum : ∑ k : Fin d,
          (p1p1Mult (-1) 1 σ τ p * (ET.paramExt1 k τ υ (p1p1Coord σ τ p) * b k) +
            ET.base.ext1 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * b k) -
            ET.paramExt1 k σ υ p * b k + ET.paramExt1 k σ τ p * b k) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hk := (hET.2.2 k σ τ υ p hpR).1
        simp only [p1p1Read] at hk
        linear_combination (b k) * hk
      simp only [mul_neg, mul_add, Finset.mul_sum]
      have hre : -(p1p1Mult (-1) 1 σ τ p * (ET.base.ext1 τ υ (p1p1Coord σ τ p) * v3 υ (p1p1Coord σ υ p)) +
          ∑ x : Fin d, p1p1Mult (-1) 1 σ τ p * (ET.paramExt1 x τ υ (p1p1Coord σ τ p) * b x)) -
          -(ET.base.ext1 σ υ p * v3 υ (p1p1Coord σ υ p) + ∑ x : Fin d, ET.paramExt1 x σ υ p * b x) +
          -(ET.base.ext1 σ τ p * (p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * v3 υ (p1p1Coord σ υ p)) +
            ∑ x : Fin d, ET.base.ext1 σ τ p * (ET.paramExt3 x τ υ (p1p1Coord σ τ p) * b x) +
            ∑ x : Fin d, ET.paramExt1 x σ τ p * b x) =
          -(v3 υ (p1p1Coord σ υ p)) *
            (p1p1Mult (-1) 1 σ τ p * ET.base.ext1 τ υ (p1p1Coord σ τ p) +
              ET.base.ext1 σ τ p * p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) - ET.base.ext1 σ υ p) -
          ∑ k : Fin d,
            (p1p1Mult (-1) 1 σ τ p * (ET.paramExt1 k τ υ (p1p1Coord σ τ p) * b k) +
              ET.base.ext1 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * b k) -
              ET.paramExt1 k σ υ p * b k + ET.paramExt1 k σ τ p * b k) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hre, hsum]
      linear_combination -(v3 υ (p1p1Coord σ υ p)) * he1
    have hd2_coc : IsP1P1Cocycle1 1 (-1) R1 d2 := by
      intro σ τ υ p hp
      have hpR : p ∈ p1p1Overlap3 R σ τ υ := h3_p1p1Domain_mono hR1 hR1R hp
      have hv3τ := hv3_eq τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR1 σ τ υ hp)
      simp only [p1p1CechDelta0, p1p1Read, d3, h3_p1p1Coord_comp] at hv3τ
      have hv3_sub : v3 τ (p1p1Coord σ τ p) =
          p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * v3 υ (p1p1Coord σ υ p) +
            ∑ k : Fin d, ET.paramExt3 k τ υ (p1p1Coord σ τ p) * b k := by
        linear_combination hv3τ
      have he2 := (hET.1.2.2 σ τ υ p hpR).2
      simp only [p1p1CechDelta1, p1p1Read, d2, h3_p1p1Coord_comp]
      rw [hv3_sub]
      have hsum : ∑ k : Fin d,
          (p1p1Mult 1 (-1) σ τ p * (ET.paramExt2 k τ υ (p1p1Coord σ τ p) * b k) +
            ET.base.ext2 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * b k) -
            ET.paramExt2 k σ υ p * b k + ET.paramExt2 k σ τ p * b k) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hk := (hET.2.2 k σ τ υ p hpR).2.1
        simp only [p1p1Read] at hk
        linear_combination (b k) * hk
      simp only [mul_neg, mul_add, Finset.mul_sum]
      have hre : -(p1p1Mult 1 (-1) σ τ p * (ET.base.ext2 τ υ (p1p1Coord σ τ p) * v3 υ (p1p1Coord σ υ p)) +
          ∑ x : Fin d, p1p1Mult 1 (-1) σ τ p * (ET.paramExt2 x τ υ (p1p1Coord σ τ p) * b x)) -
          -(ET.base.ext2 σ υ p * v3 υ (p1p1Coord σ υ p) + ∑ x : Fin d, ET.paramExt2 x σ υ p * b x) +
          -(ET.base.ext2 σ τ p * (p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * v3 υ (p1p1Coord σ υ p)) +
            ∑ x : Fin d, ET.base.ext2 σ τ p * (ET.paramExt3 x τ υ (p1p1Coord σ τ p) * b x) +
            ∑ x : Fin d, ET.paramExt2 x σ τ p * b x) =
          -(v3 υ (p1p1Coord σ υ p)) *
            (p1p1Mult 1 (-1) σ τ p * ET.base.ext2 τ υ (p1p1Coord σ τ p) +
              ET.base.ext2 σ τ p * p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) - ET.base.ext2 σ υ p) -
          ∑ k : Fin d,
            (p1p1Mult 1 (-1) σ τ p * (ET.paramExt2 k τ υ (p1p1Coord σ τ p) * b k) +
              ET.base.ext2 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * b k) -
              ET.paramExt2 k σ υ p * b k + ET.paramExt2 k σ τ p * b k) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hre, hsum]
      linear_combination -(v3 υ (p1p1Coord σ υ p)) * he2
    obtain ⟨v1, hv1_diff, hv1_eq⟩ :=
      hH1 (-1) 1 R1 R' d1 (le_refl _) (by norm_num) hR' hR'1 hd1_diff hd1_coc
    obtain ⟨v2, hv2_diff, hv2_eq⟩ :=
      hH1 1 (-1) R1 R' d2 (by norm_num) (le_refl _) hR' hR'1 hd2_diff hd2_coc
    refine ⟨v1, v2, v3, hv1_diff, hv2_diff,
      fun σ => (hv3_diff σ).mono (h3_p1p1Domain_mono hR' hR'1),
      fun k _ => differentiableOn_const (b k), fun σ τ p hp => ?_⟩
    have h1 := hv1_eq σ τ p hp
    have h2 := hv2_eq σ τ p hp
    have h3 := hv3_eq σ τ p (h3_p1p1Domain_mono hR' hR'1 hp)
    simp only [p1p1CechDelta0, d1, d2, d3] at h1 h2 h3
    refine ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3, fun k => ?_⟩
    simp [p1p1Read, p1p1Mult, p1FactorMult]
  · -- Adding any c : Fin 4 → ℂ to a lift of b
    intro v1b v2b v3b b hvb c
    obtain ⟨v1c, v2c, hvc⟩ := hbase.1 c
    refine ⟨fun σ p => v1b σ p + v1c σ p, fun σ p => v2b σ p + v2c σ p,
      fun σ => ((hvb.1 σ).mono (h3_p1p1Domain_mono hR' hRR')).add (hvc.1 σ),
      fun σ => ((hvb.2.1 σ).mono (h3_p1p1Domain_mono hR' hRR')).add (hvc.2.1 σ),
      fun σ => ((hvb.2.2.1 σ).mono (h3_p1p1Domain_mono hR' hRR')).add (hvc.2.2.1 σ),
      fun k _ => differentiableOn_const (b k), fun σ τ p hp => ?_⟩
    have hb := hvb.2.2.2.2 σ τ p (h3_p1p1Domain_mono hR' hRR' hp)
    have hc := hvc.2.2.2 σ τ p hp
    simp only [p1p1Read] at hb hc ⊢
    refine ⟨by linear_combination hb.1 + hc.1, by linear_combination hb.2.1 + hc.2.1,
      by linear_combination hb.2.2.1 + hc.2.2, hb.2.2.2⟩
  · -- Unique constant b : Fin d → ℂ for w
    intro v1 v2 v3 w hw
    have hw_const : ∀ k : Fin d, ∃ bk : ℂ, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = bk := by
      intro k
      have hcoc : IsP1P1Cocycle0 0 0 R (w k) := fun σ τ p hp => by
        simp only [p1p1CechDelta0, sub_eq_zero]
        exact (hw.2.2.2.2 σ τ p hp).2.2.2 k |>.symm
      obtain ⟨C, hC⟩ := hH0 0 0 R (w k) hR (hw.2.2.2.1 k) hcoc
      refine ⟨C 0 0, fun σ p hp => ?_⟩
      rw [hC σ p hp]
      simp [p1p1PolyChart]
    choose b hb using hw_const
    refine ⟨b, hb, fun b' hb' => ?_⟩
    funext k
    have h0mem : ((0 : ℂ), (0 : ℂ)) ∈ p1p1ChartDomain R := by
      refine ⟨⟨by simpa using (by linarith : (0 : ℝ) < R), False.elim⟩,
        ⟨by simpa using (by linarith : (0 : ℝ) < R), False.elim⟩⟩
    rw [← hb' k (false, false) (0, 0) h0mem, hb k (false, false) (0, 0) h0mem]
  · -- Unique c : Fin 4 → ℂ for difference of two total sections with same w
    intro v1 v2 v3 v1' v2' v3' w w' hv hv' hww'
    have hdiff : IsH3NormalSection R ET.base
        (fun σ p => v1 σ p - v1' σ p)
        (fun σ p => v2 σ p - v2' σ p)
        (fun σ p => v3 σ p - v3' σ p) := by
      refine ⟨fun σ => (hv.1 σ).sub (hv'.1 σ),
        fun σ => (hv.2.1 σ).sub (hv'.2.1 σ),
        fun σ => (hv.2.2.1 σ).sub (hv'.2.2.1 σ), fun σ τ p hp => ?_⟩
      have h1 := hv.2.2.2.2 σ τ p hp
      have h2 := hv'.2.2.2.2 σ τ p hp
      have hweq : ∀ k : Fin d, w k τ (p1p1Coord σ τ p) = w' k τ (p1p1Coord σ τ p) := fun k =>
        hww' k τ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_chart hR σ τ hp)
      simp only [p1p1Read] at h1 h2 ⊢
      have hsum1 : ∑ k : Fin d, ET.paramExt1 k σ τ p * w k τ (p1p1Coord σ τ p) =
          ∑ k : Fin d, ET.paramExt1 k σ τ p * w' k τ (p1p1Coord σ τ p) :=
        Finset.sum_congr rfl fun k _ => by rw [hweq k]
      have hsum2 : ∑ k : Fin d, ET.paramExt2 k σ τ p * w k τ (p1p1Coord σ τ p) =
          ∑ k : Fin d, ET.paramExt2 k σ τ p * w' k τ (p1p1Coord σ τ p) :=
        Finset.sum_congr rfl fun k _ => by rw [hweq k]
      have hsum3 : ∑ k : Fin d, ET.paramExt3 k σ τ p * w k τ (p1p1Coord σ τ p) =
          ∑ k : Fin d, ET.paramExt3 k σ τ p * w' k τ (p1p1Coord σ τ p) :=
        Finset.sum_congr rfl fun k _ => by rw [hweq k]
      have h1_1 := h1.1; have h2_1 := h2.1
      have h1_2 := h1.2.1; have h2_2 := h2.2.1
      have h1_3 := h1.2.2.1; have h2_3 := h2.2.2.1
      exact ⟨by linear_combination h1_1 - h2_1 + hsum1,
        by linear_combination h1_2 - h2_2 + hsum2,
        by linear_combination h1_3 - h2_3 + hsum3⟩
    exact hbase.2.1 _ _ _ hdiff
  · -- H^1(N_{Q/Y_tot}) = 0
    intro c1 c2 c3 cw hc
    let R1 : ℝ := (R' + 2 * R) / 3
    let R2 : ℝ := (2 * R' + R) / 3
    have hR'2 : R' < R2 := by dsimp only [R2]; linarith
    have hR21 : R2 < R1 := by dsimp only [R1, R2]; linarith
    have hR1R : R1 < R := by dsimp only [R1]; linarith
    have hR2 : 1 < R2 := lt_trans hR' hR'2
    have hR1 : 1 < R1 := lt_trans hR2 hR21
    -- Stage 1: solve cw k = δ(fw k) on R1
    have hfw_ex : ∀ k : Fin d, IsP1P1Coboundary1 0 0 R1 (cw k) := fun k =>
      hH1 0 0 R R1 (cw k) (by norm_num) (by norm_num) hR1 hR1R
        (hc.2.2.2.1 k) (fun σ τ υ p hp => (hc.2.2.2.2 σ τ υ p hp).2.2.2 k)
    choose fw hfw_diff hfw_eq using hfw_ex
    -- Stage 2: solve c3' = c3 - ∑ P3_k * fw_k = δ_{1,1}(f3) on R2
    let c3' : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => c3 σ τ p - ∑ k : Fin d, ET.paramExt3 k σ τ p * fw k τ (p1p1Coord σ τ p)
    have hc3'_diff : IsP1P1Cochain1 R1 c3' := fun σ τ =>
      ((hc.2.2.1 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).sub
        (DifferentiableOn.fun_sum fun k _ =>
          (((hET.2.1 k).2.2 σ τ).mono (h3_p1p1Domain_mono hR1 hR1R)).mul
            ((hfw_diff k τ).comp (h3_p1p1Coord_diff hR1 σ τ) (h3_p1p1Coord_maps_chart hR1 σ τ)))
    have hc3'_coc : IsP1P1Cocycle1 1 1 R1 c3' := by
      intro σ τ υ p hp
      have hpR : p ∈ p1p1Overlap3 R σ τ υ := h3_p1p1Domain_mono hR1 hR1R hp
      have hc3_eq := (hc.2.2.2.2 σ τ υ p hpR).2.2.1
      have hsum : ∑ k : Fin d,
          (ET.paramExt3 k σ τ p * cw k τ υ (p1p1Coord σ τ p) +
            (p1p1Mult 1 1 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) -
              ET.paramExt3 k σ υ p * fw k υ (p1p1Coord σ υ p) +
              ET.paramExt3 k σ τ p * fw k τ (p1p1Coord σ τ p))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hfwk := hfw_eq k τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR1 σ τ υ hp)
        simp only [p1p1CechDelta0, p1p1Read, p1p1Mult, p1FactorMult, h3_p1p1Coord_comp] at hfwk
        have hfwk' : cw k τ υ (p1p1Coord σ τ p) = fw k υ (p1p1Coord σ υ p) - fw k τ (p1p1Coord σ τ p) := by
          simpa using hfwk
        have hk := (hET.2.2 k σ τ υ p hpR).2.2
        simp only [p1p1Read] at hk
        rw [hfwk']
        linear_combination (fw k υ (p1p1Coord σ υ p)) * hk
      simp only [p1p1CechDelta1, p1p1Read, c3', h3_p1p1Coord_comp] at hc3_eq ⊢
      simp only [mul_sub, Finset.mul_sum]
      have hre : p1p1Mult 1 1 σ τ p * c3 τ υ (p1p1Coord σ τ p) -
          ∑ x : Fin d, p1p1Mult 1 1 σ τ p * (ET.paramExt3 x τ υ (p1p1Coord σ τ p) * fw x υ (p1p1Coord σ υ p)) -
          (c3 σ υ p - ∑ x : Fin d, ET.paramExt3 x σ υ p * fw x υ (p1p1Coord σ υ p)) +
          (c3 σ τ p - ∑ x : Fin d, ET.paramExt3 x σ τ p * fw x τ (p1p1Coord σ τ p)) =
          (p1p1Mult 1 1 σ τ p * c3 τ υ (p1p1Coord σ τ p) - c3 σ υ p + c3 σ τ p +
            ∑ k : Fin d, ET.paramExt3 k σ τ p * cw k τ υ (p1p1Coord σ τ p)) -
          ∑ k : Fin d,
            (ET.paramExt3 k σ τ p * cw k τ υ (p1p1Coord σ τ p) +
              (p1p1Mult 1 1 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) -
                ET.paramExt3 k σ υ p * fw k υ (p1p1Coord σ υ p) +
                ET.paramExt3 k σ τ p * fw k τ (p1p1Coord σ τ p))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hre, hc3_eq, hsum, sub_self]
    obtain ⟨f3, hf3_diff, hf3_eq⟩ :=
      hH1 1 1 R1 R2 c3' (by norm_num) (by norm_num) hR2 hR21 hc3'_diff hc3'_coc
    -- Stage 3: solve c1', c2' on R'
    let c1' : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => c1 σ τ p - ET.base.ext1 σ τ p * f3 τ (p1p1Coord σ τ p) -
        ∑ k : Fin d, ET.paramExt1 k σ τ p * fw k τ (p1p1Coord σ τ p)
    let c2' : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
      fun σ τ p => c2 σ τ p - ET.base.ext2 σ τ p * f3 τ (p1p1Coord σ τ p) -
        ∑ k : Fin d, ET.paramExt2 k σ τ p * fw k τ (p1p1Coord σ τ p)
    have hR2R : R2 < R := lt_trans hR21 hR1R
    have hc1'_diff : IsP1P1Cochain1 R2 c1' := fun σ τ =>
      (((hc.1 σ τ).mono (h3_p1p1Domain_mono hR2 hR2R)).sub
        (((hET.1.1 σ τ).mono (h3_p1p1Domain_mono hR2 hR2R)).mul
          ((hf3_diff τ).comp (h3_p1p1Coord_diff hR2 σ τ) (h3_p1p1Coord_maps_chart hR2 σ τ)))).sub
        (DifferentiableOn.fun_sum fun k _ =>
          (((hET.2.1 k).1 σ τ).mono (h3_p1p1Domain_mono hR2 hR2R)).mul
            (((hfw_diff k τ).mono (h3_p1p1Domain_mono hR2 hR21)).comp
              (h3_p1p1Coord_diff hR2 σ τ) (h3_p1p1Coord_maps_chart hR2 σ τ)))
    have hc2'_diff : IsP1P1Cochain1 R2 c2' := fun σ τ =>
      (((hc.2.1 σ τ).mono (h3_p1p1Domain_mono hR2 hR2R)).sub
        (((hET.1.2.1 σ τ).mono (h3_p1p1Domain_mono hR2 hR2R)).mul
          ((hf3_diff τ).comp (h3_p1p1Coord_diff hR2 σ τ) (h3_p1p1Coord_maps_chart hR2 σ τ)))).sub
        (DifferentiableOn.fun_sum fun k _ =>
          (((hET.2.1 k).2.1 σ τ).mono (h3_p1p1Domain_mono hR2 hR2R)).mul
            (((hfw_diff k τ).mono (h3_p1p1Domain_mono hR2 hR21)).comp
              (h3_p1p1Coord_diff hR2 σ τ) (h3_p1p1Coord_maps_chart hR2 σ τ)))
    have hc1'_coc : IsP1P1Cocycle1 (-1) 1 R2 c1' := by
      intro σ τ υ p hp
      have hpR1 : p ∈ p1p1Overlap3 R1 σ τ υ := h3_p1p1Domain_mono hR2 hR21 hp
      have hpR : p ∈ p1p1Overlap3 R σ τ υ := h3_p1p1Domain_mono hR2 hR2R hp
      have hcoc1 := (hc.2.2.2.2 σ τ υ p hpR).1
      have he1 := (hET.1.2.2 σ τ υ p hpR).1
      have hf3τ := hf3_eq τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR2 σ τ υ hp)
      simp only [p1p1CechDelta0, p1p1Read, c3', h3_p1p1Coord_comp] at hf3τ
      have hc3τ : c3 τ υ (p1p1Coord σ τ p) =
          p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * f3 υ (p1p1Coord σ υ p) - f3 τ (p1p1Coord σ τ p) +
            ∑ k : Fin d, ET.paramExt3 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p) := by
        linear_combination hf3τ
      have hsum : ∑ k : Fin d,
          (ET.paramExt1 k σ τ p * cw k τ υ (p1p1Coord σ τ p) +
            ET.base.ext1 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) +
            (p1p1Mult (-1) 1 σ τ p * (ET.paramExt1 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) -
              ET.paramExt1 k σ υ p * fw k υ (p1p1Coord σ υ p) +
              ET.paramExt1 k σ τ p * fw k τ (p1p1Coord σ τ p))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hfwk := hfw_eq k τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR1 σ τ υ hpR1)
        simp only [p1p1CechDelta0, p1p1Read, p1p1Mult, p1FactorMult, h3_p1p1Coord_comp] at hfwk
        have hfwk' : cw k τ υ (p1p1Coord σ τ p) = fw k υ (p1p1Coord σ υ p) - fw k τ (p1p1Coord σ τ p) := by
          simpa using hfwk
        have hk := (hET.2.2 k σ τ υ p hpR).1
        simp only [p1p1Read] at hk
        rw [hfwk']
        linear_combination (fw k υ (p1p1Coord σ υ p)) * hk
      simp only [p1p1CechDelta1, p1p1Read, c1', h3_p1p1Coord_comp] at hcoc1 ⊢
      rw [hc3τ] at hcoc1
      simp only [mul_add, mul_sub, Finset.mul_sum] at hcoc1 ⊢
      have hre : p1p1Mult (-1) 1 σ τ p * c1 τ υ (p1p1Coord σ τ p) -
          p1p1Mult (-1) 1 σ τ p * (ET.base.ext1 τ υ (p1p1Coord σ τ p) * f3 υ (p1p1Coord σ υ p)) -
          ∑ x : Fin d, p1p1Mult (-1) 1 σ τ p * (ET.paramExt1 x τ υ (p1p1Coord σ τ p) * fw x υ (p1p1Coord σ υ p)) -
          (c1 σ υ p - ET.base.ext1 σ υ p * f3 υ (p1p1Coord σ υ p) -
            ∑ x : Fin d, ET.paramExt1 x σ υ p * fw x υ (p1p1Coord σ υ p)) +
          (c1 σ τ p - ET.base.ext1 σ τ p * f3 τ (p1p1Coord σ τ p) -
            ∑ x : Fin d, ET.paramExt1 x σ τ p * fw x τ (p1p1Coord σ τ p)) =
          (p1p1Mult (-1) 1 σ τ p * c1 τ υ (p1p1Coord σ τ p) +
            (ET.base.ext1 σ τ p * (p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * f3 υ (p1p1Coord σ υ p)) -
              ET.base.ext1 σ τ p * f3 τ (p1p1Coord σ τ p) +
              ∑ x : Fin d, ET.base.ext1 σ τ p * (ET.paramExt3 x τ υ (p1p1Coord σ τ p) * fw x υ (p1p1Coord σ υ p))) +
            ∑ k : Fin d, ET.paramExt1 k σ τ p * cw k τ υ (p1p1Coord σ τ p) -
            c1 σ υ p + c1 σ τ p) -
          f3 υ (p1p1Coord σ υ p) *
            (p1p1Mult (-1) 1 σ τ p * ET.base.ext1 τ υ (p1p1Coord σ τ p) +
              ET.base.ext1 σ τ p * p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) - ET.base.ext1 σ υ p) -
          ∑ k : Fin d,
            (ET.paramExt1 k σ τ p * cw k τ υ (p1p1Coord σ τ p) +
              ET.base.ext1 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) +
              (p1p1Mult (-1) 1 σ τ p * (ET.paramExt1 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) -
                ET.paramExt1 k σ υ p * fw k υ (p1p1Coord σ υ p) +
                ET.paramExt1 k σ τ p * fw k τ (p1p1Coord σ τ p))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hre, hcoc1, hsum]
      linear_combination -(f3 υ (p1p1Coord σ υ p)) * he1
    have hc2'_coc : IsP1P1Cocycle1 1 (-1) R2 c2' := by
      intro σ τ υ p hp
      have hpR1 : p ∈ p1p1Overlap3 R1 σ τ υ := h3_p1p1Domain_mono hR2 hR21 hp
      have hpR : p ∈ p1p1Overlap3 R σ τ υ := h3_p1p1Domain_mono hR2 hR2R hp
      have hcoc2 := (hc.2.2.2.2 σ τ υ p hpR).2.1
      have he2 := (hET.1.2.2 σ τ υ p hpR).2
      have hf3τ := hf3_eq τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR2 σ τ υ hp)
      simp only [p1p1CechDelta0, p1p1Read, c3', h3_p1p1Coord_comp] at hf3τ
      have hc3τ : c3 τ υ (p1p1Coord σ τ p) =
          p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * f3 υ (p1p1Coord σ υ p) - f3 τ (p1p1Coord σ τ p) +
            ∑ k : Fin d, ET.paramExt3 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p) := by
        linear_combination hf3τ
      have hsum : ∑ k : Fin d,
          (ET.paramExt2 k σ τ p * cw k τ υ (p1p1Coord σ τ p) +
            ET.base.ext2 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) +
            (p1p1Mult 1 (-1) σ τ p * (ET.paramExt2 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) -
              ET.paramExt2 k σ υ p * fw k υ (p1p1Coord σ υ p) +
              ET.paramExt2 k σ τ p * fw k τ (p1p1Coord σ τ p))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hfwk := hfw_eq k τ υ (p1p1Coord σ τ p) (h3_p1p1Coord_maps_overlap hR1 σ τ υ hpR1)
        simp only [p1p1CechDelta0, p1p1Read, p1p1Mult, p1FactorMult, h3_p1p1Coord_comp] at hfwk
        have hfwk' : cw k τ υ (p1p1Coord σ τ p) = fw k υ (p1p1Coord σ υ p) - fw k τ (p1p1Coord σ τ p) := by
          simpa using hfwk
        have hk := (hET.2.2 k σ τ υ p hpR).2.1
        simp only [p1p1Read] at hk
        rw [hfwk']
        linear_combination (fw k υ (p1p1Coord σ υ p)) * hk
      simp only [p1p1CechDelta1, p1p1Read, c2', h3_p1p1Coord_comp] at hcoc2 ⊢
      rw [hc3τ] at hcoc2
      simp only [mul_add, mul_sub, Finset.mul_sum] at hcoc2 ⊢
      have hre : p1p1Mult 1 (-1) σ τ p * c2 τ υ (p1p1Coord σ τ p) -
          p1p1Mult 1 (-1) σ τ p * (ET.base.ext2 τ υ (p1p1Coord σ τ p) * f3 υ (p1p1Coord σ υ p)) -
          ∑ x : Fin d, p1p1Mult 1 (-1) σ τ p * (ET.paramExt2 x τ υ (p1p1Coord σ τ p) * fw x υ (p1p1Coord σ υ p)) -
          (c2 σ υ p - ET.base.ext2 σ υ p * f3 υ (p1p1Coord σ υ p) -
            ∑ x : Fin d, ET.paramExt2 x σ υ p * fw x υ (p1p1Coord σ υ p)) +
          (c2 σ τ p - ET.base.ext2 σ τ p * f3 τ (p1p1Coord σ τ p) -
            ∑ x : Fin d, ET.paramExt2 x σ τ p * fw x τ (p1p1Coord σ τ p)) =
          (p1p1Mult 1 (-1) σ τ p * c2 τ υ (p1p1Coord σ τ p) +
            (ET.base.ext2 σ τ p * (p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) * f3 υ (p1p1Coord σ υ p)) -
              ET.base.ext2 σ τ p * f3 τ (p1p1Coord σ τ p) +
              ∑ x : Fin d, ET.base.ext2 σ τ p * (ET.paramExt3 x τ υ (p1p1Coord σ τ p) * fw x υ (p1p1Coord σ υ p))) +
            ∑ k : Fin d, ET.paramExt2 k σ τ p * cw k τ υ (p1p1Coord σ τ p) -
            c2 σ υ p + c2 σ τ p) -
          f3 υ (p1p1Coord σ υ p) *
            (p1p1Mult 1 (-1) σ τ p * ET.base.ext2 τ υ (p1p1Coord σ τ p) +
              ET.base.ext2 σ τ p * p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) - ET.base.ext2 σ υ p) -
          ∑ k : Fin d,
            (ET.paramExt2 k σ τ p * cw k τ υ (p1p1Coord σ τ p) +
              ET.base.ext2 σ τ p * (ET.paramExt3 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) +
              (p1p1Mult 1 (-1) σ τ p * (ET.paramExt2 k τ υ (p1p1Coord σ τ p) * fw k υ (p1p1Coord σ υ p)) -
                ET.paramExt2 k σ υ p * fw k υ (p1p1Coord σ υ p) +
                ET.paramExt2 k σ τ p * fw k τ (p1p1Coord σ τ p))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hre, hcoc2, hsum]
      linear_combination -(f3 υ (p1p1Coord σ υ p)) * he2
    obtain ⟨f1, hf1_diff, hf1_eq⟩ :=
      hH1 (-1) 1 R2 R' c1' (le_refl _) (by norm_num) hR' hR'2 hc1'_diff hc1'_coc
    obtain ⟨f2, hf2_diff, hf2_eq⟩ :=
      hH1 1 (-1) R2 R' c2' (by norm_num) (le_refl _) hR' hR'2 hc2'_diff hc2'_coc
    refine ⟨f1, f2, f3, fw, hf1_diff, hf2_diff,
      fun σ => (hf3_diff σ).mono (h3_p1p1Domain_mono hR' hR'2),
      fun k σ => (hfw_diff k σ).mono (h3_p1p1Domain_mono hR' (lt_trans hR'2 hR21)),
      fun σ τ p hp => ?_⟩
    have h1 := hf1_eq σ τ p hp
    have h2 := hf2_eq σ τ p hp
    have h3 := hf3_eq σ τ p (h3_p1p1Domain_mono hR' hR'2 hp)
    simp only [p1p1CechDelta0, c1', c2', c3'] at h1 h2 h3 ⊢
    refine ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3, fun k => ?_⟩
    exact hfw_eq k σ τ p (h3_p1p1Domain_mono hR' (lt_trans hR'2 hR21) hp)

private lemma h3_part1d
    (hH0 : T_p1p1_cech_H0) :
    ((∀ (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ), 1 < R →
        IsP1P1Cochain0 R f → IsP1P1Cocycle0 0 0 R f →
        ∃! c : ℂ, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f σ p = c) ∧
     (∀ (d : ℕ) (piTot : (Fin (4 + d) → ℂ) → (Fin d → ℂ)),
        AnalyticAt ℂ piTot 0 → piTot 0 = 0 →
        Function.Surjective (fderiv ℂ piTot 0) →
        ∃ (U_S : Set ((Fin 4 → ℂ) × (Fin d → ℂ))) (U_tot : Set (Fin (4 + d) → ℂ))
          (Psi : (Fin 4 → ℂ) × (Fin d → ℂ) → (Fin (4 + d) → ℂ))
          (PsiInv : (Fin (4 + d) → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)),
          IsOpen U_S ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ U_S ∧
          IsOpen U_tot ∧ (0 : Fin (4 + d) → ℂ) ∈ U_tot ∧
          AnalyticAt ℂ Psi (0, 0) ∧ AnalyticAt ℂ PsiInv 0 ∧
          Psi (0, 0) = 0 ∧ PsiInv 0 = (0, 0) ∧
          (∀ xb ∈ U_S, Psi xb ∈ U_tot ∧ PsiInv (Psi xb) = xb ∧ piTot (Psi xb) = xb.2) ∧
          (∀ z ∈ U_tot, PsiInv z ∈ U_S ∧ Psi (PsiInv z) = z) ∧
          (∀ v : Fin 4 → ℂ, fderiv ℂ piTot 0 (fderiv ℂ Psi (0, 0) (v, 0)) = 0) ∧
          (∀ w : Fin (4 + d) → ℂ, fderiv ℂ piTot 0 w = 0 →
            ∃! v : Fin 4 → ℂ, fderiv ℂ Psi (0, 0) (v, 0) = w))) := by
  refine ⟨?_, ?_⟩
  · intro R f hR hf_diff hf_coc
    obtain ⟨C, hC_eq⟩ := hH0 0 0 R f hR hf_diff hf_coc
    refine ⟨C 0 0, ?_, ?_⟩
    · intro σ p hp
      rw [hC_eq σ p hp]
      simp [p1p1PolyChart]
    · intro c' hc'
      have h0mem : ((0 : ℂ), (0 : ℂ)) ∈ p1p1ChartDomain R :=
        ⟨⟨by simp only [norm_zero]; linarith, False.elim⟩,
         ⟨by simp only [norm_zero]; linarith, False.elim⟩⟩
      have h1 := hc' (false, false) (0, 0) h0mem
      have h2 := hC_eq (false, false) (0, 0) h0mem
      simp only [p1p1PolyChart] at h2
      have h2' : f (false, false) (0, 0) = C 0 0 := by simpa using h2
      exact h1.symm.trans h2'
  · intro d piTot hAna hZero hSurj
    let L : (Fin (4 + d) → ℂ) →L[ℂ] (Fin d → ℂ) := fderiv ℂ piTot 0
    have hSurjLM : Function.Surjective L.toLinearMap := hSurj
    have hRange : LinearMap.range L.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hSurjLM
    have hDim := L.toLinearMap.finrank_range_add_finrank_ker
    rw [hRange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hDim
    have hKerDim : Module.finrank ℂ (LinearMap.ker L.toLinearMap) = 4 := by omega
    have hFin4 : Module.finrank ℂ (Fin 4 → ℂ) = Module.finrank ℂ (LinearMap.ker L.toLinearMap) := by
      rw [Module.finrank_fin_fun, hKerDim]
    let eKer : (Fin 4 → ℂ) ≃ₗ[ℂ] LinearMap.ker L.toLinearMap :=
      LinearEquiv.ofFinrankEq (Fin 4 → ℂ) (LinearMap.ker L.toLinearMap) hFin4
    have hker0 : ∀ v : Fin 4 → ℂ, L (eKer v : Fin (4 + d) → ℂ) = 0 := fun v => (eKer v).2
    obtain ⟨s, hs_inv⟩ := L.toLinearMap.exists_rightInverse_of_surjective hRange
    have hs_apply : ∀ b : Fin d → ℂ, L (s b) = b := fun b =>
      LinearMap.congr_fun hs_inv b
    let phiLM : ((Fin 4 → ℂ) × (Fin d → ℂ)) →ₗ[ℂ] (Fin (4 + d) → ℂ) :=
      { toFun := fun xb => (eKer xb.1 : Fin (4 + d) → ℂ) + s xb.2
        map_add' := fun x y => by simp [map_add]; abel
        map_smul' := fun c x => by simp [map_smul] }
    have hphi_inj : Function.Injective phiLM := by
      intro x y hxy
      have hLxy : L (phiLM x) = L (phiLM y) := congrArg L hxy
      have hLx : L (phiLM x) = x.2 := by
        change L ((eKer x.1 : Fin (4 + d) → ℂ) + s x.2) = x.2
        rw [map_add, hker0, zero_add, hs_apply]
      have hLy : L (phiLM y) = y.2 := by
        change L ((eKer y.1 : Fin (4 + d) → ℂ) + s y.2) = y.2
        rw [map_add, hker0, zero_add, hs_apply]
      have hx2 : x.2 = y.2 := by rw [← hLx, ← hLy, hLxy]
      have h1 : (eKer x.1 : Fin (4 + d) → ℂ) = (eKer y.1 : Fin (4 + d) → ℂ) := by
        have hxy' : (eKer x.1 : Fin (4 + d) → ℂ) + s x.2 =
            (eKer y.1 : Fin (4 + d) → ℂ) + s y.2 := hxy
        rw [hx2] at hxy'
        exact add_right_cancel hxy'
      have hx1 : x.1 = y.1 := eKer.injective (Subtype.ext h1)
      exact Prod.ext hx1 hx2
    have hphi_surj : Function.Surjective phiLM := by
      intro w
      have hker : w - s (L w) ∈ LinearMap.ker L.toLinearMap := by
        change L (w - s (L w)) = 0
        rw [map_sub, hs_apply, sub_self]
      refine ⟨(eKer.symm ⟨w - s (L w), hker⟩, L w), ?_⟩
      change (eKer (eKer.symm ⟨w - s (L w), hker⟩) : Fin (4 + d) → ℂ) + s (L w) = w
      rw [LinearEquiv.apply_symm_apply]
      simp
    let eLin : ((Fin 4 → ℂ) × (Fin d → ℂ)) ≃L[ℂ] (Fin (4 + d) → ℂ) :=
      (LinearEquiv.ofBijective phiLM ⟨hphi_inj, hphi_surj⟩).toContinuousLinearEquiv
    have heLin_snd : ∀ z : Fin (4 + d) → ℂ, (eLin.symm z).2 = L z := by
      intro z
      have h1 : phiLM (eLin.symm z) = z := eLin.apply_symm_apply z
      have h2 : L (phiLM (eLin.symm z)) = (eLin.symm z).2 := by
        change L ((eKer (eLin.symm z).1 : Fin (4 + d) → ℂ) + s (eLin.symm z).2) = (eLin.symm z).2
        rw [map_add, hker0, zero_add, hs_apply]
      rw [← h2, h1]
    let p1 : (Fin (4 + d) → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
      (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin d → ℂ)).comp eLin.symm.toContinuousLinearMap
    let F : (Fin (4 + d) → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ) := fun z => (p1 z, piTot z)
    have hF0 : F 0 = (0, 0) := by
      simp [F, p1, hZero]
    have hF_ana : AnalyticAt ℂ F 0 := (p1.analyticAt 0).prod hAna
    have hF_fd : HasFDerivAt F (eLin.symm.toContinuousLinearMap) 0 := by
      have h1 : HasFDerivAt p1 p1 0 := p1.hasFDerivAt
      have h2 : HasFDerivAt piTot L 0 := hAna.differentiableAt.hasFDerivAt
      have hprod : HasFDerivAt F (p1.prod L) 0 := h1.prodMk h2
      have heq : p1.prod L = eLin.symm.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext; intro z
        apply Prod.ext
        · rfl
        · exact (heLin_snd z).symm
      rwa [heq] at hprod
    have hF_strict : HasStrictFDerivAt F (eLin.symm : (Fin (4 + d) → ℂ) →L[ℂ] _) 0 :=
      hF_ana.hasStrictFDerivAt.congr_fderiv hF_fd.fderiv
    let e := hF_strict.toOpenPartialHomeomorph F
    have h0src : (0 : Fin (4 + d) → ℂ) ∈ e.source := hF_strict.mem_toOpenPartialHomeomorph_source
    have he_coe : (e : (Fin (4 + d) → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)) = F :=
      hF_strict.toOpenPartialHomeomorph_coe
    have he0 : e 0 = (0, 0) := by rw [he_coe]; exact hF0
    have h0tgt : ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ e.target := by
      rw [← he0]; exact e.map_source h0src
    have he_ana : AnalyticAt ℂ e 0 := by rw [he_coe]; exact hF_ana
    have he_fd : fderiv ℂ e 0 = (eLin.symm : (Fin (4 + d) → ℂ) →L[ℂ] _) := by
      rw [he_coe]; exact hF_fd.fderiv
    have hPsi_ana : AnalyticAt ℂ e.symm (0, 0) := by
      have h := e.analyticAt_symm' h0src he_ana he_fd
      rw [he0] at h
      exact h
    have hPsi_fd : HasFDerivAt e.symm (eLin : ((Fin 4 → ℂ) × (Fin d → ℂ)) →L[ℂ] _) (0, 0) := by
      have h := hF_strict.to_localInverse.hasFDerivAt
      rw [HasStrictFDerivAt.localInverse_def] at h
      change HasFDerivAt e.symm (eLin : ((Fin 4 → ℂ) × (Fin d → ℂ)) →L[ℂ] _) (F 0) at h
      rw [hF0] at h
      exact h
    refine ⟨e.target, e.source, e.symm, F, e.open_target, h0tgt, e.open_source, h0src,
      hPsi_ana, hF_ana, ?_, hF0, ?_, ?_, ?_, ?_⟩
    · rw [← he0]; exact e.left_inv h0src
    · intro xb hxb
      have h1 : e.symm xb ∈ e.source := e.map_target hxb
      have h2 : F (e.symm xb) = xb := by
        rw [← he_coe]; exact e.right_inv hxb
      exact ⟨h1, h2, congrArg Prod.snd h2⟩
    · intro z hz
      have h1 : F z ∈ e.target := by rw [← he_coe]; exact e.map_source hz
      have h2 : e.symm (F z) = z := by rw [← he_coe]; exact e.left_inv hz
      exact ⟨h1, h2⟩
    · intro v
      rw [hPsi_fd.fderiv]
      change L ((eKer v : Fin (4 + d) → ℂ) + s 0) = 0
      rw [map_zero, add_zero]
      exact (eKer v).2
    · intro w hw
      refine ⟨eKer.symm ⟨w, hw⟩, ?_, ?_⟩
      · rw [hPsi_fd.fderiv]
        change (eKer (eKer.symm ⟨w, hw⟩) : Fin (4 + d) → ℂ) + s 0 = w
        rw [map_zero, add_zero, LinearEquiv.apply_symm_apply]
      · intro v hv
        rw [hPsi_fd.fderiv] at hv
        have hv' : (eKer v : Fin (4 + d) → ℂ) = w := by
          have : (eKer v : Fin (4 + d) → ℂ) + s 0 = w := hv
          simpa using this
        have hsub : eKer v = ⟨w, hw⟩ := Subtype.ext hv'
        rw [← hsub, LinearEquiv.symm_apply_apply]

/-! ### Private Helpers for Part 2 (Segre First-Jet Matrix and Incidence Rank) -/

private lemma h3_part2 :
    (∀ rho zeta : ℂ,
      (∀ y : Fin 3 → ℂ, ∃ v : Fin 4 → ℂ, (h3SegreJetMatrix rho zeta).mulVec v = y) ∧
      (∀ v : Fin 4 → ℂ,
        (h3SegreJetMatrix rho zeta).mulVec v = 0 ↔ ∃ c : ℂ, v = c • h3SegreKernelVec rho zeta) ∧
      h3SegreKernelVec rho zeta ≠ 0 ∧
      h3SegreQuadricForm (h3SegreKernelVec rho zeta) = 0 ∧
      (∀ y : (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3RelIncidenceDiff rho zeta v = y) ∧
      (∀ v, h3RelIncidenceDiff rho zeta v = 0 ↔
        ∃ c : ℂ, v = (c • h3SegreKernelVec rho zeta, (0, 0))) ∧
      ∀ (d : ℕ),
        (∀ y : (Fin d → ℂ) × (Fin 3 → ℂ) × (ℂ × ℂ),
          ∃ v, h3TotIncidenceDiff (d := d) rho zeta v = y) ∧
        (∀ v, h3TotIncidenceDiff (d := d) rho zeta v = 0 ↔
          ∃ c : ℂ, v = (0, c • h3SegreKernelVec rho zeta, (0, 0)))) ∧
    h3SegreQuadricMatrix.det = (1 / 16 : ℂ) ∧
    (∀ v : Fin 4 → ℂ, dotProduct v (h3SegreQuadricMatrix.mulVec v) = h3SegreQuadricForm v) ∧
    (∀ v : Fin 4 → ℂ, h3SegreQuadricForm v = 0 → v 3 ≠ 0 →
      v = (v 3) • h3SegreKernelVec (-(v 2 / v 3)) (-(v 1 / v 3))) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → h3SegreQuadricForm v = 0 →
      ∃ a b : Fin 2 → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ v = ![a 0 * b 0, a 0 * b 1, a 1 * b 0, a 1 * b 1]) := by
  have hsegre : ∀ rho zeta : ℂ,
      (∀ y : Fin 3 → ℂ, ∃ v : Fin 4 → ℂ, (h3SegreJetMatrix rho zeta).mulVec v = y) ∧
      (∀ v : Fin 4 → ℂ,
        (h3SegreJetMatrix rho zeta).mulVec v = 0 ↔ ∃ c : ℂ, v = c • h3SegreKernelVec rho zeta) ∧
      h3SegreKernelVec rho zeta ≠ 0 ∧
      h3SegreQuadricForm (h3SegreKernelVec rho zeta) = 0 := by
    intro rho zeta
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y
      refine ⟨![y 0 - rho * y 1 - zeta * y 2, y 1, y 2, 0], ?_⟩
      ext i
      fin_cases i
      · simp [h3SegreJetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      · simp [h3SegreJetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [h3SegreJetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · intro v
      constructor
      · intro hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        have h2 := congrFun hv 2
        simp [h3SegreJetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
        refine ⟨v 3, ?_⟩
        ext i
        fin_cases i
        · change v 0 = v 3 * (rho * zeta)
          linear_combination h0 - rho * h1 - zeta * h2
        · change v 1 = v 3 * (-zeta)
          linear_combination h1
        · change v 2 = v 3 * (-rho)
          linear_combination h2
        · change v 3 = v 3 * 1
          ring
      · rintro ⟨c, rfl⟩
        ext i
        fin_cases i <;>
          simp [h3SegreJetMatrix, h3SegreKernelVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
    · intro h
      have h3 := congrFun h 3
      simp [h3SegreKernelVec] at h3
    · simp [h3SegreQuadricForm, h3SegreKernelVec]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rho zeta
    have ⟨hsurj, hker, hne, hquad⟩ := hsegre rho zeta
    refine ⟨hsurj, hker, hne, hquad, ?_, ?_, fun d => ⟨?_, ?_⟩⟩
    · intro ⟨y1, y2⟩
      obtain ⟨v1, hv1⟩ := hsurj y1
      exact ⟨(v1, y2), Prod.ext hv1 rfl⟩
    · intro ⟨v1, v2⟩
      simp only [h3RelIncidenceDiff, Prod.mk_eq_zero]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨c, rfl⟩ := (hker v1).mp h1
        exact ⟨c, Prod.ext rfl h2⟩
      · rintro ⟨c, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨(hker _).mpr ⟨c, rfl⟩, rfl⟩
    · intro ⟨y0, y1, y2⟩
      obtain ⟨v1, hv1⟩ := hsurj y1
      exact ⟨(y0, v1, y2), Prod.ext rfl (Prod.ext hv1 rfl)⟩
    · intro ⟨v0, v1, v2⟩
      simp only [h3TotIncidenceDiff, h3RelIncidenceDiff, Prod.mk_eq_zero]
      constructor
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨c, rfl⟩ := (hker v1).mp h1
        exact ⟨c, Prod.ext h0 (Prod.ext rfl h2)⟩
      · rintro ⟨c, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h23⟩
        rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        exact ⟨rfl, (hker _).mpr ⟨c, rfl⟩, rfl⟩
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [h3SegreQuadricMatrix, Matrix.det_fin_three, Fin.succAbove]
    norm_num
  · intro v
    simp [h3SegreQuadricMatrix, h3SegreQuadricForm, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · intro v hv hv3
    simp only [h3SegreQuadricForm] at hv
    ext i
    fin_cases i
    · change v 0 = v 3 * (-(v 2 / v 3) * -(v 1 / v 3))
      field_simp [hv3]
      linear_combination hv
    · change v 1 = v 3 * -(-(v 1 / v 3))
      field_simp [hv3]
    · change v 2 = v 3 * -(-(v 2 / v 3))
      field_simp [hv3]
    · change v 3 = v 3 * 1
      ring
  · intro v hv hq
    simp only [h3SegreQuadricForm] at hq
    by_cases h0 : v 0 ≠ 0
    · refine ⟨![1, v 2 / v 0], ![v 0, v 1], ?_, ?_, ?_⟩
      · intro h; have := congrFun h 0; simp at this
      · intro h; have := congrFun h 0; simp at this; exact h0 this
      · ext i
        fin_cases i
        · change v 0 = 1 * v 0; ring
        · change v 1 = 1 * v 1; ring
        · change v 2 = (v 2 / v 0) * v 0; field_simp [h0]
        · change v 3 = (v 2 / v 0) * v 1; field_simp [h0]; linear_combination hq
    · have h0' : v 0 = 0 := Classical.not_not.mp h0
      rw [h0', zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hq
      rcases hq with h1 | h2
      · by_cases h2' : v 2 ≠ 0
        · refine ⟨![0, 1], ![v 2, v 3], ?_, ?_, ?_⟩
          · intro h; have := congrFun h 1; simp at this
          · intro h; have := congrFun h 0; simp at this; exact h2' this
          · ext i; fin_cases i <;> simp [h0', h1]
        · have h2'' : v 2 = 0 := Classical.not_not.mp h2'
          have h3 : v 3 ≠ 0 := by
            intro h3; apply hv; ext i; fin_cases i <;> simp [h0', h1, h2'', h3]
          refine ⟨![0, 1], ![0, v 3], ?_, ?_, ?_⟩
          · intro h; have := congrFun h 1; simp at this
          · intro h; have := congrFun h 1; simp at this; exact h3 this
          · ext i; fin_cases i <;> simp [h0', h1, h2'']
      · refine ⟨![v 1, v 3], ![0, 1], ?_, ?_, ?_⟩
        · intro h
          have ha0 := congrFun h 0
          have ha1 := congrFun h 1
          simp at ha0 ha1
          apply hv; ext i; fin_cases i <;> simp [h0', h2, ha0, ha1]
        · intro h; have := congrFun h 1; simp at this
        · ext i; fin_cases i <;> simp [h0', h2]

/-! ### Private Helpers for Part 3 (4-Grid-Point Evaluation and Local Classifying-Map Uniqueness) -/

private lemma h3_part3 :
    ((∀ rho0 rho1 zeta0 zeta1 : ℂ,
      (h3GridEvalMatrix rho0 rho1 zeta0 zeta1).det =
        -((rho1 - rho0) ^ 2 * (zeta1 - zeta0) ^ 2) ∧
      (IsUnit (h3GridEvalMatrix rho0 rho1 zeta0 zeta1).det ↔ rho0 ≠ rho1 ∧ zeta0 ≠ zeta1)) ∧
     (h3GridEvalMatrix 0 1 0 1).det = -1 ∧
     (∀ (d : ℕ) (rho0 rho1 zeta0 zeta1 : ℂ) (G : (Fin 4 → ℂ) → (ℂ × ℂ) → ℂ)
        (M : Matrix (Fin 4) (Fin 4) ℂ),
        rho0 ≠ rho1 → zeta0 ≠ zeta1 → IsUnit M.det →
        AnalyticAt ℂ (h3GridEval4 G rho0 rho1 zeta0 zeta1) 0 →
        HasFDerivAt (h3GridEval4 G rho0 rho1 zeta0 zeta1)
          (Matrix.toLin' (h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M)).toContinuousLinearMap 0 →
        ∃ W ∈ 𝓝 (0 : Fin 4 → ℂ),
          Set.InjOn (h3GridEval4 G rho0 rho1 zeta0 zeta1) W ∧
          ∀ c1 c2 : (Fin d → ℂ) → (Fin 4 → ℂ),
            c1 0 = 0 → c2 0 = 0 → ContinuousAt c1 0 → ContinuousAt c2 0 →
            (∀ᶠ b in 𝓝 (0 : Fin d → ℂ), ∀ p : ℂ × ℂ, G (c1 b) p = G (c2 b) p) →
            c1 =ᶠ[𝓝 (0 : Fin d → ℂ)] c2)) := by
  have hdet : ∀ rho0 rho1 zeta0 zeta1 : ℂ,
      (h3GridEvalMatrix rho0 rho1 zeta0 zeta1).det =
        -((rho1 - rho0) ^ 2 * (zeta1 - zeta0) ^ 2) := by
    intro rho0 rho1 zeta0 zeta1
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [h3GridEvalMatrix, Matrix.det_fin_three, Fin.succAbove]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro rho0 rho1 zeta0 zeta1
    refine ⟨hdet rho0 rho1 zeta0 zeta1, ?_⟩
    rw [hdet rho0 rho1 zeta0 zeta1, isUnit_iff_ne_zero]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro heq; subst heq; apply h; ring
      · intro heq; subst heq; apply h; ring
    · rintro ⟨h1, h2⟩
      have hs1 : rho1 - rho0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hs2 : zeta1 - zeta0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 2 hs2))
  · rw [hdet 0 1 0 1]; ring
  · intro d rho0 rho1 zeta0 zeta1 G M hrho hzeta hMdet hAna hFDeriv
    let A : Matrix (Fin 4) (Fin 4) ℂ := h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M
    have hAdet : IsUnit A.det := by
      rw [Matrix.det_mul]
      have hGdet : IsUnit (h3GridEvalMatrix rho0 rho1 zeta0 zeta1).det := by
        rw [hdet, isUnit_iff_ne_zero]
        exact neg_ne_zero.mpr (mul_ne_zero
          (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hrho)))
          (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hzeta))))
      exact hGdet.mul hMdet
    let eLin : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' A⁻¹)
        (LinearMap.ext fun v => funext fun i => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec])
        (LinearMap.ext fun v => funext fun i => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec])
    let eCLE : (Fin 4 → ℂ) ≃L[ℂ] (Fin 4 → ℂ) := eLin.toContinuousLinearEquiv
    have hStrict0 : HasStrictFDerivAt (h3GridEval4 G rho0 rho1 zeta0 zeta1)
        (fderiv ℂ (h3GridEval4 G rho0 rho1 zeta0 zeta1) 0) 0 :=
      hAna.hasStrictFDerivAt
    have hEqFDeriv : fderiv ℂ (h3GridEval4 G rho0 rho1 zeta0 zeta1) 0 =
        (eCLE : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) := by
      rw [hFDeriv.fderiv]
      ext v i
      rfl
    have hStrict : HasStrictFDerivAt (h3GridEval4 G rho0 rho1 zeta0 zeta1)
        (eCLE : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) 0 := hEqFDeriv ▸ hStrict0
    let e := hStrict.toOpenPartialHomeomorph (h3GridEval4 G rho0 rho1 zeta0 zeta1)
    have hs : (0 : Fin 4 → ℂ) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
    have hWmem : e.source ∈ 𝓝 (0 : Fin 4 → ℂ) := e.open_source.mem_nhds hs
    have hcoe : (e : (Fin 4 → ℂ) → (Fin 4 → ℂ)) = h3GridEval4 G rho0 rho1 zeta0 zeta1 :=
      hStrict.toOpenPartialHomeomorph_coe
    have hinj : Set.InjOn (h3GridEval4 G rho0 rho1 zeta0 zeta1) e.source := by
      rw [← hcoe]; exact e.injOn
    refine ⟨e.source, hWmem, hinj, ?_⟩
    intro c1 c2 hc10 hc20 hc1cont hc2cont hGeq
    have hc1mem : ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), c1 b ∈ e.source :=
      hc1cont.tendsto.eventually (hc10 ▸ hWmem)
    have hc2mem : ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), c2 b ∈ e.source :=
      hc2cont.tendsto.eventually (hc20 ▸ hWmem)
    filter_upwards [hc1mem, hc2mem, hGeq] with b hb1 hb2 hGb
    apply hinj hb1 hb2
    ext i
    fin_cases i <;> simp [h3GridEval4, hGb]

/-! ### Private Helpers for Part 4 (Flattened Generator, Module Descent, Cone Framing, Witness) -/

private lemma h3_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · exact (hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1
  · intro q hq c hc
    have h1 := (hP.2.2.2.1 r).2 q hq c hc
    have h2 := (hQ.2.2.2.1 r).2 q hq c hc
    simp only [f1Piece, f1ToDrop] at h1 h2
    simp only [f1Piece, f1ToDrop, f1ZAdd]
    rw [h1, h2, mul_add]
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨MQ, AQ, hMQ, hAQ, hGQ⟩ := hQ.2.2.2.2 K hK hKU
    refine ⟨MP + MQ, max AP AQ, add_nonneg hMP hMQ, lt_of_lt_of_le hAP (le_max_left _ _),
      fun r q hq => ?_⟩
    have h1 : ‖P (m - r) q.1 q.2‖ ≤ MP * (max AP AQ) ^ r * (r.factorial : ℝ) := by
      refine le_trans (hGP r q hq) ?_
      gcongr; exact le_max_left _ _
    have h2 : ‖Q (m - r) q.1 q.2‖ ≤ MQ * (max AP AQ) ^ r * (r.factorial : ℝ) := by
      refine le_trans (hGQ r q hq) ?_
      gcongr; exact le_max_right _ _
    calc
      ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
        = ‖P (m - r) q.1 q.2 + Q (m - r) q.1 q.2‖ := rfl
      _ ≤ ‖P (m - r) q.1 q.2‖ + ‖Q (m - r) q.1 q.2‖ := norm_add_le _ _
      _ ≤ (MP + MQ) * (max AP AQ) ^ r * (r.factorial : ℝ) := by linarith

private lemma h3_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (c : ℂ)
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · exact (analyticOnNhd_const (v := c)).mul (hP.2.2.2.1 r).1
  · intro q hq lam hlam
    have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
    simp only [f1Piece, f1ToDrop] at h1
    simp only [f1Piece, f1ToDrop, f1ZSmul]
    rw [h1]; ring
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨‖c‖ * MP, AP, mul_nonneg (norm_nonneg c) hMP, hAP, fun r q hq => ?_⟩
    simp only [f1ToDrop, f1ZSmul, norm_mul]
    calc
      ‖c‖ * ‖P (m - r) q.1 q.2‖ ≤ ‖c‖ * (MP * AP ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hGP r q hq) (norm_nonneg c)
      _ = ‖c‖ * MP * AP ^ r * (r.factorial : ℝ) := by ring

private lemma h3_f1ZIsAnalytic_sub {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZSub P Q) := by
  have h : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [h]
  exact h3_f1ZIsAnalytic_add hP (h3_f1ZIsAnalytic_smul (-1) hQ)

private lemma h3_f1DY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DY i u) (f1DY i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DY, hev.fderiv_eq]

private lemma h3_f1DP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DP i u) (f1DP i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DP, hev.fderiv_eq]

private lemma h3_f1DY_ana {U : Set F1PhasePt} (i : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1DY i u) U := fun q hq => by
  obtain ⟨p, r, hp⟩ := hu q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ
    (Pi.single i (1 : ℂ), (0 : F1Coord))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h3_f1DP_ana {U : Set F1PhasePt} (i : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1DP i u) U := fun q hq => by
  obtain ⟨p, r, hp⟩ := hu q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ
    ((0 : F1Coord), Pi.single i (1 : ℂ))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h3_f1DY_add {U : Set F1PhasePt} (i : Fin 3) {u v : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1DY i (fun w => u w + v w)) (fun w => f1DY i u w + f1DY i v w) U := fun q hq => by
  simp only [f1DY]
  rw [fderiv_fun_add (hu q hq).differentiableAt (hv q hq).differentiableAt]
  rfl

private lemma h3_f1DP_add {U : Set F1PhasePt} (i : Fin 3) {u v : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1DP i (fun w => u w + v w)) (fun w => f1DP i u w + f1DP i v w) U := fun q hq => by
  simp only [f1DP]
  rw [fderiv_fun_add (hu q hq).differentiableAt (hv q hq).differentiableAt]
  rfl

private lemma h3_f1DY_smul {U : Set F1PhasePt} (i : Fin 3) (c : ℂ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1DY i (fun w => c * u w)) (fun w => c * f1DY i u w) U := fun q hq => by
  simp only [f1DY]
  rw [((hu q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]
  rfl

private lemma h3_f1DP_smul {U : Set F1PhasePt} (i : Fin 3) (c : ℂ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1DP i (fun w => c * u w)) (fun w => c * f1DP i u w) U := fun q hq => by
  simp only [f1DP]
  rw [((hu q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]
  rfl

private lemma h3_iter_congr {U : Set F1PhasePt} {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hD : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U) :
    ∀ (n : ℕ) (u v : F1PhasePt → ℂ), Set.EqOn u v U → Set.EqOn (D^[n] u) (D^[n] v) U
  | 0, _, _, huv => huv
  | n + 1, u, v, huv => h3_iter_congr hD n (D u) (D v) (hD u v huv)

private lemma h3_iter_ana {U : Set F1PhasePt} {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hD : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D u) U) :
    ∀ (n : ℕ) (u : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D^[n] u) U
  | 0, _, hu => hu
  | n + 1, u, hu => h3_iter_ana hD n (D u) (hD u hu)

private lemma h3_iter_add {U : Set F1PhasePt} {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hDc : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U)
    (hDa : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D u) U)
    (hDadd : ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn (D (fun w => u w + v w)) (fun w => D u w + D v w) U)
    (n : ℕ) :
    ∀ (u v : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn (D^[n] (fun w => u w + v w)) (fun w => D^[n] u w + D^[n] v w) U := by
  induction n with
  | zero => intro u v _ _ _ _; rfl
  | succ n ih =>
    intro u v hu hv q hq
    simp only [Function.iterate_succ_apply]
    rw [h3_iter_congr hDc n _ _ (hDadd u v hu hv) hq,
      ih (D u) (D v) (hDa u hu) (hDa v hv) hq]

private lemma h3_iter_smul {U : Set F1PhasePt} (c : ℂ) {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hDc : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U)
    (hDa : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D u) U)
    (hDs : ∀ u, AnalyticOnNhd ℂ u U → Set.EqOn (D (fun w => c * u w)) (fun w => c * D u w) U)
    (n : ℕ) :
    ∀ (u : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U →
      Set.EqOn (D^[n] (fun w => c * u w)) (fun w => c * D^[n] u w) U := by
  induction n with
  | zero => intro u _ _ _; rfl
  | succ n ih =>
    intro u hu q hq
    simp only [Function.iterate_succ_apply]
    rw [h3_iter_congr hDc n _ _ (hDs u hu) hq,
      ih (D u) (hDa u hu) hq]

private lemma h3_f1IterY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterY α u) (f1IterY α v) U :=
  h3_iter_congr (fun _ _ h => h3_f1DY_congr hOpen 2 h) (α 2) _ _
    (h3_iter_congr (fun _ _ h => h3_f1DY_congr hOpen 1 h) (α 1) _ _
      (h3_iter_congr (fun _ _ h => h3_f1DY_congr hOpen 0 h) (α 0) u v huv))

private lemma h3_f1IterP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterP α u) (f1IterP α v) U :=
  h3_iter_congr (fun _ _ h => h3_f1DP_congr hOpen 2 h) (α 2) _ _
    (h3_iter_congr (fun _ _ h => h3_f1DP_congr hOpen 1 h) (α 1) _ _
      (h3_iter_congr (fun _ _ h => h3_f1DP_congr hOpen 0 h) (α 0) u v huv))

private lemma h3_f1IterY_ana {U : Set F1PhasePt} (α : Fin 3 → ℕ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1IterY α u) U :=
  h3_iter_ana (fun _ h => h3_f1DY_ana 2 h) (α 2) _
    (h3_iter_ana (fun _ h => h3_f1DY_ana 1 h) (α 1) _
      (h3_iter_ana (fun _ h => h3_f1DY_ana 0 h) (α 0) u hu))

private lemma h3_f1IterY_add {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1IterY α (fun w => u w + v w)) (fun w => f1IterY α u w + f1IterY α v w) U := by
  have h0 := h3_iter_add (fun _ _ h => h3_f1DY_congr hOpen 0 h) (fun _ h => h3_f1DY_ana 0 h)
    (fun _ _ ha hb => h3_f1DY_add 0 ha hb) (α 0) u v hu hv
  have hu0 := h3_iter_ana (fun _ h => h3_f1DY_ana 0 h) (α 0) u hu
  have hv0 := h3_iter_ana (fun _ h => h3_f1DY_ana 0 h) (α 0) v hv
  have h1 := h3_iter_add (fun _ _ h => h3_f1DY_congr hOpen 1 h) (fun _ h => h3_f1DY_ana 1 h)
    (fun _ _ ha hb => h3_f1DY_add 1 ha hb) (α 1) _ _ hu0 hv0
  have hu1 := h3_iter_ana (fun _ h => h3_f1DY_ana 1 h) (α 1) _ hu0
  have hv1 := h3_iter_ana (fun _ h => h3_f1DY_ana 1 h) (α 1) _ hv0
  have h2 := h3_iter_add (fun _ _ h => h3_f1DY_congr hOpen 2 h) (fun _ h => h3_f1DY_ana 2 h)
    (fun _ _ ha hb => h3_f1DY_add 2 ha hb) (α 2) _ _ hu1 hv1
  intro q hq
  simp only [f1IterY]
  have ha := h3_iter_congr (fun _ _ h => h3_f1DY_congr hOpen 1 h) (α 1) _ _ h0
  have hb := h3_iter_congr (fun _ _ h => h3_f1DY_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (ha hw).trans (h1 hw))
  exact (hb hq).trans (h2 hq)

private lemma h3_f1IterP_add {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1IterP α (fun w => u w + v w)) (fun w => f1IterP α u w + f1IterP α v w) U := by
  have h0 := h3_iter_add (fun _ _ h => h3_f1DP_congr hOpen 0 h) (fun _ h => h3_f1DP_ana 0 h)
    (fun _ _ ha hb => h3_f1DP_add 0 ha hb) (α 0) u v hu hv
  have hu0 := h3_iter_ana (fun _ h => h3_f1DP_ana 0 h) (α 0) u hu
  have hv0 := h3_iter_ana (fun _ h => h3_f1DP_ana 0 h) (α 0) v hv
  have h1 := h3_iter_add (fun _ _ h => h3_f1DP_congr hOpen 1 h) (fun _ h => h3_f1DP_ana 1 h)
    (fun _ _ ha hb => h3_f1DP_add 1 ha hb) (α 1) _ _ hu0 hv0
  have hu1 := h3_iter_ana (fun _ h => h3_f1DP_ana 1 h) (α 1) _ hu0
  have hv1 := h3_iter_ana (fun _ h => h3_f1DP_ana 1 h) (α 1) _ hv0
  have h2 := h3_iter_add (fun _ _ h => h3_f1DP_congr hOpen 2 h) (fun _ h => h3_f1DP_ana 2 h)
    (fun _ _ ha hb => h3_f1DP_add 2 ha hb) (α 2) _ _ hu1 hv1
  intro q hq
  simp only [f1IterP]
  have ha := h3_iter_congr (fun _ _ h => h3_f1DP_congr hOpen 1 h) (α 1) _ _ h0
  have hb := h3_iter_congr (fun _ _ h => h3_f1DP_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (ha hw).trans (h1 hw))
  exact (hb hq).trans (h2 hq)

private lemma h3_f1IterY_smul {U : Set F1PhasePt} (hOpen : IsOpen U) (c : ℂ) (α : Fin 3 → ℕ)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterY α (fun w => c * u w)) (fun w => c * f1IterY α u w) U := by
  have h0 := h3_iter_smul c (fun _ _ h => h3_f1DY_congr hOpen 0 h) (fun _ h => h3_f1DY_ana 0 h)
    (fun _ ha => h3_f1DY_smul 0 c ha) (α 0) u hu
  have hu0 := h3_iter_ana (fun _ h => h3_f1DY_ana 0 h) (α 0) u hu
  have h1 := h3_iter_smul c (fun _ _ h => h3_f1DY_congr hOpen 1 h) (fun _ h => h3_f1DY_ana 1 h)
    (fun _ ha => h3_f1DY_smul 1 c ha) (α 1) _ hu0
  have hu1 := h3_iter_ana (fun _ h => h3_f1DY_ana 1 h) (α 1) _ hu0
  have h2 := h3_iter_smul c (fun _ _ h => h3_f1DY_congr hOpen 2 h) (fun _ h => h3_f1DY_ana 2 h)
    (fun _ ha => h3_f1DY_smul 2 c ha) (α 2) _ hu1
  intro q hq
  simp only [f1IterY]
  have ha := h3_iter_congr (fun _ _ h => h3_f1DY_congr hOpen 1 h) (α 1) _ _ h0
  have hb := h3_iter_congr (fun _ _ h => h3_f1DY_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (ha hw).trans (h1 hw))
  exact (hb hq).trans (h2 hq)

private lemma h3_f1IterP_smul {U : Set F1PhasePt} (hOpen : IsOpen U) (c : ℂ) (α : Fin 3 → ℕ)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterP α (fun w => c * u w)) (fun w => c * f1IterP α u w) U := by
  have h0 := h3_iter_smul c (fun _ _ h => h3_f1DP_congr hOpen 0 h) (fun _ h => h3_f1DP_ana 0 h)
    (fun _ ha => h3_f1DP_smul 0 c ha) (α 0) u hu
  have hu0 := h3_iter_ana (fun _ h => h3_f1DP_ana 0 h) (α 0) u hu
  have h1 := h3_iter_smul c (fun _ _ h => h3_f1DP_congr hOpen 1 h) (fun _ h => h3_f1DP_ana 1 h)
    (fun _ ha => h3_f1DP_smul 1 c ha) (α 1) _ hu0
  have hu1 := h3_iter_ana (fun _ h => h3_f1DP_ana 1 h) (α 1) _ hu0
  have h2 := h3_iter_smul c (fun _ _ h => h3_f1DP_congr hOpen 2 h) (fun _ h => h3_f1DP_ana 2 h)
    (fun _ ha => h3_f1DP_smul 2 c ha) (α 2) _ hu1
  intro q hq
  simp only [f1IterP]
  have ha := h3_iter_congr (fun _ _ h => h3_f1DP_congr hOpen 1 h) (α 1) _ _ h0
  have hb := h3_iter_congr (fun _ _ h => h3_f1DP_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (ha hw).trans (h1 hw))
  exact (hb hq).trans (h2 hq)

private lemma h3_f1NegMom_ana {U : Set F1PhasePt} (hConic : f1IsConic U) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1NegMom u) U := fun q hq => by
  have hqneg : (q.1, -q.2) ∈ U := by
    have := hConic q hq (-1) (by norm_num); simpa using this
  have hlin : AnalyticAt ℂ (fun w : F1PhasePt => (w.1, -w.2)) q :=
    ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).analyticAt q
  change AnalyticAt ℂ (u ∘ fun w : F1PhasePt => (w.1, -w.2)) q
  exact AnalyticAt.comp (g := u) (f := fun w : F1PhasePt => (w.1, -w.2)) (hu (q.1, -q.2) hqneg) hlin

private lemma h3_f1ZAdjoint_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdd P Q)) (f1ZAdd (f1ZAdjoint m P) (f1ZAdjoint m Q)) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop, f1ZAdd]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m - d).toNat - r - a0 - a1]
    have hu : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U :=
      h3_f1NegMom_ana hP.2.2.1 (hP.2.2.2.1 r).1
    have hv : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m Q) r)) U :=
      h3_f1NegMom_ana hP.2.2.1 (hQ.2.2.2.1 r).1
    have hneg_add : f1NegMom (f1Piece (f1ToDrop m (f1ZAdd P Q)) r) =
        fun w => f1NegMom (f1Piece (f1ToDrop m P) r) w + f1NegMom (f1Piece (f1ToDrop m Q) r) w := rfl
    rw [hneg_add]
    have hY := h3_f1IterY_add hP.2.1 α hu hv
    have hP1 := h3_f1IterP_congr hP.2.1 α hY hq
    have hP2 := h3_f1IterP_add hP.2.1 α (h3_f1IterY_ana α hu) (h3_f1IterY_ana α hv) hq
    rw [hP1, hP2, mul_add]
  · simp

private lemma h3_f1ZAdjoint_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZSmul c P)) (f1ZSmul c (f1ZAdjoint m P)) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop, f1ZSmul]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m - d).toNat - r - a0 - a1]
    have hu : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U :=
      h3_f1NegMom_ana hP.2.2.1 (hP.2.2.2.1 r).1
    have hneg_s : f1NegMom (f1Piece (f1ToDrop m (f1ZSmul c P)) r) =
        fun w => c * f1NegMom (f1Piece (f1ToDrop m P) r) w := rfl
    rw [hneg_s]
    have hY := h3_f1IterY_smul hP.2.1 c α hu
    have hP1 := h3_f1IterP_congr hP.2.1 α hY hq
    have hP2 := h3_f1IterP_smul hP.2.1 c α (h3_f1IterY_ana α hu) hq
    rw [hP1, hP2]; ring
  · simp

private lemma h3_f1ZProd_add_left {m n : ℤ} {U : Set F1PhasePt} {P1 P2 Q : F1ZSym}
    (hP1 : f1ZIsAnalytic m U P1) (hP2 : f1ZIsAnalytic m U P2) :
    f1ZEqOn U (f1ZProd m n (f1ZAdd P1 P2) Q) (f1ZAdd (f1ZProd m n P1 Q) (f1ZProd m n P2 Q)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, f1ZAdd]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hpiece : f1Piece (f1ToDrop m (f1ZAdd P1 P2)) r =
        fun w => f1Piece (f1ToDrop m P1) r w + f1Piece (f1ToDrop m P2) r w := rfl
    rw [hpiece, h3_f1IterP_add hP1.2.1 α (hP1.2.2.2.1 r).1 (hP2.2.2.2.1 r).1 hq]
    ring
  · simp

private lemma h3_f1ZProd_add_right {m n : ℤ} {U : Set F1PhasePt} {P Q1 Q2 : F1ZSym}
    (hQ1 : f1ZIsAnalytic n U Q1) (hQ2 : f1ZIsAnalytic n U Q2) :
    f1ZEqOn U (f1ZProd m n P (f1ZAdd Q1 Q2)) (f1ZAdd (f1ZProd m n P Q1) (f1ZProd m n P Q2)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, f1ZAdd]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hpiece : f1Piece (f1ToDrop n (f1ZAdd Q1 Q2)) s =
        fun w => f1Piece (f1ToDrop n Q1) s w + f1Piece (f1ToDrop n Q2) s w := rfl
    rw [hpiece, h3_f1IterY_add hQ1.2.1 α (hQ1.2.2.2.1 s).1 (hQ2.2.2.2.1 s).1 hq]
    ring
  · simp

private lemma h3_f1ZProd_smul_left {m n : ℤ} {U : Set F1PhasePt} (c : ℂ) {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m n (f1ZSmul c P) Q) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, f1ZSmul]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hpiece : f1Piece (f1ToDrop m (f1ZSmul c P)) r =
        fun w => c * f1Piece (f1ToDrop m P) r w := rfl
    rw [hpiece, h3_f1IterP_smul hP.2.1 c α (hP.2.2.2.1 r).1 hq]
    ring
  · simp

private lemma h3_f1ZProd_smul_right {m n : ℤ} {U : Set F1PhasePt} (c : ℂ) {P Q : F1ZSym}
    (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZProd m n P (f1ZSmul c Q)) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, f1ZSmul]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hpiece : f1Piece (f1ToDrop n (f1ZSmul c Q)) s =
        fun w => c * f1Piece (f1ToDrop n Q) s w := rfl
    rw [hpiece, h3_f1IterY_smul hQ.2.1 c α (hQ.2.2.2.1 s).1 hq]
    ring
  · simp

private lemma h3_f1LocalOpMap_sub {Dsrc Dtgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap Dsrc Dtgt φ E) (P Q : F1ZSym) :
    f1ZEqOn Dtgt (φ (f1ZSub P Q)) (f1ZSub (φ P) (φ Q)) := by
  have hsub : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  intro d q hq
  rw [hsub, hφ.2.2.1 P (f1ZSmul (-1) Q) d q hq]
  simp only [f1ZAdd, f1ZSub]
  rw [hφ.2.2.2.1 (-1) Q d q hq]
  simp [f1ZSmul, sub_eq_add_neg]

private lemma h3_f1LocalOpMap_zero {Dsrc Dtgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap Dsrc Dtgt φ E) :
    f1ZEqOn Dtgt (φ f1ZZero) f1ZZero := by
  have hz : f1ZZero = f1ZSmul 0 f1ZZero := by funext d y p; simp [f1ZZero, f1ZSmul]
  intro d q hq
  rw [hz, hφ.2.2.2.1 0 f1ZZero d q hq]
  simp [f1ZSmul, f1ZZero]

private lemma h3_f1LocalOpMap_comm {Dsrc Dtgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap Dsrc Dtgt φ E) {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m Dsrc P) (hQ : f1ZIsAnalytic n Dsrc Q) :
    f1ZEqOn Dtgt (φ (f1ZComm m n P Q)) (f1ZComm m n (φ P) (φ Q)) := by
  intro d q hq
  simp only [f1ZComm]
  rw [h3_f1LocalOpMap_sub hφ _ _ d q hq]
  simp only [f1ZSub]
  rw [hφ.2.2.2.2.2.1 m n P Q hP hQ d q hq, hφ.2.2.2.2.2.1 n m Q P hQ hP d q hq]

private lemma h3_f1ZProd_congr_left {m n : ℤ} {U : Set F1PhasePt} {P1 P2 Q : F1ZSym}
    (hOpen : IsOpen U) (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZProd m n P1 Q) (f1ZProd m n P2 Q) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hEq : Set.EqOn (f1Piece (f1ToDrop m P1) r) (f1Piece (f1ToDrop m P2) r) U :=
      fun w hw => hP (m - r) w hw
    rw [h3_f1IterP_congr hOpen α hEq hq]
  · rfl

private lemma h3_f1ZProd_congr_right {m n : ℤ} {U : Set F1PhasePt} {P Q1 Q2 : F1ZSym}
    (hOpen : IsOpen U) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P Q1) (f1ZProd m n P Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hEq : Set.EqOn (f1Piece (f1ToDrop n Q1) s) (f1Piece (f1ToDrop n Q2) s) U :=
      fun w hw => hQ (n - s) w hw
    rw [h3_f1IterY_congr hOpen α hEq hq]
  · rfl

private lemma h3_f1DY_eq_zero_of_indep (j : Fin 3) (g : F1PhasePt → ℂ)
    (hg : ∀ (w : F1PhasePt) (s : ℂ), g (w.1 + s • Pi.single j 1, w.2) = g w) :
    f1DY j g = fun _ => 0 := by
  funext w
  by_cases hd : DifferentiableAt ℂ g w
  · have h1 : HasDerivAt (fun s : ℂ => w.1 + s • Pi.single j (1 : ℂ)) (Pi.single j (1 : ℂ)) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).smul_const (Pi.single j (1 : ℂ))).const_add w.1).congr_deriv
        (by simp)
    have hline : HasDerivAt (fun s : ℂ => (w.1 + s • Pi.single j (1 : ℂ), w.2))
        (Pi.single j (1 : ℂ), (0 : F1Coord)) 0 :=
      h1.prodMk (hasDerivAt_const (0 : ℂ) w.2)
    have hpt : (w.1 + (0 : ℂ) • Pi.single j (1 : ℂ), w.2) = w := by simp
    have hfd : HasFDerivAt g (fderiv ℂ g w) (w.1 + (0 : ℂ) • Pi.single j (1 : ℂ), w.2) := by
      rw [hpt]; exact hd.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℂ) hline
    have hconst : HasDerivAt (fun s : ℂ => g (w.1 + s • Pi.single j (1 : ℂ), w.2)) 0 0 := by
      have : (fun s : ℂ => g (w.1 + s • Pi.single j (1 : ℂ), w.2)) = fun _ => g w := funext (hg w)
      rw [this]; exact hasDerivAt_const (0 : ℂ) (g w)
    exact hcomp.unique hconst
  · simp [f1DY, fderiv_zero_of_not_differentiableAt hd]

private lemma h3_f1DP_eq_zero_of_indep (j : Fin 3) (g : F1PhasePt → ℂ)
    (hg : ∀ (w : F1PhasePt) (s : ℂ), g (w.1, w.2 + s • Pi.single j 1) = g w) :
    f1DP j g = fun _ => 0 := by
  funext w
  by_cases hd : DifferentiableAt ℂ g w
  · have h2 : HasDerivAt (fun s : ℂ => w.2 + s • Pi.single j (1 : ℂ)) (Pi.single j (1 : ℂ)) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).smul_const (Pi.single j (1 : ℂ))).const_add w.2).congr_deriv
        (by simp)
    have hline : HasDerivAt (fun s : ℂ => (w.1, w.2 + s • Pi.single j (1 : ℂ)))
        ((0 : F1Coord), Pi.single j (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℂ) w.1).prodMk h2
    have hpt : (w.1, w.2 + (0 : ℂ) • Pi.single j (1 : ℂ)) = w := by simp
    have hfd : HasFDerivAt g (fderiv ℂ g w) (w.1, w.2 + (0 : ℂ) • Pi.single j (1 : ℂ)) := by
      rw [hpt]; exact hd.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℂ) hline
    have hconst : HasDerivAt (fun s : ℂ => g (w.1, w.2 + s • Pi.single j (1 : ℂ))) 0 0 := by
      have : (fun s : ℂ => g (w.1, w.2 + s • Pi.single j (1 : ℂ))) = fun _ => g w := funext (hg w)
      rw [this]; exact hasDerivAt_const (0 : ℂ) (g w)
    exact hcomp.unique hconst
  · simp [f1DP, fderiv_zero_of_not_differentiableAt hd]

private lemma h3_part4a_flattener :
    ∀ (V : Set H3ModQ) (f df_da : H3ModQ → ℂ) (U : Set F1PhasePt),
      IsOpen V → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      AnalyticOnNhd ℂ f V → AnalyticOnNhd ℂ df_da V →
      (∀ pt ∈ U, h3BaseQ pt ∈ V) →
      (∀ pt ∈ h3GraphSet V f,
        h3FlattenPhase f pt ∈ h3Lambda0Set ∧ h3BaseQ (h3FlattenPhase f pt) = h3BaseQ pt) ∧
      (∀ pt ∈ h3Lambda0Set, h3BaseQ pt ∈ V →
        h3FlattenPhase (fun q => -f q) pt ∈ h3GraphSet V f ∧
        h3FlattenPhase f (h3FlattenPhase (fun q => -f q) pt) = pt) ∧
      f1ZIsAnalytic 1 U (h3FlattenGen df_da) ∧
      f1ZEqOn U (f1ZAdjoint 1 (h3FlattenGen df_da)) (f1ZSmul (-1) (h3FlattenGen df_da)) ∧
      (∀ pt ∈ U, f1Principal 1 (h3FlattenGen df_da) pt = -df_da (h3BaseQ pt) * pt.2 0) := by
  intro V f df_da U hOV hOU hCU hSU hf_ana hdf_ana hUtoV
  have hneg_dq : ∀ (i : Fin 2) (q : H3ModQ),
      h3ModDq i (fun qt => -f qt.1) (q, 1) = -h3ModDq i (fun qt => f qt.1) (q, 1) := by
    intro i q
    simp only [h3ModDq]
    have hfun : (fun qt : H3ModPt => -f qt.1) = -(fun qt : H3ModPt => f qt.1) := rfl
    rw [hfun, fderiv_neg]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pt hpt
    rcases hpt with ⟨hp0, _, hz, hx1, hx2⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [h3FlattenPhase, hz]
    · simp [h3FlattenPhase, hx1]
    · simp [h3FlattenPhase, hx2]
    · simp [h3FlattenPhase, hp0]
    · ext i; fin_cases i <;> simp [h3BaseQ, h3FlattenPhase]
  · intro pt hpt hqV
    rcases hpt with ⟨hz, hx1, hx2, hp0⟩
    have hbq : h3BaseQ (h3FlattenPhase (fun q => -f q) pt) = h3BaseQ pt := by
      ext i; fin_cases i <;> simp [h3BaseQ, h3FlattenPhase]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [h3FlattenPhase, hp0]
    · rw [hbq]; exact hqV
    · rw [hbq]; simp [h3FlattenPhase, hz]
    · rw [hbq]; simp only [h3FlattenPhase, Matrix.cons_val_zero, Matrix.cons_val_one,
        hx1, zero_add, hneg_dq]; ring
    · rw [hbq]; simp only [h3FlattenPhase, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hx2, zero_add, hneg_dq]; ring
    · apply Prod.ext
      · ext i; fin_cases i
        · simp only [h3FlattenPhase, Matrix.cons_val_zero]
          change (pt.1 0 - -f (h3BaseQ pt)) - f (h3BaseQ (h3FlattenPhase (fun q => -f q) pt)) = pt.1 0
          rw [hbq]; ring
        · simp only [h3FlattenPhase, Matrix.cons_val_one]
          change (h3BaseQ (h3FlattenPhase (fun q => -f q) pt)) 0 = pt.1 1
          rw [hbq]; rfl
        · simp only [h3FlattenPhase, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          change (h3BaseQ (h3FlattenPhase (fun q => -f q) pt)) 1 = pt.1 2
          rw [hbq]; rfl
      · ext i; fin_cases i
        · simp [h3FlattenPhase]
        · simp only [h3FlattenPhase, Matrix.cons_val_one, Matrix.cons_val_zero]
          change (pt.2 1 + pt.2 0 * h3ModDq 0 (fun qt => -f qt.1) (h3BaseQ pt, 1)) +
              pt.2 0 * h3ModDq 0 (fun qt => f qt.1) (h3BaseQ (h3FlattenPhase (fun q => -f q) pt), 1) =
            pt.2 1
          rw [hbq, hneg_dq]; ring
        · simp only [h3FlattenPhase, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.cons_val_zero]
          change (pt.2 2 + pt.2 0 * h3ModDq 1 (fun qt => -f qt.1) (h3BaseQ pt, 1)) +
              pt.2 0 * h3ModDq 1 (fun qt => f qt.1) (h3BaseQ (h3FlattenPhase (fun q => -f q) pt), 1) =
            pt.2 2
          rw [hbq, hneg_dq]; ring
  · -- Analyticity of h3FlattenGen df_da of order 1 on U
    have hbase_ana : ∀ pt ∈ U, AnalyticAt ℂ h3BaseQ pt := fun pt _ => by
      have h1 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 1) pt :=
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).analyticAt pt.1).comp analyticAt_fst
      have h2 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 2) pt :=
        ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).analyticAt pt.1).comp analyticAt_fst
      have heq : h3BaseQ = fun w : F1PhasePt =>
          (w.1 1) • Pi.single (0 : Fin 2) (1 : ℂ) + (w.1 2) • Pi.single (1 : Fin 2) (1 : ℂ) := by
        funext w; ext i; fin_cases i <;> simp [h3BaseQ]
      rw [heq]
      exact (h1.smul analyticAt_const).add (h2.smul analyticAt_const)
    refine ⟨fun d hd q _ => by
        have hnot : ¬ d ≤ 1 := not_le.mpr hd
        simp [h3FlattenGen, f1OfDrop, hnot],
      hOU, hCU, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
    · rcases r with _ | r
      · have hpiece : f1Piece (f1ToDrop 1 (h3FlattenGen df_da)) 0 =
            fun pt : F1PhasePt => -df_da (h3BaseQ pt) * pt.2 0 := by
          funext pt; simp [f1Piece, f1ToDrop, h3FlattenGen, f1OfDrop, f1DropQ0]
        rw [hpiece]
        intro pt hpt
        have hp0 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) pt :=
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt pt.2).comp analyticAt_snd
        exact ((hdf_ana _ (hUtoV pt hpt)).comp (hbase_ana pt hpt)).neg.mul hp0
      · have hpiece : f1Piece (f1ToDrop 1 (h3FlattenGen df_da)) (r + 1) = fun _ => 0 := by
          funext pt
          have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
          have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
          simp only [f1Piece, f1ToDrop, h3FlattenGen, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]
        rw [hpiece]; exact analyticOnNhd_const
    · rcases r with _ | r
      · intro pt _ c _
        simp only [f1Piece, f1ToDrop, h3FlattenGen, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero,
          le_refl, ↓reduceIte, sub_self, Int.toNat_zero, h3BaseQ, Pi.smul_apply, smul_eq_mul,
          zpow_one]
        ring
      · intro pt _ c _
        have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
        have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
        simp only [f1Piece, f1ToDrop, h3FlattenGen, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne,
          mul_zero]
    · by_cases hKne : K.Nonempty
      · have hcont : ContinuousOn (fun pt : F1PhasePt => ‖-df_da (h3BaseQ pt) * pt.2 0‖) K := by
          refine ContinuousOn.norm (ContinuousOn.mul (ContinuousOn.neg ?_) ?_)
          · intro pt hpt
            exact ((hdf_ana _ (hUtoV pt (hKU hpt))).comp (hbase_ana pt (hKU hpt))).continuousAt.continuousWithinAt
          · exact ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn
        obtain ⟨q0, hq0K, hmax⟩ := hK.exists_isMaxOn hKne hcont
        refine ⟨‖-df_da (h3BaseQ q0) * q0.2 0‖, 1, norm_nonneg _, zero_lt_one, fun r pt hpt => ?_⟩
        rcases r with _ | r
        · simp only [f1ToDrop, h3FlattenGen, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero,
            le_refl, ↓reduceIte, sub_self, Int.toNat_zero, pow_zero, mul_one, Nat.factorial_zero,
            Nat.cast_one]
          exact hmax hpt
        · have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
          have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
          simp only [f1ToDrop, h3FlattenGen, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
          positivity
      · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
        exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ h => False.elim h⟩
  · -- Skew-adjointness of h3FlattenGen df_da: every mixed (y_i, p_i) derivative of df_da(y1,y2)*p0 vanishes
    let g : F1PhasePt → ℂ := fun pt => df_da (h3BaseQ pt) * pt.2 0
    have hzero_y : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
      intro i n; induction n with
      | zero => rfl
      | succ n ih => funext w; simp [Function.iterate_succ_apply', ih, f1DY]
    have hzero_p : ∀ (i : Fin 3) (n : ℕ), (f1DP i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
      intro i n; induction n with
      | zero => rfl
      | succ n ih => funext w; simp [Function.iterate_succ_apply', ih, f1DP]
    have hdy0 : f1DY 0 g = fun _ => 0 :=
      h3_f1DY_eq_zero_of_indep 0 g fun w t => by simp [g, h3BaseQ]
    have hdp_of_indep : ∀ (j : Fin 3) (h : F1PhasePt → ℂ),
        (∀ w : F1PhasePt, ∀ t : ℂ, h (w.1, w.2 + t • Pi.single j 1) = h w) →
        f1DP j h = fun _ => 0 := h3_f1DP_eq_zero_of_indep
    have hdy_pres_pindep : ∀ (i j : Fin 3) (h : F1PhasePt → ℂ),
        (∀ w : F1PhasePt, ∀ t : ℂ, h (w.1, w.2 + t • Pi.single j 1) = h w) →
        ∀ w : F1PhasePt, ∀ t : ℂ, f1DY i h (w.1, w.2 + t • Pi.single j 1) = f1DY i h w := by
      intro i j h hind w t
      simp only [f1DY]
      let sh : F1PhasePt → F1PhasePt := fun z => (z.1, z.2 + t • Pi.single j 1)
      have hsh_eq : h ∘ sh = h := funext fun z => hind z t
      have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℂ F1PhasePt) w := by
        have h1 : HasFDerivAt (fun z : F1PhasePt => z.1) (ContinuousLinearMap.fst ℂ F1Coord F1Coord) w :=
          hasFDerivAt_fst
        have h2 : HasFDerivAt (fun z : F1PhasePt => z.2 + t • Pi.single j 1)
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord) w := by
          have hsnd : HasFDerivAt (fun z : F1PhasePt => z.2)
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord) w := hasFDerivAt_snd
          simpa using hsnd.add (hasFDerivAt_const (t • Pi.single j (1 : ℂ)) w)
        convert h1.prodMk h2 using 1
        ext p <;> rfl
      by_cases hd : DifferentiableAt ℂ h (sh w)
      · have hcomp := hd.hasFDerivAt.comp w hsh_fd
        have heq : fderiv ℂ (h ∘ sh) w = fderiv ℂ h (sh w) := by
          rw [hcomp.fderiv]; simp
        rw [hsh_eq] at heq
        exact congrArg (fun L => L (Pi.single i 1, 0)) heq.symm
      · have hnd : ¬ DifferentiableAt ℂ h w := by
          intro hdw
          apply hd
          have hsh_inv : HasFDerivAt (fun z : F1PhasePt => (z.1, z.2 + (-t) • Pi.single j 1))
              (ContinuousLinearMap.id ℂ F1PhasePt) (sh w) := by
            have h1 : HasFDerivAt (fun z : F1PhasePt => z.1)
                (ContinuousLinearMap.fst ℂ F1Coord F1Coord) (sh w) := hasFDerivAt_fst
            have h2 : HasFDerivAt (fun z : F1PhasePt => z.2 + (-t) • Pi.single j 1)
                (ContinuousLinearMap.snd ℂ F1Coord F1Coord) (sh w) := by
              have hsnd : HasFDerivAt (fun z : F1PhasePt => z.2)
                  (ContinuousLinearMap.snd ℂ F1Coord F1Coord) (sh w) := hasFDerivAt_snd
              simpa using hsnd.add (hasFDerivAt_const ((-t) • Pi.single j (1 : ℂ)) (sh w))
            convert h1.prodMk h2 using 1
            ext p <;> rfl
          have hcomp : DifferentiableAt ℂ
              (fun z : F1PhasePt => h (z.1, z.2 + (-t) • Pi.single j 1)) (sh w) := by
            have hpt : ((sh w).1, (sh w).2 + (-t) • Pi.single j 1) = w := by
              ext k <;> simp [sh]
            exact DifferentiableAt.comp (sh w) (by rw [hpt]; exact hdw) hsh_inv.differentiableAt
          have hfun : (fun z : F1PhasePt => h (z.1, z.2 + (-t) • Pi.single j 1)) = h :=
            funext fun z => hind z (-t)
          rwa [hfun] at hcomp
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    have hiterY_pres_pindep : ∀ (α : Fin 3 → ℕ) (j : Fin 3) (h : F1PhasePt → ℂ),
        (∀ w : F1PhasePt, ∀ t : ℂ, h (w.1, w.2 + t • Pi.single j 1) = h w) →
        ∀ w : F1PhasePt, ∀ t : ℂ, f1IterY α h (w.1, w.2 + t • Pi.single j 1) = f1IterY α h w := by
      intro α j h hind
      have hstep : ∀ (i : Fin 3) (n : ℕ) (k : F1PhasePt → ℂ),
          (∀ (w : F1PhasePt) (t : ℂ), k (w.1, w.2 + t • Pi.single j 1) = k w) →
          ∀ (w : F1PhasePt) (t : ℂ), (f1DY i)^[n] k (w.1, w.2 + t • Pi.single j 1) = (f1DY i)^[n] k w := by
        intro i n
        induction n with
        | zero => intro k hk; exact hk
        | succ n ih =>
          intro k hk w t
          rw [Function.iterate_succ_apply']
          exact hdy_pres_pindep i j _ (ih k hk) w t
      exact hstep 2 (α 2) _ (hstep 1 (α 1) _ (hstep 0 (α 0) h hind))
    have hdp_pres_pindep : ∀ (i j : Fin 3) (h : F1PhasePt → ℂ),
        (∀ w : F1PhasePt, ∀ t : ℂ, h (w.1, w.2 + t • Pi.single j 1) = h w) →
        ∀ w : F1PhasePt, ∀ t : ℂ, f1DP i h (w.1, w.2 + t • Pi.single j 1) = f1DP i h w := by
      intro i j h hind w t
      simp only [f1DP]
      let sh : F1PhasePt → F1PhasePt := fun z => (z.1, z.2 + t • Pi.single j 1)
      have hsh_eq : h ∘ sh = h := funext fun z => hind z t
      have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℂ F1PhasePt) w := by
        have h1 : HasFDerivAt (fun z : F1PhasePt => z.1) (ContinuousLinearMap.fst ℂ F1Coord F1Coord) w :=
          hasFDerivAt_fst
        have h2 : HasFDerivAt (fun z : F1PhasePt => z.2 + t • Pi.single j 1)
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord) w := by
          have hsnd : HasFDerivAt (fun z : F1PhasePt => z.2)
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord) w := hasFDerivAt_snd
          simpa using hsnd.add (hasFDerivAt_const (t • Pi.single j (1 : ℂ)) w)
        convert h1.prodMk h2 using 1
        ext p <;> rfl
      by_cases hd : DifferentiableAt ℂ h (sh w)
      · have hcomp := hd.hasFDerivAt.comp w hsh_fd
        have heq : fderiv ℂ (h ∘ sh) w = fderiv ℂ h (sh w) := by
          rw [hcomp.fderiv]; simp
        rw [hsh_eq] at heq
        exact congrArg (fun L => L (0, Pi.single i 1)) heq.symm
      · have hnd : ¬ DifferentiableAt ℂ h w := by
          intro hdw
          apply hd
          have hsh_inv : HasFDerivAt (fun z : F1PhasePt => (z.1, z.2 + (-t) • Pi.single j 1))
              (ContinuousLinearMap.id ℂ F1PhasePt) (sh w) := by
            have h1 : HasFDerivAt (fun z : F1PhasePt => z.1)
                (ContinuousLinearMap.fst ℂ F1Coord F1Coord) (sh w) := hasFDerivAt_fst
            have h2 : HasFDerivAt (fun z : F1PhasePt => z.2 + (-t) • Pi.single j 1)
                (ContinuousLinearMap.snd ℂ F1Coord F1Coord) (sh w) := by
              have hsnd : HasFDerivAt (fun z : F1PhasePt => z.2)
                  (ContinuousLinearMap.snd ℂ F1Coord F1Coord) (sh w) := hasFDerivAt_snd
              simpa using hsnd.add (hasFDerivAt_const ((-t) • Pi.single j (1 : ℂ)) (sh w))
            convert h1.prodMk h2 using 1
            ext p <;> rfl
          have hcomp : DifferentiableAt ℂ
              (fun z : F1PhasePt => h (z.1, z.2 + (-t) • Pi.single j 1)) (sh w) := by
            have hpt : ((sh w).1, (sh w).2 + (-t) • Pi.single j 1) = w := by
              ext k <;> simp [sh]
            exact DifferentiableAt.comp (sh w) (by rw [hpt]; exact hdw) hsh_inv.differentiableAt
          have hfun : (fun z : F1PhasePt => h (z.1, z.2 + (-t) • Pi.single j 1)) = h :=
            funext fun z => hind z (-t)
          rwa [hfun] at hcomp
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    have hg_p1 : ∀ w : F1PhasePt, ∀ t : ℂ, g (w.1, w.2 + t • Pi.single 1 1) = g w := by
      intro w t; simp [g, h3BaseQ]
    have hg_p2 : ∀ w : F1PhasePt, ∀ t : ℂ, g (w.1, w.2 + t • Pi.single 2 1) = g w := by
      intro w t; simp [g, h3BaseQ]
    have hmixed0 : ∀ (α : Fin 3 → ℕ), α ≠ 0 → f1IterP α (f1IterY α g) = fun _ => 0 := by
      intro α hα
      have hpos : 0 < α 0 ∨ 0 < α 1 ∨ 0 < α 2 := by
        by_cases h0 : 0 < α 0
        · exact Or.inl h0
        · by_cases h1 : 0 < α 1
          · exact Or.inr (Or.inl h1)
          · by_cases h2 : 0 < α 2
            · exact Or.inr (Or.inr h2)
            · exfalso; apply hα; funext i; fin_cases i <;> dsimp <;> omega
      rcases hpos with h0 | h1 | h2
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
        have hy : f1IterY α g = fun _ => 0 := by
          simp only [f1IterY, hk, Function.iterate_succ_apply, hdy0, hzero_y]
        simp only [f1IterP, hy, hzero_p]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
        have hstep : ∀ (n : ℕ) (h : F1PhasePt → ℂ),
            (∀ (w : F1PhasePt) (t : ℂ), h (w.1, w.2 + t • Pi.single 1 1) = h w) →
            ∀ (w : F1PhasePt) (t : ℂ),
              (f1DP 0)^[n] h (w.1, w.2 + t • Pi.single 1 1) = (f1DP 0)^[n] h w := by
          intro n; induction n with
          | zero => intro h hh; exact hh
          | succ n ih =>
            intro h hh w t
            rw [Function.iterate_succ_apply']
            exact hdp_pres_pindep 0 1 _ (ih h hh) w t
        have hp1 : f1DP 1 ((f1DP 0)^[α 0] (f1IterY α g)) = fun _ => 0 :=
          hdp_of_indep 1 _ (hstep (α 0) _ (hiterY_pres_pindep α 1 g hg_p1))
        simp only [f1IterP, hk, Function.iterate_succ_apply, hp1, hzero_p]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h2)
        have hstep : ∀ (i : Fin 3) (n : ℕ) (h : F1PhasePt → ℂ),
            (∀ (w : F1PhasePt) (t : ℂ), h (w.1, w.2 + t • Pi.single 2 1) = h w) →
            ∀ (w : F1PhasePt) (t : ℂ),
              (f1DP i)^[n] h (w.1, w.2 + t • Pi.single 2 1) = (f1DP i)^[n] h w := by
          intro i n; induction n with
          | zero => intro h hh; exact hh
          | succ n ih =>
            intro h hh w t
            rw [Function.iterate_succ_apply']
            exact hdp_pres_pindep i 2 _ (ih h hh) w t
        have hp2 : f1DP 2 ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (f1IterY α g))) = fun _ => 0 :=
          hdp_of_indep 2 _ (hstep 1 (α 1) _ (hstep 0 (α 0) _ (hiterY_pres_pindep α 2 g hg_p2)))
        simp only [f1IterP, hk, Function.iterate_succ_apply, hp2, hzero_p]
    intro d q _
    simp only [f1ZAdjoint, f1ZSmul, h3FlattenGen, f1OfDrop]
    split_ifs with hd
    · set k : ℕ := (1 - d).toNat
      have hterm : ∀ r ∈ Finset.range (k + 1),
          f1MultiSum (k - r) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun pt =>
              -df_da (h3BaseQ pt) * pt.2 0))) r))) q) =
          if r = 0 ∧ k = 0 then g q else 0 := by
        intro r hr
        rcases r with _ | r
        · have hneg : f1NegMom (f1Piece (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun pt =>
              -df_da (h3BaseQ pt) * pt.2 0))) 0) = g := by
            funext w
            simp only [f1NegMom, f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, g, Nat.cast_zero, sub_zero,
              le_refl, ↓reduceIte, sub_self, Int.toNat_zero, Pi.neg_apply, mul_neg, neg_mul, neg_neg]
            rfl
          rw [hneg]
          have hms : f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α g) q) =
              if k = 0 then g q else 0 := by
            by_cases hk0 : k = 0
            · rw [hk0]
              simp only [f1MultiSum, zero_add, Finset.range_one, Finset.sum_singleton,
                Nat.sub_zero, ↓reduceIte, f1MultiFact, f1IterP, f1IterY,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.tail_cons, Matrix.head_cons,
                Function.iterate_zero_apply, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one,
                one_mul]
            · simp only [hk0, ↓reduceIte, f1MultiSum]
              apply Finset.sum_eq_zero; intro a0 ha0
              apply Finset.sum_eq_zero; intro a1 ha1
              have hne : (![a0, a1, k - a0 - a1] : Fin 3 → ℕ) ≠ 0 := by
                intro heq
                have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
                simp at h0 h1 h2
                simp only [Finset.mem_range] at ha0 ha1; omega
              rw [hmixed0 _ hne]; simp
          simpa using hms
        · have hneg : f1NegMom (f1Piece (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun pt =>
              -df_da (h3BaseQ pt) * pt.2 0))) (r + 1)) = fun _ => 0 := by
            funext w
            have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
            have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
            simp only [f1NegMom, f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]
          rw [hneg]
          simp only [f1IterY, hzero_y, f1IterP, hzero_p, mul_zero, f1MultiSum, Finset.sum_const_zero,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
      simp only [f1DropAdjoint]
      rw [Finset.sum_congr rfl hterm]
      rcases k with _ | k
      · simp [f1DropQ0, g]
      · simp [f1DropQ0]
    · simp
  · intro pt _
    simp [f1Principal, h3FlattenGen, f1OfDrop, f1DropQ0]

private lemma h3_part4a :
    ∀ (U : Set F1PhasePt)
      (Li LjInv phiij : F1ZSym → F1ZSym)
      (Ei EjInv Eij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Ai Aj Bij : F1ZSym),
      IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      f1IsLocalOpMap U U Li Ei →
      f1IsLocalOpMap U U LjInv EjInv →
      f1IsLocalOpMap U U phiij Eij →
      (∀ f g : F1PhasePt → ℂ, Set.EqOn f g U → Set.EqOn (Ei f) (Ei g) U) →
      (∀ f g : F1PhasePt → ℂ, Set.EqOn f g U → Set.EqOn (Eij f) (Eij g) U) →
      f1ZIsAnalytic 1 U Ai → f1ZEqOn U (f1ZAdjoint 1 Ai) (f1ZSmul (-1) Ai) →
      f1ZIsAnalytic 1 U Aj → f1ZEqOn U (f1ZAdjoint 1 Aj) (f1ZSmul (-1) Aj) →
      f1ZIsAnalytic 1 U Bij → f1ZEqOn U (f1ZAdjoint 1 Bij) (f1ZSmul (-1) Bij) →
      let psiij := h3FlattenedComp Li LjInv phiij
      let Bflat := h3FlattenedGen Li psiij Ai Aj Bij
      f1ZIsAnalytic 1 U Bflat ∧
      f1ZEqOn U (f1ZAdjoint 1 Bflat) (f1ZSmul (-1) Bflat) ∧
      (∀ q ∈ U, f1Principal 1 Bflat q =
        f1Principal 1 Ai q + Ei (f1Principal 1 Bij) q -
          Ei (Eij (EjInv (f1Principal 1 Aj))) q) ∧
      ((∀ q ∈ U ∩ h3Lambda0Set,
          f1Principal 1 Ai q + Ei (f1Principal 1 Bij) q =
            Ei (Eij (EjInv (f1Principal 1 Aj))) q) →
        h3IsTangentSkewOp U Bflat) ∧
      (f1ZEqOn U Bij f1ZZero → f1ZEqOn U Bflat (f1ZSub Ai (psiij Aj))) ∧
      ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U P →
        f1ZEqOn U
          (f1ZSub
            (f1ZAdd (f1ZComm 1 m Ai (psiij P))
              (Li (f1ZComm 1 m Bij (phiij (LjInv P)))))
            (psiij (f1ZComm 1 m Aj P)))
          (f1ZComm 1 m Bflat (psiij P)) := by
  intro U Li LjInv phiij Ei EjInv Eij Ai Aj Bij _ _ _ hLi hLjInv hphi hEiEq hEijEq
    hAi hAiS hAj hAjS hBij hBijS
  dsimp only [h3FlattenedComp, h3FlattenedGen]
  have hLiBij : f1ZIsAnalytic 1 U (Li Bij) := (hLi.2.2.2.2.1 1 Bij hBij).1
  have hLjAj : f1ZIsAnalytic 1 U (LjInv Aj) := (hLjInv.2.2.2.2.1 1 Aj hAj).1
  have hphiLjAj : f1ZIsAnalytic 1 U (phiij (LjInv Aj)) := (hphi.2.2.2.2.1 1 _ hLjAj).1
  have hpsiAj : f1ZIsAnalytic 1 U (Li (phiij (LjInv Aj))) := (hLi.2.2.2.2.1 1 _ hphiLjAj).1
  have hSumAna : f1ZIsAnalytic 1 U (f1ZAdd Ai (Li Bij)) := h3_f1ZIsAnalytic_add hAi hLiBij
  have hBflatAna : f1ZIsAnalytic 1 U (f1ZSub (f1ZAdd Ai (Li Bij)) (Li (phiij (LjInv Aj)))) :=
    h3_f1ZIsAnalytic_sub hSumAna hpsiAj
  have hLiBijS : f1ZEqOn U (f1ZAdjoint 1 (Li Bij)) (f1ZSmul (-1) (Li Bij)) := by
    intro d q hq
    rw [← hLi.2.2.2.2.2.2 1 Bij hBij d q hq, hLi.1 _ _ hBijS d q hq, hLi.2.2.2.1 (-1) Bij d q hq]
  have hpsiAjS : f1ZEqOn U (f1ZAdjoint 1 (Li (phiij (LjInv Aj))))
      (f1ZSmul (-1) (Li (phiij (LjInv Aj)))) := by
    have h1 : f1ZEqOn U (f1ZAdjoint 1 (LjInv Aj)) (f1ZSmul (-1) (LjInv Aj)) := fun d q hq => by
      rw [← hLjInv.2.2.2.2.2.2 1 Aj hAj d q hq, hLjInv.1 _ _ hAjS d q hq,
        hLjInv.2.2.2.1 (-1) Aj d q hq]
    have h2 : f1ZEqOn U (f1ZAdjoint 1 (phiij (LjInv Aj))) (f1ZSmul (-1) (phiij (LjInv Aj))) :=
      fun d q hq => by
        rw [← hphi.2.2.2.2.2.2 1 _ hLjAj d q hq, hphi.1 _ _ h1 d q hq,
          hphi.2.2.2.1 (-1) _ d q hq]
    intro d q hq
    rw [← hLi.2.2.2.2.2.2 1 _ hphiLjAj d q hq, hLi.1 _ _ h2 d q hq,
      hLi.2.2.2.1 (-1) _ d q hq]
  have hBflatS : f1ZEqOn U (f1ZAdjoint 1 (f1ZSub (f1ZAdd Ai (Li Bij)) (Li (phiij (LjInv Aj)))))
      (f1ZSmul (-1) (f1ZSub (f1ZAdd Ai (Li Bij)) (Li (phiij (LjInv Aj))))) := by
    have hsub_eq : f1ZSub (f1ZAdd Ai (Li Bij)) (Li (phiij (LjInv Aj))) =
        f1ZAdd (f1ZAdd Ai (Li Bij)) (f1ZSmul (-1) (Li (phiij (LjInv Aj)))) := by
      funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
    intro d q hq
    rw [hsub_eq,
      h3_f1ZAdjoint_add hSumAna (h3_f1ZIsAnalytic_smul (-1) hpsiAj) d q hq]
    simp only [f1ZAdd]
    rw [h3_f1ZAdjoint_add hAi hLiBij d q hq,
      h3_f1ZAdjoint_smul (-1) hpsiAj d q hq]
    simp only [f1ZAdd, f1ZSmul]
    rw [hAiS d q hq, hLiBijS d q hq, hpsiAjS d q hq]
    simp only [f1ZSmul]
    ring
  have hBflatP : ∀ q ∈ U,
      f1Principal 1 (f1ZSub (f1ZAdd Ai (Li Bij)) (Li (phiij (LjInv Aj)))) q =
        f1Principal 1 Ai q + Ei (f1Principal 1 Bij) q - Ei (Eij (EjInv (f1Principal 1 Aj))) q := by
    intro q hq
    have hpr1 : f1Principal 1 (Li Bij) q = Ei (f1Principal 1 Bij) q :=
      (hLi.2.2.2.2.1 1 Bij hBij).2 q hq
    have hpr_j : Set.EqOn (f1Principal 1 (LjInv Aj)) (EjInv (f1Principal 1 Aj)) U :=
      fun w hw => (hLjInv.2.2.2.2.1 1 Aj hAj).2 w hw
    have hpr_phi : Set.EqOn (f1Principal 1 (phiij (LjInv Aj)))
        (Eij (EjInv (f1Principal 1 Aj))) U := fun w hw => by
      rw [(hphi.2.2.2.2.1 1 _ hLjAj).2 w hw, hEijEq _ _ hpr_j hw]
    have hpr2 : f1Principal 1 (Li (phiij (LjInv Aj))) q =
        Ei (Eij (EjInv (f1Principal 1 Aj))) q := by
      rw [(hLi.2.2.2.2.1 1 _ hphiLjAj).2 q hq, hEiEq _ _ hpr_phi hq]
    simp only [f1Principal, f1ZSub, f1ZAdd]
    change f1Principal 1 Ai q + f1Principal 1 (Li Bij) q -
        f1Principal 1 (Li (phiij (LjInv Aj))) q = _
    rw [hpr1, hpr2]
    rfl
  refine ⟨hBflatAna, hBflatS, hBflatP, ?_, ?_, ?_⟩
  · intro hvan
    refine ⟨hBflatAna, hBflatS, fun q hq => ?_⟩
    rw [hBflatP q hq.1, hvan q hq, sub_self]
  · -- Bij = 0 specialization
    intro hBij0 d q hq
    simp only [f1ZSub, f1ZAdd]
    rw [hLi.1 _ _ hBij0 d q hq, h3_f1LocalOpMap_zero hLi d q hq]
    simp [f1ZZero]
  · -- Exact commutator identity
    intro m P hP d q hq
    have hLjP : f1ZIsAnalytic m U (LjInv P) := (hLjInv.2.2.2.2.1 m P hP).1
    have hphiLjP : f1ZIsAnalytic m U (phiij (LjInv P)) := (hphi.2.2.2.2.1 m _ hLjP).1
    have hpsiP : f1ZIsAnalytic m U (Li (phiij (LjInv P))) := (hLi.2.2.2.2.1 m _ hphiLjP).1
    have h1 : Li (f1ZComm 1 m Bij (phiij (LjInv P))) d q.1 q.2 =
        f1ZComm 1 m (Li Bij) (Li (phiij (LjInv P))) d q.1 q.2 :=
      h3_f1LocalOpMap_comm hLi hBij hphiLjP d q hq
    have h2 : Li (phiij (LjInv (f1ZComm 1 m Aj P))) d q.1 q.2 =
        f1ZComm 1 m (Li (phiij (LjInv Aj))) (Li (phiij (LjInv P))) d q.1 q.2 := by
      have ha := h3_f1LocalOpMap_comm hLjInv hAj hP
      have hb := h3_f1LocalOpMap_comm hphi hLjAj hLjP
      have hc := h3_f1LocalOpMap_comm hLi hphiLjAj hphiLjP
      rw [hLi.1 _ _ (hphi.1 _ _ ha) d q hq, hLi.1 _ _ hb d q hq, hc d q hq]
    have hsub_eq : f1ZSub (f1ZAdd Ai (Li Bij)) (Li (phiij (LjInv Aj))) =
        f1ZAdd (f1ZAdd Ai (Li Bij)) (f1ZSmul (-1) (Li (phiij (LjInv Aj)))) := by
      funext d' y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
    simp only [f1ZSub, f1ZAdd]
    rw [h1, h2]
    simp only [f1ZComm, f1ZSub]
    rw [hsub_eq,
      h3_f1ZProd_add_left hSumAna (h3_f1ZIsAnalytic_smul (-1) hpsiAj) d q hq,
      h3_f1ZProd_add_right hSumAna (h3_f1ZIsAnalytic_smul (-1) hpsiAj) d q hq]
    simp only [f1ZAdd]
    rw [h3_f1ZProd_add_left hAi hLiBij d q hq,
      h3_f1ZProd_add_right hAi hLiBij d q hq,
      h3_f1ZProd_smul_left (-1) hpsiAj d q hq,
      h3_f1ZProd_smul_right (-1) hpsiAj d q hq]
    simp only [f1ZAdd, f1ZSmul]
    ring

/-! ### Private Helpers for Part 4d (Explicit Nontrivial Witness with `COp ≠ 1`) -/

/-- Explicit unitary normalized order-0 symbol `E(s) = exp(s p_0^{-1})` on `f1ConicSector`:
`E(s)(-k, y, p) = (s^k / k!) (p 0)⁻¹ ^ k` for `k ≥ 0`, and `0` for positive degrees. -/
private def h3ExpP0Inv (s : ℂ) : F1ZSym :=
  f1OfDrop 0 fun k _ p => s ^ k / (k.factorial : ℂ) * (p 0)⁻¹ ^ k

private lemma h3_f1DY_of_yIndep (i : Fin 3) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1DY i (fun w : F1PhasePt => g w.2) q = 0 := by
  simp only [f1DY]
  by_cases hg : DifferentiableAt ℂ g q.2
  · have hfd : HasFDerivAt (fun w : F1PhasePt => g w.2)
        ((fderiv ℂ g q.2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
      hg.hasFDerivAt.comp q hasFDerivAt_snd
    rw [hfd.fderiv]; simp
  · have hnd : ¬ DifferentiableAt ℂ (fun w : F1PhasePt => g w.2) q := by
      intro hd
      apply hg
      have hsec : HasFDerivAt (fun p : F1Coord => (q.1, p))
          (ContinuousLinearMap.inr ℂ F1Coord F1Coord) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      exact DifferentiableAt.comp (f := fun p : F1Coord => (q.1, p))
        (g := fun w : F1PhasePt => g w.2) q.2 hd hsec.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hnd]; simp

private lemma h3_f1IterY_of_yIndep (α : Fin 3 → ℕ) (hα : α ≠ 0) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1IterY α (fun w : F1PhasePt => g w.2) q = 0 := by
  have hzero_iter : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro i n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext w
      simp [Function.iterate_succ_apply', ih, f1DY]
  have hdy0 : ∀ (i : Fin 3), f1DY i (fun w : F1PhasePt => g w.2) = fun _ => 0 := fun i =>
    funext fun w => h3_f1DY_of_yIndep i g w
  have hpos : 0 < α 0 ∨ 0 < α 1 ∨ 0 < α 2 := by
    by_cases h0 : 0 < α 0
    · exact Or.inl h0
    · by_cases h1 : 0 < α 1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : 0 < α 2
        · exact Or.inr (Or.inr h2)
        · exfalso
          apply hα
          funext i
          fin_cases i
          · change α 0 = 0; omega
          · change α 1 = 0; omega
          · change α 2 = 0; omega
  simp only [f1IterY]
  rcases hpos with h0 | h1 | h2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
    rw [hk, Function.iterate_succ_apply, hdy0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]
  · by_cases h0 : α 0 = 0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
      rw [h0, Function.iterate_zero_apply, hk, Function.iterate_succ_apply, hdy0 1,
        hzero_iter 1 k, hzero_iter 2 (α 2)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk, Function.iterate_succ_apply, hdy0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]
  · by_cases h0 : α 0 = 0
    · by_cases h1 : α 1 = 0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h2)
        rw [h0, h1, Function.iterate_zero_apply, Function.iterate_zero_apply, hk,
          Function.iterate_succ_apply, hdy0 2, hzero_iter 2 k]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        rw [h0, Function.iterate_zero_apply, hk, Function.iterate_succ_apply, hdy0 1,
          hzero_iter 1 k, hzero_iter 2 (α 2)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk, Function.iterate_succ_apply, hdy0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]

private lemma h3_f1MultiSum_yIndep (k : ℕ) (f : (Fin 3 → ℕ) → ℂ)
    (hf : ∀ α : Fin 3 → ℕ, α ≠ 0 → f α = 0) :
    f1MultiSum k f = if k = 0 then f 0 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [f1MultiSum, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      ↓reduceIte]
    congr 1; funext i; fin_cases i <;> rfl
  · simp only [hk, ↓reduceIte, f1MultiSum]
    apply Finset.sum_eq_zero; intro a0 ha0
    apply Finset.sum_eq_zero; intro a1 ha1
    apply hf
    intro heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp at h0 h1 h2
    have hle : a0 + a1 ≤ k := by
      simp only [Finset.mem_range] at ha0 ha1; omega
    omega

private lemma h3_expP0Inv_analytic (s : ℂ) :
    f1ZIsAnalytic 0 f1ConicSector (h3ExpP0Inv s) := by
  have hOpen : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have hConic : f1IsConic f1ConicSector := fun q hq c hc => by
    change c * q.2 0 ≠ 0
    exact mul_ne_zero hc hq
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [h3ExpP0Inv, f1OfDrop, hnot],
    hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · have hpiece : f1Piece (f1ToDrop 0 (h3ExpP0Inv s)) r =
        fun q : F1PhasePt => (s ^ r / (r.factorial : ℂ)) * (q.2 0)⁻¹ ^ r := by
      funext q
      simp [f1Piece, f1ToDrop, h3ExpP0Inv, f1OfDrop]
    rw [hpiece]
    intro q hq
    have hq0 : q.2 0 ≠ 0 := hq
    have hproj : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) q :=
      (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt q.2 |>.comp analyticAt_snd
    exact analyticAt_const.mul ((hproj.inv hq0).pow r)
  · intro q _ c _
    have hle : -(r : ℤ) ≤ 0 := by omega
    have htr : (- -(r : ℤ)).toNat = r := by omega
    simp only [f1Piece, f1ToDrop, h3ExpP0Inv, f1OfDrop, zero_sub, hle, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_natCast, inv_pow, mul_inv, mul_pow]
    rw [htr]
    ring
  · by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun q : F1PhasePt => ‖q.2 0‖) K :=
        (continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp continuous_snd)).continuousOn
      obtain ⟨q0, hq0K, hmin⟩ := hK.exists_isMinOn hKne hcont
      have hpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKU hq0K)
      let A : ℝ := max 1 (‖s‖ / ‖q0.2 0‖)
      refine ⟨1, A, zero_le_one, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r q hq => ?_⟩
      have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have hnat : ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
      simp only [f1ToDrop, h3ExpP0Inv, f1OfDrop, hle, hnat, ↓reduceIte]
      have hqpos : ‖q0.2 0‖ ≤ ‖q.2 0‖ := hmin hq
      have hinvle : ‖q.2 0‖⁻¹ ≤ ‖q0.2 0‖⁻¹ := inv_anti₀ hpos hqpos
      have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      rw [norm_mul, norm_div, norm_pow, norm_pow, norm_inv, Complex.norm_natCast]
      have h1 : ‖s‖ ^ r / (r.factorial : ℝ) * (‖q.2 0‖⁻¹) ^ r ≤
          (‖s‖ / ‖q0.2 0‖) ^ r := by
        rw [div_pow, div_eq_mul_inv]
        have hstep : ‖s‖ ^ r / (r.factorial : ℝ) ≤ ‖s‖ ^ r :=
          div_le_self (pow_nonneg (norm_nonneg s) r) hfac1
        have hpow : (‖q.2 0‖⁻¹) ^ r ≤ (‖q0.2 0‖ ^ r)⁻¹ := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinvle r
        exact mul_le_mul hstep hpow (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) r)
          (pow_nonneg (norm_nonneg s) r)
      calc
        ‖s‖ ^ r / (r.factorial : ℝ) * (‖q.2 0‖⁻¹) ^ r
          ≤ (‖s‖ / ‖q0.2 0‖) ^ r := h1
        _ ≤ A ^ r := pow_le_pow_left₀ (div_nonneg (norm_nonneg s) (le_of_lt hpos))
            (le_max_right _ _) r
        _ ≤ 1 * A ^ r * (r.factorial : ℝ) := by
            rw [one_mul]
            exact le_mul_of_one_le_right (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) r) hfac1
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩

private lemma h3_expP0Inv_firstUnit (s : ℂ) :
    f1FirstUnitClass f1ConicSector (h3ExpP0Inv s) := by
  refine ⟨(h3_expP0Inv_analytic s).1, fun q _ => ?_⟩
  simp [h3ExpP0Inv, f1OfDrop]

private lemma h3_expP0Inv_prod (s t : ℂ) :
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (h3ExpP0Inv s) (h3ExpP0Inv t)) (h3ExpP0Inv (s + t)) := by
  intro d q _
  simp only [f1ZProd, f1OfDrop, zero_add]
  split_ifs with hd
  · simp only [f1DropProd]
    set k : ℕ := (0 - d).toNat
    have hsum : ∀ r ∈ Finset.range (k + 1),
        ∑ x ∈ Finset.range (k + 1 - r),
          f1MultiSum (k - r - x)
            (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece (f1ToDrop 0 (h3ExpP0Inv s)) r) q *
              f1IterY α (f1Piece (f1ToDrop 0 (h3ExpP0Inv t)) x) q) =
        (s ^ r / (r.factorial : ℂ) * (q.2 0)⁻¹ ^ r) *
          (t ^ (k - r) / ((k - r).factorial : ℂ) * (q.2 0)⁻¹ ^ (k - r)) := by
      intro r hr
      have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hterm : ∀ x ∈ Finset.range (k + 1 - r),
          f1MultiSum (k - r - x)
            (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece (f1ToDrop 0 (h3ExpP0Inv s)) r) q *
              f1IterY α (f1Piece (f1ToDrop 0 (h3ExpP0Inv t)) x) q) =
          if x = k - r then
            (s ^ r / (r.factorial : ℂ) * (q.2 0)⁻¹ ^ r) *
              (t ^ x / (x.factorial : ℂ) * (q.2 0)⁻¹ ^ x)
          else 0 := by
        intro x hx
        have hxle : x ≤ k - r := by
          have := Finset.mem_range.mp hx; omega
        have hms := h3_f1MultiSum_yIndep (k - r - x)
          (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1Piece (f1ToDrop 0 (h3ExpP0Inv s)) r) q *
            f1IterY α (f1Piece (f1ToDrop 0 (h3ExpP0Inv t)) x) q)
          (fun α hα => by
            have hp : f1Piece (f1ToDrop 0 (h3ExpP0Inv t)) x =
                fun w : F1PhasePt => (t ^ x / (x.factorial : ℂ) * (w.2 0)⁻¹ ^ x) := by
              funext w; simp [f1Piece, f1ToDrop, h3ExpP0Inv, f1OfDrop]
            rw [hp, h3_f1IterY_of_yIndep α hα (fun p => t ^ x / (x.factorial : ℂ) * (p 0)⁻¹ ^ x) q,
              mul_zero])
        rw [hms]
        have hiff : k - r - x = 0 ↔ x = k - r := by omega
        by_cases hxr : x = k - r
        · simp only [hxr, Nat.sub_self, ↓reduceIte]
          simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, h3ExpP0Inv, f1OfDrop]
        · have hne : k - r - x ≠ 0 := fun h => hxr (hiff.mp h)
          simp [hne, hxr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : k - r ∈ Finset.range (k + 1 - r) := by
        rw [Finset.mem_range]; omega
      simp [hmem]
    rw [Finset.sum_congr rfl hsum]
    simp only [h3ExpP0Inv, f1OfDrop, hd, ↓reduceIte]
    have hpow : ∀ r ∈ Finset.range (k + 1),
        (s ^ r / (r.factorial : ℂ) * (q.2 0)⁻¹ ^ r) *
          (t ^ (k - r) / ((k - r).factorial : ℂ) * (q.2 0)⁻¹ ^ (k - r)) =
        (((k.choose r : ℂ) * s ^ r * t ^ (k - r)) / (k.factorial : ℂ)) * (q.2 0)⁻¹ ^ k := by
      intro r hr
      have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hchoose : (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) =
          (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrle
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpp : (q.2 0)⁻¹ ^ r * (q.2 0)⁻¹ ^ (k - r) = (q.2 0)⁻¹ ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hrle]
      calc
        (s ^ r / (r.factorial : ℂ) * (q.2 0)⁻¹ ^ r) *
            (t ^ (k - r) / ((k - r).factorial : ℂ) * (q.2 0)⁻¹ ^ (k - r))
          = (s ^ r * t ^ (k - r)) / ((r.factorial : ℂ) * ((k - r).factorial : ℂ)) *
              ((q.2 0)⁻¹ ^ r * (q.2 0)⁻¹ ^ (k - r)) := by ring
        _ = (s ^ r * t ^ (k - r)) / ((r.factorial : ℂ) * ((k - r).factorial : ℂ)) *
              (q.2 0)⁻¹ ^ k := by rw [hpp]
        _ = ((k.choose r : ℂ) * s ^ r * t ^ (k - r)) / (k.factorial : ℂ) * (q.2 0)⁻¹ ^ k := by
            congr 1
            field_simp [hrf, hkrf, hkf]
            linear_combination s ^ r * t ^ (k - r) * hchoose.symm
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, ← Finset.sum_div]
    congr 1
    rw [add_pow]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  · simp [h3ExpP0Inv, f1OfDrop, hd]

private lemma h3_expP0Inv_adjoint (s : ℂ) :
    f1ZEqOn f1ConicSector (f1ZAdjoint 0 (h3ExpP0Inv s)) (h3ExpP0Inv (-s)) := by
  intro d q _
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint]
    set k : ℕ := (0 - d).toNat
    have hterm : ∀ r ∈ Finset.range (k + 1),
        f1MultiSum (k - r)
          (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (h3ExpP0Inv s)) r))) q) =
        if r = k then (-s) ^ r / (r.factorial : ℂ) * (q.2 0)⁻¹ ^ r else 0 := by
      intro r hr
      have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hp : f1NegMom (f1Piece (f1ToDrop 0 (h3ExpP0Inv s)) r) =
          fun w : F1PhasePt => (s ^ r / (r.factorial : ℂ) * (-w.2 0)⁻¹ ^ r) := by
        funext w; simp [f1NegMom, f1Piece, f1ToDrop, h3ExpP0Inv, f1OfDrop]
      have hms := h3_f1MultiSum_yIndep (k - r)
        (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (h3ExpP0Inv s)) r))) q)
        (fun α hα => by
          have hiter0 : f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (h3ExpP0Inv s)) r)) = fun _ => 0 := by
            funext w
            rw [hp]
            exact h3_f1IterY_of_yIndep α hα
              (fun p : F1Coord => s ^ r / (r.factorial : ℂ) * (-p 0)⁻¹ ^ r) w
          have hP0 : ∀ (β : Fin 3 → ℕ), f1IterP β (fun _ : F1PhasePt => (0 : ℂ)) q = 0 := by
            intro β
            have hz : ∀ (i : Fin 3) (n : ℕ),
                (f1DP i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
              intro i n
              induction n with
              | zero => rfl
              | succ n ih =>
                funext w; simp [Function.iterate_succ_apply', ih, f1DP]
            simp [f1IterP, hz]
          rw [hiter0, hP0, mul_zero])
      rw [hms]
      have hiff : k - r = 0 ↔ r = k := by omega
      by_cases hrk : r = k
      · rw [hp]
        simp only [hrk, Nat.sub_self, ↓reduceIte, f1MultiFact, f1IterP, f1IterY, Pi.zero_apply,
          Function.iterate_zero_apply, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one,
          one_mul, inv_neg]
        rw [neg_pow s, neg_pow (q.2 0)⁻¹]
        ring
      · have hne : k - r ≠ 0 := fun h => hrk (hiff.mp h)
        simp [hne, hrk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : k ∈ Finset.range (k + 1) := Finset.self_mem_range_succ k
    simp only [hmem, ↓reduceIte, h3ExpP0Inv, f1OfDrop, hd]
    rfl
  · simp [h3ExpP0Inv, f1OfDrop, hd]

private lemma h3_expP0Inv_zero :
    f1ZEqOn f1ConicSector (h3ExpP0Inv 0) f1ZOne := by
  intro d q _
  simp only [h3ExpP0Inv, f1ZOne, f1OfDrop, f1DropOne]
  split_ifs with hd h0
  · rw [h0]; simp
  · rw [zero_pow h0]; simp
  · rfl

private def h3WitnessModAct (P : F1ZSym) (v : OpModSec) : OpModSec :=
  fun d q t =>
    if d ≤ 0 then
      ∑ k ∈ Finset.range ((-d).toNat + 1), P (-(k : ℤ)) 0 ![t, 0, 0] * v (d + (k : ℤ)) q t
    else 0

private lemma h3_witnessModAct_exp_comp (s1 s2 : ℂ) (v : OpModSec)
    (d : ℤ) (q : ℂ × ℂ) (t : ℂ) :
    h3WitnessModAct (h3ExpP0Inv s1) (h3WitnessModAct (h3ExpP0Inv s2) v) d q t =
      h3WitnessModAct (h3ExpP0Inv (s1 + s2)) v d q t := by
  simp only [h3WitnessModAct]
  split_ifs with hd
  · set N : ℕ := (-d).toNat
    have hdN : d = -(N : ℤ) := by omega
    have hinner : ∀ a ∈ Finset.range (N + 1),
        h3ExpP0Inv s1 (-(a : ℤ)) 0 ![t, 0, 0] *
          (if d + (a : ℤ) ≤ 0 then
            ∑ b ∈ Finset.range ((-(d + (a : ℤ))).toNat + 1),
              h3ExpP0Inv s2 (-(b : ℤ)) 0 ![t, 0, 0] * v (d + (a : ℤ) + (b : ℤ)) q t
          else 0) =
        ∑ r ∈ Finset.range (N + 1),
          if a ≤ r then
            (s1 ^ a / (a.factorial : ℂ) * t⁻¹ ^ a) *
              (s2 ^ (r - a) / ((r - a).factorial : ℂ) * t⁻¹ ^ (r - a)) *
              v (d + (r : ℤ)) q t
          else 0 := by
      intro a ha
      have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hda : d + (a : ℤ) ≤ 0 := by omega
      have hnat : (-(d + (a : ℤ))).toNat = N - a := by omega
      have hle_a : -(a : ℤ) ≤ 0 := by omega
      have hna : (0 - -(a : ℤ)).toNat = a := by omega
      simp only [hda, ↓reduceIte, hnat, h3ExpP0Inv, f1OfDrop, hle_a, hna, Matrix.cons_val_zero,
        Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      have hbij : Finset.sum (Finset.filter (fun r => a ≤ r) (Finset.range (N + 1)))
          (fun r => (s1 ^ a / (a.factorial : ℂ) * t⁻¹ ^ a) *
            (s2 ^ (r - a) / ((r - a).factorial : ℂ) * t⁻¹ ^ (r - a)) * v (d + (r : ℤ)) q t) =
          ∑ b ∈ Finset.range (N - a + 1),
            (s1 ^ a / (a.factorial : ℂ) * t⁻¹ ^ a) *
              (s2 ^ b / (b.factorial : ℂ) * t⁻¹ ^ b) * v (d + ((a + b : ℕ) : ℤ)) q t := by
        refine Finset.sum_bij (fun r _ => r - a) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
        · intro r1 hr1 r2 hr2 heq
          simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2; omega
        · intro b hb
          refine ⟨a + b, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢; omega
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          have hadd : a + (r - a) = r := by omega
          rw [hadd]
      rw [hbij]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hleb : -(b : ℤ) ≤ 0 := by omega
      have hnb : (0 - -(b : ℤ)).toNat = b := by omega
      simp only [hleb, hnb, ↓reduceIte, Nat.cast_add, add_assoc]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hler : -(r : ℤ) ≤ 0 := by omega
    have hnr : (0 - -(r : ℤ)).toNat = r := by omega
    simp only [h3ExpP0Inv, f1OfDrop, hler, hnr, ↓reduceIte, Matrix.cons_val_zero]
    rw [← Finset.sum_filter]
    have hfilt : Finset.filter (fun a => a ≤ r) (Finset.range (N + 1)) = Finset.range (r + 1) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, ← Finset.sum_mul]
    congr 1
    have hpow : ∀ a ∈ Finset.range (r + 1),
        (s1 ^ a / (a.factorial : ℂ) * t⁻¹ ^ a) *
          (s2 ^ (r - a) / ((r - a).factorial : ℂ) * t⁻¹ ^ (r - a)) =
        (((r.choose a : ℂ) * s1 ^ a * s2 ^ (r - a)) / (r.factorial : ℂ)) * t⁻¹ ^ r := by
      intro a ha
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hchoose : (r.choose a : ℂ) * (a.factorial : ℂ) * ((r - a).factorial : ℂ) =
          (r.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial har
      have haf : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have hraf : ((r - a).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - a))
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have htp : t⁻¹ ^ a * t⁻¹ ^ (r - a) = t⁻¹ ^ r := by
        rw [← pow_add, Nat.add_sub_of_le har]
      calc
        (s1 ^ a / (a.factorial : ℂ) * t⁻¹ ^ a) *
            (s2 ^ (r - a) / ((r - a).factorial : ℂ) * t⁻¹ ^ (r - a))
          = (s1 ^ a * s2 ^ (r - a)) / ((a.factorial : ℂ) * ((r - a).factorial : ℂ)) *
              (t⁻¹ ^ a * t⁻¹ ^ (r - a)) := by ring
        _ = (s1 ^ a * s2 ^ (r - a)) / ((a.factorial : ℂ) * ((r - a).factorial : ℂ)) *
              t⁻¹ ^ r := by rw [htp]
        _ = ((r.choose a : ℂ) * s1 ^ a * s2 ^ (r - a)) / (r.factorial : ℂ) * t⁻¹ ^ r := by
            congr 1; field_simp [haf, hraf, hrf]
            linear_combination s1 ^ a * s2 ^ (r - a) * hchoose.symm
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, ← Finset.sum_div]
    congr 1
    rw [add_pow]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  · rfl

/-! ### Private Helpers for Part 4b & 4c (Schur's Lemma on `ℳ_0`, Module Descent, Framed Uniqueness) -/

private lemma h3_isOpen_coneDom {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h3ConeDom V) := by
  have h1 : IsOpen {qt : H3ModPt | qt.1 ∈ V} := hV.preimage continuous_fst
  have h2 : IsOpen {qt : H3ModPt | qt.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  exact h1.inter h2

private lemma h3_isConic_coneDom (V : Set H3ModQ) : h3ModIsConic (h3ConeDom V) :=
  fun _ hqt _ hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩

private lemma h3_isOpen_tube {V : Set H3ModQ} {rZ rTheta : ℝ} (hV : IsOpen V) :
    IsOpen (h3Tube V rZ rTheta) := by
  have hp0 : Continuous (fun pt : F1PhasePt => pt.2 0) :=
    (continuous_apply (0 : Fin 3)).comp continuous_snd
  have hp1 : Continuous (fun pt : F1PhasePt => pt.2 1) :=
    (continuous_apply (1 : Fin 3)).comp continuous_snd
  have hp2 : Continuous (fun pt : F1PhasePt => pt.2 2) :=
    (continuous_apply (2 : Fin 3)).comp continuous_snd
  have hz : Continuous (fun pt : F1PhasePt => pt.1 0) :=
    (continuous_apply (0 : Fin 3)).comp continuous_fst
  have hbq : Continuous h3BaseQ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst
  have hS0 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hp0
  have hS1 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hV.preimage hbq
  have hS2 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp hz)
  have hquot1 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖)
      {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    (hp1.continuousOn.div hp0.continuousOn fun _ h => h).norm
  have hquot2 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖)
      {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    (hp2.continuousOn.div hp0.continuousOn fun _ h => h).norm
  have hS3 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 1 / pt.2 0‖ < rTheta}) :=
    hquot1.isOpen_inter_preimage hS0 isOpen_Iio
  have hS4 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 2 / pt.2 0‖ < rTheta}) :=
    hquot2.isOpen_inter_preimage hS0 isOpen_Iio
  change IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ h3BaseQ pt ∈ V ∧ ‖pt.1 0‖ < rZ ∧
    ‖pt.2 1 / pt.2 0‖ < rTheta ∧ ‖pt.2 2 / pt.2 0‖ < rTheta}
  have heq' : {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ h3BaseQ pt ∈ V ∧ ‖pt.1 0‖ < rZ ∧
      ‖pt.2 1 / pt.2 0‖ < rTheta ∧ ‖pt.2 2 / pt.2 0‖ < rTheta} =
      ({pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
        (({pt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 1 / pt.2 0‖ < rTheta}) ∩
         ({pt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 2 / pt.2 0‖ < rTheta})) := by
    ext pt; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq']
  exact (hS1.inter hS2).inter (hS3.inter hS4)

private lemma h3_isConic_tube (V : Set H3ModQ) (rZ rTheta : ℝ) :
    f1IsConic (h3Tube V rZ rTheta) := by
  intro pt hpt c hc
  rcases hpt with ⟨hp0, hqV, hz, ht1, ht2⟩
  refine ⟨mul_ne_zero hc hp0, hqV, hz, ?_, ?_⟩
  · change ‖(c * pt.2 1) / (c * pt.2 0)‖ < rTheta
    rw [mul_div_mul_left _ _ hc]; exact ht1
  · change ‖(c * pt.2 2) / (c * pt.2 0)‖ < rTheta
    rw [mul_div_mul_left _ _ hc]; exact ht2

private lemma h3_modGen_analytic {V : Set H3ModQ} (hV : IsOpen V) :
    h3ModIsAnalytic 0 (h3ConeDom V) h3ModGen := by
  refine ⟨h3_isOpen_coneDom hV, h3_isConic_coneDom V, fun _ hqt => hqt.2, fun r => ⟨?_, ?_⟩,
    fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r qt _ => ?_⟩⟩
  · rcases r with _ | r
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
  · rcases r with _ | r
    · intro qt _ c _; simp [h3ModPiece, h3ModGen]
    · intro qt _ c _; simp [h3ModPiece, h3ModGen]
  · rcases r with _ | r
    · simp [h3ModGen]
    · simp only [h3ModGen, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_zero]
      positivity

private lemma h3_modIsAnalytic_mono {d : ℤ} {V1 V2 : Set H3ModQ} {f : H3ModForm}
    (hV1 : IsOpen V1) (hsub : V1 ⊆ V2) (hf : h3ModIsAnalytic d (h3ConeDom V2) f) :
    h3ModIsAnalytic d (h3ConeDom V1) f := by
  have hW : h3ConeDom V1 ⊆ h3ConeDom V2 := fun qt hqt => ⟨hsub hqt.1, hqt.2⟩
  refine ⟨h3_isOpen_coneDom hV1, h3_isConic_coneDom V1, fun _ hqt => hqt.2,
    fun r => ⟨(hf.2.2.2.1 r).1.mono hW, fun qt hqt c hc => (hf.2.2.2.1 r).2 qt (hW hqt) c hc⟩,
    fun K hK hKW => hf.2.2.2.2 K hK (hKW.trans hW)⟩

private lemma h3_modIsAnalytic_smul {d : ℤ} {W : Set H3ModPt} (c : ℂ) {f : H3ModForm}
    (hf : h3ModIsAnalytic d W f) :
    h3ModIsAnalytic d W (h3ModSmul c f) := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKW => ?_⟩
  · exact analyticOnNhd_const.mul (hf.2.2.2.1 r).1
  · intro qt hqt lam hlam
    have hhom := (hf.2.2.2.1 r).2 qt hqt lam hlam
    simp only [h3ModPiece] at hhom
    simp only [h3ModPiece, h3ModSmul]
    rw [hhom]; ring
  · obtain ⟨M, A, hM, hA, hG⟩ := hf.2.2.2.2 K hK hKW
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
    simp only [h3ModSmul, norm_mul]
    calc
      ‖c‖ * ‖f r qt.1 qt.2‖ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hG r qt hqt) (norm_nonneg c)
      _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

private lemma h3_f1ZIsAnalytic_mono {m : ℤ} {U1 U2 : Set F1PhasePt} {P : F1ZSym}
    (hO1 : IsOpen U1) (hC1 : f1IsConic U1) (hsub : U1 ⊆ U2) (hP : f1ZIsAnalytic m U2 P) :
    f1ZIsAnalytic m U1 P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hO1, hC1,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private lemma h3_f1ZIsAnalytic_tube_mono {m : ℤ} {V1 V2 : Set H3ModQ} {rZ rTheta : ℝ} {P : F1ZSym}
    (hV1 : IsOpen V1) (hsub : V1 ⊆ V2) (hP : f1ZIsAnalytic m (h3Tube V2 rZ rTheta) P) :
    f1ZIsAnalytic m (h3Tube V1 rZ rTheta) P :=
  h3_f1ZIsAnalytic_mono (h3_isOpen_tube hV1) (h3_isConic_tube V1 rZ rTheta)
    (show h3Tube V1 rZ rTheta ⊆ h3Tube V2 rZ rTheta from
      fun _ hpt => ⟨hpt.1, hsub hpt.2.1, hpt.2.2⟩) hP

private lemma h3_opDq_analytic {V : Set H3ModQ} {rZ rTheta : ℝ} (hV : IsOpen V) (i : Fin 2) :
    f1ZIsAnalytic 1 (h3Tube V rZ rTheta) (h3OpDq i) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 1 := not_le.mpr hd
      simp [h3OpDq, f1ZCoordP, f1OfDrop, hnot],
    h3_isOpen_tube hV, h3_isConic_tube V rZ rTheta, fun r => ⟨?_, ?_⟩, fun K hK _ => ?_⟩
  · rcases r with _ | r
    · have hp : f1Piece (f1ToDrop 1 (h3OpDq i)) 0 = fun q : F1PhasePt => q.2 i.succ := by
        funext q; simp [f1Piece, f1ToDrop, h3OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
      rw [hp]
      intro q _
      exact ((ContinuousLinearMap.proj (R := ℂ) i.succ).analyticAt q.2).comp analyticAt_snd
    · have hp : f1Piece (f1ToDrop 1 (h3OpDq i)) (r + 1) = fun _ => 0 := by
        funext q
        have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
        have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
        simp only [f1Piece, f1ToDrop, h3OpDq, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]
      rw [hp]; exact analyticOnNhd_const
  · rcases r with _ | r
    · intro q _ c _; simp [f1Piece, f1ToDrop, h3OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
    · intro q _ c _
      have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
      have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
      simp only [f1Piece, f1ToDrop, h3OpDq, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne,
        mul_zero]
  · by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun q : F1PhasePt => ‖q.2 i.succ‖) K :=
        (continuous_norm.comp ((continuous_apply i.succ).comp continuous_snd)).continuousOn
      obtain ⟨q0, _, hmax⟩ := hK.exists_isMaxOn hKne hcont
      refine ⟨‖q0.2 i.succ‖, 1, norm_nonneg _, zero_lt_one, fun r q hq => ?_⟩
      rcases r with _ | r
      · simpa [f1ToDrop, h3OpDq, f1ZCoordP, f1OfDrop, f1DropQ0] using hmax hq
      · have hle : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
        have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
        simp only [f1ToDrop, h3OpDq, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
        positivity
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ h => False.elim h⟩

private lemma h3_f1DP_of_pIndep (i : Fin 3) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1DP i (fun w : F1PhasePt => g w.1) q = 0 := by
  simp only [f1DP]
  by_cases hg : DifferentiableAt ℂ g q.1
  · have hfd : HasFDerivAt (fun w : F1PhasePt => g w.1)
        ((fderiv ℂ g q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
      hg.hasFDerivAt.comp q hasFDerivAt_fst
    rw [hfd.fderiv]; simp
  · have hnd : ¬ DifferentiableAt ℂ (fun w : F1PhasePt => g w.1) q := by
      intro hd; apply hg
      have hsec : HasFDerivAt (fun y : F1Coord => (y, q.2))
          (ContinuousLinearMap.inl ℂ F1Coord F1Coord) q.1 :=
        (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
      exact DifferentiableAt.comp (f := fun y : F1Coord => (y, q.2))
        (g := fun w : F1PhasePt => g w.1) q.1 hd hsec.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hnd]; simp

private lemma h3_f1IterP_of_pIndep (α : Fin 3 → ℕ) (hα : α ≠ 0) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1IterP α (fun w : F1PhasePt => g w.1) q = 0 := by
  have hzero_iter : ∀ (i : Fin 3) (n : ℕ), (f1DP i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ih => funext w; simp [Function.iterate_succ_apply', ih, f1DP]
  have hdp0 : ∀ (i : Fin 3), f1DP i (fun w : F1PhasePt => g w.1) = fun _ => 0 := fun i =>
    funext fun w => h3_f1DP_of_pIndep i g w
  have hpos : 0 < α 0 ∨ 0 < α 1 ∨ 0 < α 2 := by
    by_cases h0 : 0 < α 0
    · exact Or.inl h0
    · by_cases h1 : 0 < α 1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : 0 < α 2
        · exact Or.inr (Or.inr h2)
        · exfalso; apply hα; funext i; fin_cases i <;> dsimp <;> omega
  simp only [f1IterP]
  rcases hpos with h0 | h1 | h2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
    rw [hk, Function.iterate_succ_apply, hdp0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]
  · by_cases h0 : α 0 = 0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
      rw [h0, Function.iterate_zero_apply, hk, Function.iterate_succ_apply, hdp0 1,
        hzero_iter 1 k, hzero_iter 2 (α 2)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk, Function.iterate_succ_apply, hdp0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]
  · by_cases h0 : α 0 = 0
    · by_cases h1 : α 1 = 0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h2)
        rw [h0, h1, Function.iterate_zero_apply, Function.iterate_zero_apply, hk,
          Function.iterate_succ_apply, hdp0 2, hzero_iter 2 k]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        rw [h0, Function.iterate_zero_apply, hk, Function.iterate_succ_apply, hdp0 1,
          hzero_iter 1 k, hzero_iter 2 (α 2)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk, Function.iterate_succ_apply, hdp0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]

private lemma h3_opP0_eval (d : ℤ) (y p : F1Coord) :
    h3OpP0 d y p = if d = 1 then y 0 * p 0 else if d = 0 then (1 / 2 : ℂ) else 0 := by
  have hprod : f1ZProd 0 1 (f1ZCoordY 0) (f1ZCoordP 0) d y p = if d = 1 then y 0 * p 0 else 0 := by
    simp only [f1ZProd, f1OfDrop, zero_add]
    by_cases hd : d ≤ 1
    · simp only [hd, ↓reduceIte]
      set k : ℕ := (1 - d).toNat
      have hk1 : d = 1 ↔ k = 0 := by omega
      simp only [f1DropProd]
      have hterm : ∀ r ∈ Finset.range (k + 1),
          ∑ s ∈ Finset.range (k + 1 - r),
            f1MultiSum (k - r - s)
              (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) r) (y, p) *
                f1IterY α (f1Piece (f1ToDrop 1 (f1ZCoordP 0)) s) (y, p)) =
          if r = 0 ∧ k = 0 then y 0 * p 0 else 0 := by
        intro r _
        rcases r with _ | r
        · have hs_term : ∀ s ∈ Finset.range (k + 1),
              f1MultiSum (k - 0 - s)
                (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) (y, p) *
                  f1IterY α (f1Piece (f1ToDrop 1 (f1ZCoordP 0)) s) (y, p)) =
              if s = 0 ∧ k = 0 then y 0 * p 0 else 0 := by
            intro s _
            rcases s with _ | s
            · have hp0 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0 = fun w : F1PhasePt => w.1 0 := by
                funext w; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
              have hq0 : f1Piece (f1ToDrop 1 (f1ZCoordP 0)) 0 = fun w : F1PhasePt => w.2 0 := by
                funext w; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
              rw [hp0, hq0, Nat.sub_zero, Nat.sub_zero]
              rw [h3_f1MultiSum_yIndep k _ (fun α hα => by
                rw [h3_f1IterP_of_pIndep α hα (fun u : F1Coord => u 0) (y, p)]; simp)]
              by_cases hk0 : k = 0
              · rw [hk0]; simp [f1MultiFact, f1IterP, f1IterY]
              · simp [hk0]
            · have hqs : f1Piece (f1ToDrop 1 (f1ZCoordP 0)) (s + 1) = fun _ => 0 := by
                funext w
                have hle : (1 : ℤ) - ((s + 1 : ℕ) : ℤ) ≤ 1 := by omega
                have hne : (1 - (1 - ((s + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
                simp only [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]
              rw [hqs]
              have hz : ∀ α, f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) (y, p) = 0 := fun α => by
                by_cases hα : α = 0
                · subst hα; simp [f1IterY]
                · exact h3_f1IterY_of_yIndep α hα (fun _ => 0) (y, p)
              simp [f1MultiSum, hz]
          rw [Nat.sub_zero, Finset.sum_congr rfl hs_term]
          by_cases hk0 : k = 0
          · rw [hk0]; simp
          · simp [hk0]
        · have hpr : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) (r + 1) = fun _ => 0 := by
            funext w
            have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
            have hne : (0 - (0 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
            simp only [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]
          rw [hpr]
          have hz : ∀ α, f1IterP α (fun _ : F1PhasePt => (0 : ℂ)) (y, p) = 0 := fun α => by
            by_cases hα : α = 0
            · subst hα; simp [f1IterP]
            · exact h3_f1IterP_of_pIndep α hα (fun _ => 0) (y, p)
          simp [f1MultiSum, hz]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk0 : k = 0
      · have hd1 : d = 1 := hk1.mpr hk0
        rw [hk0]; simp [hd1]
      · have hd1 : d ≠ 1 := fun h => hk0 (hk1.mp h)
        simp [hk0, hd1]
    · have hd1 : d ≠ 1 := by omega
      simp only [hd, hd1, ↓reduceIte]
  simp only [h3OpP0, f1ZAdd, f1ZSmul, hprod]
  by_cases hd1 : d = 1
  · subst hd1; simp [f1ZOne, f1OfDrop]
  · by_cases hd0 : d = 0
    · subst hd0; simp [f1ZOne, f1OfDrop, f1DropOne]
    · have h1 : f1ZOne d y p = 0 := by
        simp only [f1ZOne, f1OfDrop, f1DropOne]
        split_ifs with hle h0
        · exfalso; apply hd0; omega
        · rfl
        · rfl
      simp [hd1, hd0, h1]

private lemma h3_opP0_analytic {V : Set H3ModQ} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic 1 (h3Tube V rZ rTheta) h3OpP0 := by
  refine ⟨fun d hd q _ => by
      rw [h3_opP0_eval]
      have h1 : d ≠ 1 := by omega
      have h0 : d ≠ 0 := by omega
      simp [h1, h0],
    h3_isOpen_tube hV, h3_isConic_tube V rZ rTheta, fun r => ⟨?_, ?_⟩, fun K hK _ => ?_⟩
  · rcases r with _ | _ | r
    · have hp : f1Piece (f1ToDrop 1 h3OpP0) 0 = fun q : F1PhasePt => q.1 0 * q.2 0 := by
        funext q; simp [f1Piece, f1ToDrop, h3_opP0_eval]
      rw [hp]; intro q _
      exact (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt q.1).comp analyticAt_fst).mul
        (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt q.2).comp analyticAt_snd)
    · have hp : f1Piece (f1ToDrop 1 h3OpP0) 1 = fun _ => (1 / 2 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, h3_opP0_eval]
      rw [hp]; exact analyticOnNhd_const
    · have hp : f1Piece (f1ToDrop 1 h3OpP0) (r + 2) = fun _ => 0 := by
        funext q
        have h1 : (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 := by omega
        have h0 : (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [f1Piece, f1ToDrop, h3_opP0_eval, h1, h0, ↓reduceIte]
      rw [hp]; exact analyticOnNhd_const
  · rcases r with _ | _ | r
    · intro q _ c _; simp [f1Piece, f1ToDrop, h3_opP0_eval]; ring
    · intro q _ c _; simp [f1Piece, f1ToDrop, h3_opP0_eval]
    · intro q _ c _
      have h1 : (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 := by omega
      have h0 : (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [f1Piece, f1ToDrop, h3_opP0_eval, h1, h0, ↓reduceIte, mul_zero]
  · by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun q : F1PhasePt => ‖q.1 0 * q.2 0‖) K :=
        (continuous_norm.comp (((continuous_apply (0 : Fin 3)).comp continuous_fst).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd))).continuousOn
      obtain ⟨q0, _, hmax⟩ := hK.exists_isMaxOn hKne hcont
      refine ⟨max 1 ‖q0.1 0 * q0.2 0‖, 1, le_trans zero_le_one (le_max_left _ _), zero_lt_one,
        fun r q hq => ?_⟩
      rcases r with _ | _ | r
      · simp only [f1ToDrop, h3_opP0_eval, Nat.cast_zero, sub_zero, ↓reduceIte, pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one]
        exact le_trans (hmax hq) (le_max_right _ _)
      · simp only [f1ToDrop, h3_opP0_eval]
        have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
        simpa using le_trans hhalf (le_max_left (1 : ℝ) ‖q0.1 0 * q0.2 0‖)
      · have h1 : (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 1 := by omega
        have h0 : (1 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [f1ToDrop, h3_opP0_eval, h1, h0, ↓reduceIte, norm_zero]
        positivity
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ h => False.elim h⟩

private lemma h3_formToSym_analytic {V : Set H3ModQ} {rZ rTheta : ℝ} {d : ℤ} {f : H3ModForm}
    (hV : IsOpen V) (hf : h3ModIsAnalytic d (h3ConeDom V) f) :
    f1ZIsAnalytic d (h3Tube V rZ rTheta) (h3FormToSym d f) := by
  have hmap_cont : Continuous (fun pt : F1PhasePt => (h3BaseQ pt, pt.2 0)) := by
    refine Continuous.prodMk ?_ ((continuous_apply (0 : Fin 3)).comp continuous_snd)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst
  have hmap_ana : ∀ pt : F1PhasePt, AnalyticAt ℂ (fun w : F1PhasePt => (h3BaseQ w, w.2 0)) pt := by
    intro pt
    have h1 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 1) pt :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).analyticAt pt.1).comp analyticAt_fst
    have h2 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 2) pt :=
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).analyticAt pt.1).comp analyticAt_fst
    have hp0 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) pt :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).analyticAt pt.2).comp analyticAt_snd
    have hb : AnalyticAt ℂ h3BaseQ pt := by
      have heq : h3BaseQ = fun w : F1PhasePt =>
          (w.1 1) • Pi.single (0 : Fin 2) (1 : ℂ) + (w.1 2) • Pi.single (1 : Fin 2) (1 : ℂ) := by
        funext w; ext i; fin_cases i <;> simp [h3BaseQ]
      rw [heq]
      exact (h1.smul analyticAt_const).add (h2.smul analyticAt_const)
    exact hb.prod hp0
  refine ⟨fun k hk q _ => by
      have hnot : ¬ k ≤ d := not_le.mpr hk
      simp [h3FormToSym, f1OfDrop, hnot],
    h3_isOpen_tube hV, h3_isConic_tube V rZ rTheta, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · have hp : f1Piece (f1ToDrop d (h3FormToSym d f)) r =
        fun pt : F1PhasePt => h3ModPiece f r (h3BaseQ pt, pt.2 0) := by
      funext pt
      have hle : d - (r : ℤ) ≤ d := by omega
      have hnat : (d - (d - (r : ℤ))).toNat = r := by omega
      simp only [f1Piece, f1ToDrop, h3FormToSym, f1OfDrop, hle, ↓reduceIte, hnat, h3ModPiece,
        h3BaseQ]
    rw [hp]
    intro pt hpt
    exact ((hf.2.2.2.1 r).1 _ ⟨hpt.2.1, hpt.1⟩).comp (hmap_ana pt)
  · intro pt hpt c hc
    have hle : d - (r : ℤ) ≤ d := by omega
    have hnat : (d - (d - (r : ℤ))).toNat = r := by omega
    simp only [f1Piece, f1ToDrop, h3FormToSym, f1OfDrop, hle, hnat, ↓reduceIte, Pi.smul_apply,
      smul_eq_mul]
    exact (hf.2.2.2.1 r).2 (h3BaseQ pt, pt.2 0) ⟨hpt.2.1, hpt.1⟩ c hc
  · let K' : Set H3ModPt := (fun pt : F1PhasePt => (h3BaseQ pt, pt.2 0)) '' K
    have hK' : IsCompact K' := hK.image hmap_cont
    have hK'W : K' ⊆ h3ConeDom V := by
      rintro _ ⟨pt, hpt, rfl⟩
      have hpt' := hKU hpt
      exact ⟨hpt'.2.1, hpt'.1⟩
    obtain ⟨M, A, hM, hA, hG⟩ := hf.2.2.2.2 K' hK' hK'W
    refine ⟨M, A, hM, hA, fun r pt hpt => ?_⟩
    have hle : d - (r : ℤ) ≤ d := by omega
    have hnat : (d - (d - (r : ℤ))).toNat = r := by omega
    simp only [f1ToDrop, h3FormToSym, f1OfDrop, hle, hnat, ↓reduceIte]
    exact hG r (h3BaseQ pt, pt.2 0) ⟨pt, hpt, rfl⟩

private lemma h3_f1DY0_const (c : ℂ) : f1DY 0 (fun _ : F1PhasePt => c) = fun _ => 0 := by
  funext w; simp [f1DY]

private lemma h3_f1DP_const (i : Fin 3) (c : ℂ) : f1DP i (fun _ : F1PhasePt => c) = fun _ => 0 := by
  funext w; simp [f1DP]

private lemma h3_f1DY_coordP (i j : Fin 3) : f1DY i (fun w : F1PhasePt => w.2 j) = fun _ => 0 := by
  funext w
  have hfd : HasFDerivAt (fun z : F1PhasePt => z.2 j)
      ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) w :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
  simp [f1DY, hfd.fderiv]

private lemma h3_f1DP_coordP (i j : Fin 3) :
    f1DP i (fun w : F1PhasePt => w.2 j) = fun _ => if i = j then 1 else 0 := by
  funext w
  have hfd : HasFDerivAt (fun z : F1PhasePt => z.2 j)
      ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) w :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
  simp only [f1DP, hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Pi.single_eq_of_ne (Ne.symm hij)]; simp [hij]

private lemma h3_f1DY0_y0p0 :
    f1DY 0 (fun w : F1PhasePt => w.1 0 * w.2 0) = fun w => w.2 0 := by
  funext w
  have h1 : HasFDerivAt (fun z : F1PhasePt => z.1 0)
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) w :=
    ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : F1PhasePt => z.2 0)
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) w :=
    ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
  have hm := h1.mul h2
  change HasFDerivAt (fun z : F1PhasePt => z.1 0 * z.2 0) _ w at hm
  simp [f1DY, hm.fderiv]

private lemma h3_f1DP_y0p0 (i : Fin 3) (hi : i ≠ 0) :
    f1DP i (fun w : F1PhasePt => w.1 0 * w.2 0) = fun _ => 0 := by
  funext w
  have h1 : HasFDerivAt (fun z : F1PhasePt => z.1 0)
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) w :=
    ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : F1PhasePt => z.2 0)
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) w :=
    ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
  have hm := h1.mul h2
  change HasFDerivAt (fun z : F1PhasePt => z.1 0 * z.2 0) _ w at hm
  simp [f1DP, hm.fderiv, Pi.single_eq_of_ne hi.symm]

private lemma h3_iter_zero {α : Type*} (T : (α → ℂ) → (α → ℂ))
    (hT : T (fun _ => 0) = fun _ => 0) (n : ℕ) :
    T^[n] (fun _ => 0) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hT]

private lemma h3_symTaylorCoeff_opDq (i : Fin 2) (l h : ℕ) (β : Fin 2 → ℕ) (q : H3ModQ) :
    h3SymTaylorCoeff 1 (h3OpDq i) l h β q =
      if l = 0 ∧ h = 0 ∧ β = Pi.single i 1 then 1 else 0 := by
  have hzY : f1DY 0 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DY0_const 0
  have hzP1 : f1DP 1 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DP_const 1 0
  have hzP2 : f1DP 2 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DP_const 2 0
  simp only [h3SymTaylorCoeff]
  rcases l with _ | l
  · have hpc : f1ZPiece (h3OpDq i) (1 - (0 : ℕ)) = fun w : F1PhasePt => w.2 i.succ := by
      funext w; simp [f1ZPiece, h3OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
    rw [hpc]
    fin_cases i
    · dsimp
      -- i = 0, i.succ = 1
      rcases hβ1 : β 1 with _ | b1
      · rcases hβ0 : β 0 with _ | _ | b0
        · simp only [Function.iterate_zero_apply]
          by_cases h0 : h = 0
          · subst h0; simp; intro hpi; have := congrFun hpi 0; simp [hβ0] at this
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
            rw [Function.iterate_succ_apply, h3_f1DY_coordP, h3_iter_zero _ hzY]
            simp
        · rcases h with _ | h
          · have hpi : β = Pi.single (0 : Fin 2) 1 := by
              ext k; fin_cases k <;> simp [hβ0, hβ1]
            simp [hpi, h3_f1DP_coordP]
          · simp [Function.iterate_succ_apply, h3_f1DP_coordP, h3_f1DY0_const,
              h3_iter_zero _ hzY]
        · rw [Function.iterate_zero_apply, Function.iterate_succ_apply, h3_f1DP_coordP]
          simp only [↓reduceIte]
          rw [Function.iterate_succ_apply, h3_f1DP_const, h3_iter_zero _ hzP1,
            h3_iter_zero _ hzY]
          have hne : β ≠ Pi.single (0 : Fin 2) 1 := by
            intro hpi; have := congrFun hpi 0; simp [hβ0] at this
          simp [hne]
      · rw [Function.iterate_succ_apply, h3_f1DP_coordP]
        have hne1 : (2 : Fin 3) ≠ (1 : Fin 3) := by decide
        simp only [hne1, ↓reduceIte]
        rw [h3_iter_zero _ hzP2, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
        have hne : β ≠ Pi.single (0 : Fin 2) 1 := by
          intro hpi; have := congrFun hpi 1; simp [hβ1] at this
        simp [hne]
    · dsimp
      -- i = 1, i.succ = 2
      rcases hβ1 : β 1 with _ | _ | b1
      · rcases hβ0 : β 0 with _ | b0
        · by_cases h0 : h = 0
          · subst h0
            have hne : β ≠ Pi.single (1 : Fin 2) 1 := by
              intro hpi; have := congrFun hpi 1; simp [hβ1] at this
            simp [hne]
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
            rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
              Function.iterate_succ_apply, h3_f1DY_coordP, h3_iter_zero _ hzY]
            simp
        · rw [Function.iterate_zero_apply, Function.iterate_succ_apply, h3_f1DP_coordP]
          have hne1 : (1 : Fin 3) ≠ (2 : Fin 3) := by decide
          simp only [hne1, ↓reduceIte]
          rw [h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
          have hne : β ≠ Pi.single (1 : Fin 2) 1 := by
            intro hpi; have := congrFun hpi 1; simp [hβ1] at this
          simp [hne]
      · rcases hβ0 : β 0 with _ | b0
        · rcases h with _ | h
          · have hpi : β = Pi.single (1 : Fin 2) 1 := by
              ext k; fin_cases k <;> simp [hβ0, hβ1]
            simp [hpi, h3_f1DP_coordP]
          · simp [Function.iterate_succ_apply, h3_f1DP_coordP, h3_f1DY0_const,
              h3_iter_zero _ hzY]
        · rw [Function.iterate_one, h3_f1DP_coordP]
          simp only [↓reduceIte]
          rw [Function.iterate_succ_apply, h3_f1DP_const, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
          have hne : β ≠ Pi.single (1 : Fin 2) 1 := by
            intro hpi; have := congrFun hpi 0; simp [hβ0] at this
          simp [hne]
      · rw [Function.iterate_succ_apply, h3_f1DP_coordP]
        simp only [↓reduceIte]
        rw [Function.iterate_succ_apply, h3_f1DP_const,
          h3_iter_zero _ hzP2, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
        have hne : β ≠ Pi.single (1 : Fin 2) 1 := by
          intro hpi; have := congrFun hpi 1; simp [hβ1] at this
        simp [hne]
  · have hpc : f1ZPiece (h3OpDq i) (1 - ((l + 1 : ℕ) : ℤ)) = fun _ => 0 := by
      funext w
      have hle : (1 : ℤ) - ((l + 1 : ℕ) : ℤ) ≤ 1 := by omega
      have hne : (1 - (1 - ((l + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
      simp only [f1ZPiece, h3OpDq, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]
    rw [hpc, h3_iter_zero _ hzP2, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
    simp

private lemma h3_symTaylorCoeff_opP0 (l h : ℕ) (β : Fin 2 → ℕ) (q : H3ModQ) :
    h3SymTaylorCoeff 1 h3OpP0 l h β q =
      if l = 0 ∧ h = 1 ∧ β = 0 then 1
      else if l = 1 ∧ h = 0 ∧ β = 0 then (1 / 2 : ℂ)
      else 0 := by
  have hzY : f1DY 0 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DY0_const 0
  have hzP1 : f1DP 1 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DP_const 1 0
  have hzP2 : f1DP 2 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DP_const 2 0
  simp only [h3SymTaylorCoeff]
  rcases l with _ | _ | l
  · have hpc : f1ZPiece h3OpP0 (1 - (0 : ℕ)) = fun w : F1PhasePt => w.1 0 * w.2 0 := by
      funext w; simp [f1ZPiece, h3_opP0_eval]
    rw [hpc]
    rcases hβ1 : β 1 with _ | b1
    · rcases hβ0 : β 0 with _ | b0
      · have hβz : β = 0 := by ext k; fin_cases k <;> simp [hβ0, hβ1]
        rcases h with _ | _ | h
        · simp [hβz]
        · simp [hβz, h3_f1DY0_y0p0]
        · rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
            Function.iterate_succ_apply, h3_f1DY0_y0p0,
            Function.iterate_succ_apply, h3_f1DY_coordP, h3_iter_zero _ hzY]
          simp
      · rw [Function.iterate_zero_apply, Function.iterate_succ_apply,
          h3_f1DP_y0p0 1 (by decide), h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
        have hne : β ≠ 0 := by intro h0; have := congrFun h0 0; simp [hβ0] at this
        simp [hne]
    · rw [Function.iterate_succ_apply, h3_f1DP_y0p0 2 (by decide),
        h3_iter_zero _ hzP2, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
      have hne : β ≠ 0 := by intro h0; have := congrFun h0 1; simp [hβ1] at this
      simp [hne]
  · have hpc : f1ZPiece h3OpP0 (1 - (1 : ℕ)) = fun _ : F1PhasePt => (1 / 2 : ℂ) := by
      funext w; simp [f1ZPiece, h3_opP0_eval]
    rw [hpc]
    rcases hβ1 : β 1 with _ | b1
    · rcases hβ0 : β 0 with _ | b0
      · have hβz : β = 0 := by ext k; fin_cases k <;> simp [hβ0, hβ1]
        rcases h with _ | h
        · simp [hβz]
        · rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
            Function.iterate_succ_apply, h3_f1DY0_const, h3_iter_zero _ hzY]
          simp
      · rw [Function.iterate_zero_apply, Function.iterate_succ_apply, h3_f1DP_const,
          h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
        have hne : β ≠ 0 := by intro h0; have := congrFun h0 0; simp [hβ0] at this
        simp [hne]
    · rw [Function.iterate_succ_apply, h3_f1DP_const,
        h3_iter_zero _ hzP2, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
      have hne : β ≠ 0 := by intro h0; have := congrFun h0 1; simp [hβ1] at this
      simp [hne]
  · have hpc : f1ZPiece h3OpP0 (1 - ((l + 2 : ℕ) : ℤ)) = fun _ => 0 := by
      funext w
      have h1 : (1 : ℤ) - ((l + 2 : ℕ) : ℤ) ≠ 1 := by omega
      have h0 : (1 : ℤ) - ((l + 2 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [f1ZPiece, h3_opP0_eval, h1, h0, ↓reduceIte]
    rw [hpc, h3_iter_zero _ hzP2, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
    simp

private lemma h3_act_opDq_succ (i : Fin 2) (f : H3ModForm) (k : ℕ) (q : H3ModQ) (t : ℂ) :
    h3Act 1 (h3OpDq i) f (k + 1) q t = h3ModDq i (h3ModPiece f k) (q, t) := by
  simp only [h3Act, h3_symTaylorCoeff_opDq]
  have houter : ∀ r0 ∈ Finset.range (k + 2),
      ∑ l ∈ Finset.range (k + 2 - r0),
        ∑ h ∈ Finset.range (k + 2 - r0 - l),
          ∑ b0 ∈ Finset.range (k + 2 - r0 - l - h),
            (if l = 0 ∧ h = 0 ∧ (![b0, k + 1 - r0 - l - h - b0] : Fin 2 → ℕ) = Pi.single i 1
              then (1 : ℂ) else 0) *
              (h3WeylZ^[h] (fun qt =>
                qt.2 ^ ((1 : ℤ) - (l : ℤ) - ((b0 + (k + 1 - r0 - l - h - b0) : ℕ) : ℤ)) *
                  h3ModIterQ ![b0, k + 1 - r0 - l - h - b0] (h3ModPiece f r0) qt)) (q, t) =
      if r0 = k then h3ModDq i (h3ModPiece f k) (q, t) else 0 := by
    intro r0 hr0
    have hr0le : r0 ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
    by_cases hr0k : r0 = k
    · subst r0
      have hsub : k + 2 - k = 2 := by omega
      have hsub1 : k + 1 - k = 1 := by omega
      rw [hsub]
      simp only [hsub1, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      fin_cases i
      · have hpi10 : (![1, 0] : Fin 2 → ℕ) = Pi.single (0 : Fin 2) 1 := by
          ext j; fin_cases j <;> simp
        have hpi01 : (![0, 1] : Fin 2 → ℕ) ≠ Pi.single (0 : Fin 2) 1 := by
          intro h; have := congrFun h 0; simp at this
        simp [hpi10, hpi01, h3ModIterQ]
      · have hpi01 : (![0, 1] : Fin 2 → ℕ) = Pi.single (1 : Fin 2) 1 := by
          ext j; fin_cases j <;> simp
        have hpi10 : (![1, 0] : Fin 2 → ℕ) ≠ Pi.single (1 : Fin 2) 1 := by
          intro h; have := congrFun h 1; simp at this
        simp [hpi01, hpi10, h3ModIterQ]
    · simp only [hr0k, ↓reduceIte]
      apply Finset.sum_eq_zero; intro l hl
      apply Finset.sum_eq_zero; intro h hh
      apply Finset.sum_eq_zero; intro b0 hb0
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl, hpi⟩
        have hb0le : b0 ≤ k + 1 - r0 := by
          simp only [Finset.mem_range] at hb0; omega
        have hsum_pi : b0 + (k + 1 - r0 - 0 - 0 - b0) = 1 := by
          have h0 := congrFun hpi 0
          have h1 := congrFun hpi 1
          fin_cases i <;> (simp at h0 h1; omega)
        omega
      · simp
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
  have hkmem : k ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
  simp [hkmem]

private lemma h3_act_opDq_zero (i : Fin 2) (f : H3ModForm) (q : H3ModQ) (t : ℂ) :
    h3Act 1 (h3OpDq i) f 0 q t = 0 := by
  simp only [h3Act, h3_symTaylorCoeff_opDq, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero]
  have hne : (![0, 0] : Fin 2 → ℕ) ≠ Pi.single i 1 := by
    intro h; have := congrFun h i; fin_cases i <;> simp at this
  simp [hne]

private lemma h3_act_opP0_zero (f : H3ModForm) (q : H3ModQ) (t : ℂ) :
    h3Act 1 h3OpP0 f 0 q t = 0 := by
  simp [h3Act, h3_symTaylorCoeff_opP0]

private lemma h3_act_opP0_succ (f : H3ModForm) (k : ℕ) (q : H3ModQ) (t : ℂ) (ht : t ≠ 0)
    (hf : DifferentiableAt ℂ (h3ModPiece f k) (q, t)) :
    h3Act 1 h3OpP0 f (k + 1) q t = -t * h3ModDt (h3ModPiece f k) (q, t) := by
  simp only [h3Act, h3_symTaylorCoeff_opP0]
  have houter : ∀ r0 ∈ Finset.range (k + 2),
      ∑ l ∈ Finset.range (k + 2 - r0),
        ∑ h ∈ Finset.range (k + 2 - r0 - l),
          ∑ b0 ∈ Finset.range (k + 2 - r0 - l - h),
            (if l = 0 ∧ h = 1 ∧ (![b0, k + 1 - r0 - l - h - b0] : Fin 2 → ℕ) = 0 then (1 : ℂ)
              else if l = 1 ∧ h = 0 ∧ (![b0, k + 1 - r0 - l - h - b0] : Fin 2 → ℕ) = 0 then 1 / 2
              else 0) *
              (h3WeylZ^[h] (fun qt =>
                qt.2 ^ ((1 : ℤ) - (l : ℤ) - ((b0 + (k + 1 - r0 - l - h - b0) : ℕ) : ℤ)) *
                  h3ModIterQ ![b0, k + 1 - r0 - l - h - b0] (h3ModPiece f r0) qt)) (q, t) =
      if r0 = k then
        h3WeylZ (fun qt => qt.2 * h3ModPiece f k qt) (q, t) + (1 / 2 : ℂ) * f k q t
      else 0 := by
    intro r0 hr0
    have hr0le : r0 ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
    by_cases hr0k : r0 = k
    · subst r0
      have hsub : k + 2 - k = 2 := by omega
      have hsub1 : k + 1 - k = 1 := by omega
      rw [hsub]
      simp only [hsub1, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h00 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext j; fin_cases j <;> rfl
      have h10 : (![1, 0] : Fin 2 → ℕ) ≠ 0 := by intro h; have := congrFun h 0; simp at this
      have h01 : (![0, 1] : Fin 2 → ℕ) ≠ 0 := by intro h; have := congrFun h 1; simp at this
      simp [h00, h10, h01, h3ModIterQ, h3ModPiece]
    · simp only [hr0k, ↓reduceIte]
      apply Finset.sum_eq_zero; intro l hl
      apply Finset.sum_eq_zero; intro h hh
      apply Finset.sum_eq_zero; intro b0 hb0
      split_ifs with h1 h2
      · rcases h1 with ⟨rfl, rfl, hbz⟩
        have hb0le : b0 ≤ k + 1 - r0 - 0 - 1 := by
          simp only [Finset.mem_range] at hb0; omega
        have hh1 : 1 ≤ k + 1 - r0 := by
          simp only [Finset.mem_range] at hh; omega
        have hb0_0 := congrFun hbz 0
        have hb1_0 := congrFun hbz 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hb0_0 hb1_0
        omega
      · rcases h2 with ⟨rfl, rfl, hbz⟩
        have hb0le : b0 ≤ k + 1 - r0 - 1 - 0 := by
          simp only [Finset.mem_range] at hb0; omega
        have hl1 : 1 ≤ k + 1 - r0 := by
          simp only [Finset.mem_range] at hl; omega
        have hb0_0 := congrFun hbz 0
        have hb1_0 := congrFun hbz 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hb0_0 hb1_0
        omega
      · simp
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
  have hkmem : k ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
  simp only [hkmem, ↓reduceIte, h3WeylZ, h3ModDt]
  have h1 : HasFDerivAt (fun qt : H3ModPt => qt.2) (ContinuousLinearMap.snd ℂ H3ModQ ℂ) (q, t) :=
    hasFDerivAt_snd
  have hmul_fd := h1.mul hf.hasFDerivAt
  change HasFDerivAt (fun qt : H3ModPt => qt.2 * h3ModPiece f k qt) _ (q, t) at hmul_fd
  rw [hmul_fd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, h3ModPiece]
  field_simp [ht]
  ring

private lemma h3_act_smul_right (m : ℤ) (P : F1ZSym) (c : ℂ) (f : H3ModForm)
    (r : ℕ) (q : H3ModQ) (t : ℂ) :
    h3Act m P (h3ModSmul c f) r q t = c * h3Act m P f r q t := by
  have hDq_smul : ∀ (i : Fin 2) (g : H3ModPt → ℂ),
      h3ModDq i (fun x => c * g x) = fun x => c * h3ModDq i g x := by
    intro i g; funext x; simp only [h3ModDq]
    have hfun : (fun z : H3ModPt => c * g z) = c • g := rfl
    by_cases hd : DifferentiableAt ℂ g x
    · rw [hfun, (hd.hasFDerivAt.const_smul c).fderiv]; simp
    · by_cases hc0 : c = 0
      · subst hc0; simp
      · have hnd : ¬ DifferentiableAt ℂ (c • g) x := by
          intro hcs; apply hd
          have heq : g = c⁻¹ • (c • g) := by funext z; simp [hc0]
          rw [heq]; exact hcs.const_smul c⁻¹
        rw [hfun, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
        simp
  have hDt_smul : ∀ (g : H3ModPt → ℂ),
      h3ModDt (fun x => c * g x) = fun x => c * h3ModDt g x := by
    intro g; funext x; simp only [h3ModDt]
    have hfun : (fun z : H3ModPt => c * g z) = c • g := rfl
    by_cases hd : DifferentiableAt ℂ g x
    · rw [hfun, (hd.hasFDerivAt.const_smul c).fderiv]; simp
    · by_cases hc0 : c = 0
      · subst hc0; simp
      · have hnd : ¬ DifferentiableAt ℂ (c • g) x := by
          intro hcs; apply hd
          have heq : g = c⁻¹ • (c • g) := by funext z; simp [hc0]
          rw [heq]; exact hcs.const_smul c⁻¹
        rw [hfun, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
        simp
  have hIterQ_smul : ∀ (β : Fin 2 → ℕ) (g : H3ModPt → ℂ),
      h3ModIterQ β (fun x => c * g x) = fun x => c * h3ModIterQ β g x := by
    intro β g
    have hstep : ∀ (i : Fin 2) (n : ℕ) (h : H3ModPt → ℂ),
        (h3ModDq i)^[n] (fun x => c * h x) = fun x => c * (h3ModDq i)^[n] h x := by
      intro i n; induction n with
      | zero => intro h; rfl
      | succ n ih =>
        intro h; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih h, hDq_smul]
    simp only [h3ModIterQ, hstep]
  have hWeylZ_smul : ∀ (h : ℕ) (g : H3ModPt → ℂ),
      h3WeylZ^[h] (fun x => c * g x) = fun x => c * h3WeylZ^[h] g x := by
    intro h; induction h with
    | zero => intro g; rfl
    | succ h ih =>
      intro g
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih g]
      funext x; simp only [h3WeylZ, hDt_smul]; ring
  simp only [h3Act, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  have hpc : h3ModPiece (h3ModSmul c f) r0 = fun x => c * h3ModPiece f r0 x := rfl
  rw [hpc, hIterQ_smul]
  have hmul : (fun qt : H3ModPt =>
      qt.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        (c * h3ModIterQ ![b0, r - r0 - l - h - b0] (h3ModPiece f r0) qt)) =
      fun qt : H3ModPt =>
        c * (qt.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          h3ModIterQ ![b0, r - r0 - l - h - b0] (h3ModPiece f r0) qt) := by
    funext qt; ring
  rw [hmul, hWeylZ_smul]; ring

private lemma h3_act_zero_firstUnit {U : Set F1PhasePt} {V : Set H3ModQ} {rZ rTheta : ℝ}
    {C : F1ZSym} (hU : U = h3Tube V rZ rTheta) (hrZ : 0 < rZ) (hrT : 0 < rTheta)
    (hC : f1FirstUnitClass U C) (f : H3ModForm) {qt : H3ModPt} (hqt : qt ∈ h3ConeDom V) :
    h3Act 0 C f 0 qt.1 qt.2 = f 0 qt.1 qt.2 := by
  simp only [h3Act, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    h3SymTaylorCoeff, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero_apply, f1ZPiece,
    Nat.cast_zero, sub_zero, zpow_zero, h3ModIterQ, h3ModPiece]
  have hmem : ((![0, qt.1 0, qt.1 1], ![1, 0, 0]) : F1PhasePt) ∈ U := by
    rw [hU]
    refine ⟨one_ne_zero, ?_, ?_, ?_, ?_⟩
    · have : h3BaseQ (![0, qt.1 0, qt.1 1], ![1, 0, 0]) = qt.1 := by
        ext i; fin_cases i <;> simp [h3BaseQ]
      rw [this]; exact hqt.1
    · simpa using hrZ
    · simpa using hrT
    · simpa using hrT
  rw [hC.2 _ hmem, one_mul]

private lemma h3_act_formToSym_gen {V : Set H3ModQ} {d : ℤ} {f : H3ModForm}
    (hf : h3ModIsAnalytic d (h3ConeDom V) f) :
    h3ModEqOn (h3ConeDom V) (h3Act d (h3FormToSym d f) h3ModGen) f := by
  have hzY : f1DY 0 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DY0_const 0
  have hzP1 : f1DP 1 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DP_const 1 0
  have hzP2 : f1DP 2 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DP_const 2 0
  have hindY0 : ∀ (g : F1PhasePt → ℂ),
      (∀ w : F1PhasePt, ∀ s : ℂ, g (w.1 + s • Pi.single 0 1, w.2) = g w) →
      f1DY 0 g = fun _ => 0 := h3_f1DY_eq_zero_of_indep 0
  have hindP : ∀ (j : Fin 3) (g : F1PhasePt → ℂ),
      (∀ w : F1PhasePt, ∀ s : ℂ, g (w.1, w.2 + s • Pi.single j 1) = g w) →
      f1DP j g = fun _ => 0 := h3_f1DP_eq_zero_of_indep
  have hcoeff : ∀ (l h : ℕ) (β : Fin 2 → ℕ) (q : H3ModQ),
      h3SymTaylorCoeff d (h3FormToSym d f) l h β q =
        if h = 0 ∧ β = 0 then f l q 1 else 0 := by
    intro l h β q
    have hpc : f1ZPiece (h3FormToSym d f) (d - (l : ℤ)) =
        fun w : F1PhasePt => f l ![w.1 1, w.1 2] (w.2 0) := by
      funext w
      have hle : d - (l : ℤ) ≤ d := by omega
      have hnat : (d - (d - (l : ℤ))).toNat = l := by omega
      simp [f1ZPiece, h3FormToSym, f1OfDrop, hle]
    simp only [h3SymTaylorCoeff, hpc]
    rcases hβ1 : β 1 with _ | b1
    · rcases hβ0 : β 0 with _ | b0
      · have hβz : β = 0 := by ext k; fin_cases k <;> simp [hβ0, hβ1]
        rcases h with _ | h
        · have hq_eq : (![q 0, q 1] : H3ModQ) = q := by ext j; fin_cases j <;> rfl
          simp [hβz, hq_eq]
        · rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
            Function.iterate_succ_apply,
            hindY0 _ (fun w s => by simp), h3_iter_zero _ hzY]
          simp
      · rw [Function.iterate_zero_apply, Function.iterate_succ_apply,
          hindP 1 _ (fun w s => by simp), h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
        have hne : β ≠ 0 := by intro h0; have := congrFun h0 0; simp [hβ0] at this
        simp [hne]
    · rw [Function.iterate_succ_apply, hindP 2 _ (fun w s => by simp),
        h3_iter_zero _ hzP2, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
      have hne : β ≠ 0 := by intro h0; have := congrFun h0 1; simp [hβ1] at this
      simp [hne]
  intro r qt hqt
  simp only [h3Act, hcoeff]
  have houter : ∀ r0 ∈ Finset.range (r + 1),
      ∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            (if h = 0 ∧ (![b0, r - r0 - l - h - b0] : Fin 2 → ℕ) = 0 then f l qt.1 1 else 0) *
              (h3WeylZ^[h] (fun x =>
                x.2 ^ (d - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                  h3ModIterQ ![b0, r - r0 - l - h - b0] (h3ModPiece h3ModGen r0) x)) qt =
      if r0 = 0 then f r qt.1 1 * qt.2 ^ (d - (r : ℤ)) else 0 := by
    intro r0 hr0
    rcases r0 with _ | r0
    · simp only [Nat.sub_zero, ↓reduceIte]
      have hinner : ∀ l ∈ Finset.range (r + 1),
          ∑ h ∈ Finset.range (r + 1 - l),
            ∑ b0 ∈ Finset.range (r + 1 - l - h),
              (if h = 0 ∧ (![b0, r - l - h - b0] : Fin 2 → ℕ) = 0 then f l qt.1 1 else 0) *
                (h3WeylZ^[h] (fun x =>
                  x.2 ^ (d - (l : ℤ) - ((b0 + (r - l - h - b0) : ℕ) : ℤ)) *
                    h3ModIterQ ![b0, r - l - h - b0] (h3ModPiece h3ModGen 0) x)) qt =
          if l = r then f r qt.1 1 * qt.2 ^ (d - (r : ℤ)) else 0 := by
        intro l hl
        have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        by_cases heq : l = r
        · subst l
          have hsub : r + 1 - r = 1 := by omega
          rw [hsub]
          simp [h3ModIterQ, h3ModPiece, h3ModGen]
        · simp only [heq, ↓reduceIte]
          apply Finset.sum_eq_zero; intro h hh
          apply Finset.sum_eq_zero; intro b0 hb0
          split_ifs with hc
          · rcases hc with ⟨rfl, hbz⟩
            have h0 := congrFun hbz 0; have h1 := congrFun hbz 1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
            omega
          · simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      apply Finset.sum_eq_zero; intro l _
      apply Finset.sum_eq_zero; intro h _
      apply Finset.sum_eq_zero; intro b0 _
      split_ifs with hc
      · rcases hc with ⟨rfl, hbz⟩
        have hb0 := congrFun hbz 0
        have hb1 := congrFun hbz 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hb0 hb1
        subst hb0
        simp only [Nat.sub_zero] at hb1
        simp [h3ModIterQ, hb1, h3ModPiece, h3ModGen]
      · simp
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
  have hhom := (hf.2.2.2.1 r).2 (qt.1, 1) ⟨hqt.1, one_ne_zero⟩ qt.2 hqt.2
  simp only [h3ModPiece, mul_one] at hhom
  rw [hhom]; ring

private lemma h3_act_formToSym_congr {V : Set H3ModQ} {d : ℤ} {f : H3ModForm}
    {g1 g2 : H3ModForm} (hg : h3ModEqOn (h3ConeDom V) g1 g2) :
    h3ModEqOn (h3ConeDom V) (h3Act d (h3FormToSym d f) g1) (h3Act d (h3FormToSym d f) g2) := by
  have hzY : f1DY 0 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DY0_const 0
  have hzP1 : f1DP 1 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DP_const 1 0
  have hzP2 : f1DP 2 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := h3_f1DP_const 2 0
  have hindY0 : ∀ (g : F1PhasePt → ℂ),
      (∀ w : F1PhasePt, ∀ s : ℂ, g (w.1 + s • Pi.single 0 1, w.2) = g w) →
      f1DY 0 g = fun _ => 0 := h3_f1DY_eq_zero_of_indep 0
  have hindP : ∀ (j : Fin 3) (g : F1PhasePt → ℂ),
      (∀ w : F1PhasePt, ∀ s : ℂ, g (w.1, w.2 + s • Pi.single j 1) = g w) →
      f1DP j g = fun _ => 0 := h3_f1DP_eq_zero_of_indep
  have hcoeff : ∀ (l h : ℕ) (β : Fin 2 → ℕ) (q : H3ModQ),
      h3SymTaylorCoeff d (h3FormToSym d f) l h β q =
        if h = 0 ∧ β = 0 then f l q 1 else 0 := by
    intro l h β q
    have hpc : f1ZPiece (h3FormToSym d f) (d - (l : ℤ)) =
        fun w : F1PhasePt => f l ![w.1 1, w.1 2] (w.2 0) := by
      funext w
      have hle : d - (l : ℤ) ≤ d := by omega
      have hnat : (d - (d - (l : ℤ))).toNat = l := by omega
      simp [f1ZPiece, h3FormToSym, f1OfDrop, hle]
    simp only [h3SymTaylorCoeff, hpc]
    rcases hβ1 : β 1 with _ | b1
    · rcases hβ0 : β 0 with _ | b0
      · have hβz : β = 0 := by ext k; fin_cases k <;> simp [hβ0, hβ1]
        rcases h with _ | h
        · have hq_eq : (![q 0, q 1] : H3ModQ) = q := by ext j; fin_cases j <;> rfl
          simp [hβz, hq_eq]
        · rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
            Function.iterate_succ_apply,
            hindY0 _ (fun w s => by simp), h3_iter_zero _ hzY]
          simp
      · rw [Function.iterate_zero_apply, Function.iterate_succ_apply,
          hindP 1 _ (fun w s => by simp), h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
        have hne : β ≠ 0 := by intro h0; have := congrFun h0 0; simp [hβ0] at this
        simp [hne]
    · rw [Function.iterate_succ_apply, hindP 2 _ (fun w s => by simp),
        h3_iter_zero _ hzP2, h3_iter_zero _ hzP1, h3_iter_zero _ hzY]
      have hne : β ≠ 0 := by intro h0; have := congrFun h0 1; simp [hβ1] at this
      simp [hne]
  intro r qt hqt
  simp only [h3Act, hcoeff]
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  split_ifs with hc
  · rcases hc with ⟨rfl, hbz⟩
    simp only [Function.iterate_zero_apply, hbz, h3ModIterQ, Pi.zero_apply, h3ModPiece]
    rw [hg r0 qt hqt]
  · simp only [zero_mul]

private lemma h3_schur_lemma_core
    (V_0 V_3 : Set H3ModQ) (T : H3ModForm → H3ModForm)
    (hOV0 : IsOpen V_0) (hConn : IsPreconnected V_0) (hNE : V_0.Nonempty)
    (hOV3 : IsOpen V_3) (hSub : V_0 ⊆ V_3)
    (hCong : ∀ f g, h3ModEqOn (h3ConeDom V_3) f g → h3ModEqOn (h3ConeDom V_0) (T f) (T g))
    (hT0 : h3ModEqOn (h3ConeDom V_0) (T (h3ModSmul 0 h3ModGen)) (h3ModSmul 0 (T h3ModGen)))
    (hgAna : h3ModIsAnalytic 0 (h3ConeDom V_0) (T h3ModGen))
    (hCommP0 : h3ModEqOn (h3ConeDom V_0) (T (h3Act 1 h3OpP0 h3ModGen))
      (h3Act 1 h3OpP0 (T h3ModGen)))
    (hCommDq : (∀ k : ℕ, 1 ≤ k → ∀ qt ∈ h3ConeDom V_0, T h3ModGen k qt.1 qt.2 = 0) →
      ∀ i : Fin 2, h3ModEqOn (h3ConeDom V_0) (T (h3Act 1 (h3OpDq i) h3ModGen))
        (h3Act 1 (h3OpDq i) (T h3ModGen)))
    (hCommForm : ∀ c : ℂ, h3ModEqOn (h3ConeDom V_0) (T h3ModGen) (h3ModSmul c h3ModGen) →
      ∀ d f, h3ModIsAnalytic d (h3ConeDom V_3) f →
        h3ModEqOn (h3ConeDom V_0) (T (h3Act d (h3FormToSym d f) h3ModGen))
          (h3Act d (h3FormToSym d f) (T h3ModGen))) :
    ∃! c : ℂ, ∀ d f, h3ModIsAnalytic d (h3ConeDom V_3) f →
      h3ModEqOn (h3ConeDom V_0) (T f) (h3ModSmul c f) := by
  have hgen3 : h3ModIsAnalytic 0 (h3ConeDom V_3) h3ModGen := h3_modGen_analytic hOV3
  -- Step 1: P_0 annihilates h3ModGen ⇒ (k : ℂ) * (T h3ModGen) k = 0 ⇒ (T h3ModGen) k = 0 for k ≥ 1.
  have hP0_gen : h3ModEqOn (h3ConeDom V_3) (h3Act 1 h3OpP0 h3ModGen) (h3ModSmul 0 h3ModGen) := by
    intro r qt hqt
    rcases r with _ | k
    · rw [h3_act_opP0_zero]; simp [h3ModSmul]
    · have hdiff : DifferentiableAt ℂ (h3ModPiece h3ModGen k) qt :=
        ((hgen3.2.2.2.1 k).1 qt hqt).differentiableAt
      rw [h3_act_opP0_succ h3ModGen k qt.1 qt.2 hqt.2 hdiff]
      have hconst : h3ModPiece h3ModGen k = fun _ => if k = 0 then 1 else 0 := rfl
      simp [h3ModDt, hconst, h3ModSmul]
  have hP0_Tg : h3ModEqOn (h3ConeDom V_0) (h3Act 1 h3OpP0 (T h3ModGen)) (h3ModSmul 0 (T h3ModGen)) := by
    intro r qt hqt
    rw [← hCommP0 r qt hqt, hCong _ _ hP0_gen r qt hqt, hT0 r qt hqt]
  have hTg_hi : ∀ k : ℕ, 1 ≤ k → ∀ qt ∈ h3ConeDom V_0, T h3ModGen k qt.1 qt.2 = 0 := by
    intro k hk qt hqt
    have hdiff : DifferentiableAt ℂ (h3ModPiece (T h3ModGen) k) qt :=
      ((hgAna.2.2.2.1 k).1 qt hqt).differentiableAt
    have h0 := hP0_Tg (k + 1) qt hqt
    rw [h3_act_opP0_succ (T h3ModGen) k qt.1 qt.2 hqt.2 hdiff] at h0
    simp only [h3ModSmul, zero_mul] at h0
    -- Euler homogeneity: t * ∂_t(g_k)(q, t) = -k * g_k(q, t)
    have heuler : qt.2 * h3ModDt (h3ModPiece (T h3ModGen) k) qt =
        -(k : ℂ) * T h3ModGen k qt.1 qt.2 := by
      have hline : HasDerivAt (fun c : ℂ => (qt.1, c * qt.2)) (0, qt.2) 1 := by
        have h1 : HasDerivAt (fun _ : ℂ => qt.1) 0 1 := hasDerivAt_const 1 qt.1
        have h2 : HasDerivAt (fun c : ℂ => c * qt.2) qt.2 1 := by
          simpa using (hasDerivAt_id (1 : ℂ)).mul_const qt.2
        exact h1.prodMk h2
      have hcomp : HasDerivAt (fun c : ℂ => h3ModPiece (T h3ModGen) k (qt.1, c * qt.2))
          (fderiv ℂ (h3ModPiece (T h3ModGen) k) qt (0, qt.2)) 1 := by
        have hpt : (qt.1, (1 : ℂ) * qt.2) = qt := by ext <;> simp
        have hdiff' : HasFDerivAt (h3ModPiece (T h3ModGen) k)
            (fderiv ℂ (h3ModPiece (T h3ModGen) k) qt) (qt.1, (1 : ℂ) * qt.2) := by
          rw [hpt]; exact hdiff.hasFDerivAt
        exact hdiff'.comp_hasDerivAt (1 : ℂ) hline
      have hsmul_fd : fderiv ℂ (h3ModPiece (T h3ModGen) k) qt (0, qt.2) =
          qt.2 * h3ModDt (h3ModPiece (T h3ModGen) k) qt := by
        have hvec : ((0 : H3ModQ), qt.2) = qt.2 • ((0 : H3ModQ), (1 : ℂ)) := by
          ext <;> simp
        rw [hvec, map_smul]; simp [h3ModDt]
      have hpow :=
        (hasDerivAt_zpow ((0 : ℤ) - (k : ℤ)) (1 : ℂ) (Or.inl one_ne_zero)).mul_const
          (T h3ModGen k qt.1 qt.2)
      have hev : (fun c : ℂ => h3ModPiece (T h3ModGen) k (qt.1, c * qt.2)) =ᶠ[𝓝 (1 : ℂ)]
          (fun c : ℂ => c ^ ((0 : ℤ) - (k : ℤ)) * T h3ModGen k qt.1 qt.2) := by
        refine Filter.Eventually.mono (isOpen_ne.mem_nhds one_ne_zero) fun c hc => ?_
        exact (hgAna.2.2.2.1 k).2 qt hqt c hc
      have heq := (hcomp.congr_of_eventuallyEq hev.symm).unique hpow
      rw [hsmul_fd] at heq
      simpa using heq
    have hk_mul : (k : ℂ) * T h3ModGen k qt.1 qt.2 = 0 := by
      linear_combination h0 + heuler
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hk_mul).resolve_left hk_ne
  -- Step 2: D_{q^i} annihilates h3ModGen ⇒ ∂_{q^i}(T h3ModGen 0) = 0 on connected V_0 ⇒ constant c.
  have hDq_gen : ∀ i : Fin 2,
      h3ModEqOn (h3ConeDom V_3) (h3Act 1 (h3OpDq i) h3ModGen) (h3ModSmul 0 h3ModGen) := by
    intro i r qt hqt
    rcases r with _ | k
    · rw [h3_act_opDq_zero]; simp [h3ModSmul]
    · rw [h3_act_opDq_succ]
      have hconst : h3ModPiece h3ModGen k = fun _ => if k = 0 then 1 else 0 := rfl
      simp [h3ModDq, hconst, h3ModSmul]
  have hDq_Tg0 : ∀ (i : Fin 2) (q : H3ModQ), q ∈ V_0 →
      h3ModDq i (h3ModPiece (T h3ModGen) 0) (q, 1) = 0 := by
    intro i q hq
    have h0 := hCommDq hTg_hi i 1 (q, 1) ⟨hq, one_ne_zero⟩
    rw [hCong _ _ (hDq_gen i) 1 (q, 1) ⟨hq, one_ne_zero⟩, hT0 1 (q, 1) ⟨hq, one_ne_zero⟩,
      h3_act_opDq_succ] at h0
    simpa [h3ModSmul] using h0.symm
  let f0 : H3ModQ → ℂ := fun q => T h3ModGen 0 q 1
  have hf0_fd0 : ∀ q ∈ V_0, fderiv ℂ f0 q = 0 := by
    intro q hq
    have hdiff_qt : DifferentiableAt ℂ (h3ModPiece (T h3ModGen) 0) (q, 1) :=
      ((hgAna.2.2.2.1 0).1 (q, 1) ⟨hq, one_ne_zero⟩).differentiableAt
    have hsec : HasFDerivAt (fun x : H3ModQ => (x, (1 : ℂ)))
        (ContinuousLinearMap.inl ℂ H3ModQ ℂ) q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const (1 : ℂ) q)
    have hcomp := hdiff_qt.hasFDerivAt.comp q hsec
    change HasFDerivAt f0 _ q at hcomp
    ext v
    have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : ℂ) + v 1 • Pi.single (1 : Fin 2) (1 : ℂ) := by
      ext j; fin_cases j <;> simp
    rw [hv, map_add, map_smul, map_smul, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, zero_apply]
    have h0 := hDq_Tg0 0 q hq
    have h1 := hDq_Tg0 1 q hq
    simp only [h3ModDq] at h0 h1
    rw [h0, h1]; simp
  obtain ⟨q0, hq0⟩ := hNE
  let c : ℂ := f0 q0
  have hf0_const : ∀ q ∈ V_0, f0 q = c := by
    -- Open preconnected subset of a normed space with fderiv = 0 is constant.
    let S1 : Set H3ModQ := {q ∈ V_0 | f0 q = c}
    let S2 : Set H3ModQ := {q ∈ V_0 | f0 q ≠ c}
    have hopen_loc : ∀ a ∈ V_0, ∃ r > 0, Metric.ball a r ⊆ V_0 ∧
        ∀ x ∈ Metric.ball a r, f0 x = f0 a := by
      intro a ha
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOV0 a ha
      refine ⟨r, hr, hball, fun x hx => ?_⟩
      have hdiff_ball : ∀ y ∈ Metric.ball a r, DifferentiableAt ℂ f0 y := fun y hy => by
        have hdiff_qt : DifferentiableAt ℂ (h3ModPiece (T h3ModGen) 0) (y, 1) :=
          ((hgAna.2.2.2.1 0).1 (y, 1) ⟨hball hy, one_ne_zero⟩).differentiableAt
        exact DifferentiableAt.comp (g := h3ModPiece (T h3ModGen) 0)
          (f := fun z : H3ModQ => (z, (1 : ℂ))) y hdiff_qt
          ((differentiableAt_id (𝕜 := ℂ) (x := y)).prodMk (differentiableAt_const (1 : ℂ)))
      have hfd_zero : ∀ y ∈ Metric.ball a r, fderivWithin ℝ f0 (Metric.ball a r) y = 0 := by
        intro y hy
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
        have h1 : HasFDerivAt f0 (fderiv ℂ f0 y) y := (hdiff_ball y hy).hasFDerivAt
        have h2 : HasFDerivAt f0 ((fderiv ℂ f0 y).restrictScalars ℝ) y := h1.restrictScalars ℝ
        rw [h2.fderiv, hf0_fd0 y (hball hy)]
        ext; simp
      exact (convex_ball a r).is_const_of_fderivWithin_eq_zero
        (fun y hy => (hdiff_ball y hy).restrictScalars ℝ |>.differentiableWithinAt)
        hfd_zero hx (Metric.mem_ball_self hr)
    have hS1_open : IsOpen S1 := by
      rw [Metric.isOpen_iff]
      intro a ⟨haV, haEq⟩
      obtain ⟨r, hr, hball, hconst⟩ := hopen_loc a haV
      exact ⟨r, hr, fun x hx => ⟨hball hx, (hconst x hx).trans haEq⟩⟩
    have hS2_open : IsOpen S2 := by
      rw [Metric.isOpen_iff]
      intro a ⟨haV, haNe⟩
      obtain ⟨r, hr, hball, hconst⟩ := hopen_loc a haV
      exact ⟨r, hr, fun x hx => ⟨hball hx, by rw [hconst x hx]; exact haNe⟩⟩
    intro q hq
    by_contra hne
    have hsub : V_0 ⊆ S1 ∪ S2 := fun x hx => by
      by_cases h : f0 x = c
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    obtain ⟨x, _, hx1, hx2⟩ := hConn S1 S2 hS1_open hS2_open hsub ⟨q0, hq0, hq0, rfl⟩ ⟨q, hq, hq, hne⟩
    exact hx2.2 hx1.2
  have hTg_eq : h3ModEqOn (h3ConeDom V_0) (T h3ModGen) (h3ModSmul c h3ModGen) := by
    intro r qt hqt
    rcases r with _ | k
    · have hhom := (hgAna.2.2.2.1 0).2 (qt.1, 1) ⟨hqt.1, one_ne_zero⟩ qt.2 hqt.2
      simp only [h3ModPiece, mul_one, Nat.cast_zero, sub_zero, zpow_zero, one_mul] at hhom
      rw [hhom]
      change f0 qt.1 = _
      rw [hf0_const qt.1 hqt.1]
      simp [h3ModSmul, h3ModGen]
    · rw [hTg_hi (k + 1) (Nat.succ_pos k) qt hqt]
      simp [h3ModSmul, h3ModGen]
  -- Step 3: Extend to all analytic f via P_f = h3FormToSym d f.
  refine ⟨c, fun d f hf => ?_, fun c' hc' => ?_⟩
  · intro r qt hqt
    have h1 := hCong _ _ (h3_act_formToSym_gen hf) r qt hqt
    have h2 := hCommForm c hTg_eq d f hf r qt hqt
    have h3 := h3_act_formToSym_congr (d := d) (f := f) hTg_eq r qt hqt
    have h4 := h3_act_smul_right d (h3FormToSym d f) c h3ModGen r qt.1 qt.2
    have h5 := h3_act_formToSym_gen (h3_modIsAnalytic_mono hOV0 hSub hf) r qt hqt
    rw [← h1, h2, h3, h4, h5]; rfl
  · have h1 := hc' 0 h3ModGen hgen3 0 (q0, 1) ⟨hq0, one_ne_zero⟩
    simpa [c, f0, h3ModSmul, h3ModGen] using h1.symm

private lemma h3_schur_lemma :
    ∀ (V_0 V_3 : Set H3ModQ) (rZ rTheta : ℝ) (T : H3ModForm → H3ModForm),
      IsOpen V_0 → IsPreconnected V_0 → V_0.Nonempty → IsOpen V_3 → V_0 ⊆ V_3 →
      0 < rZ → 0 < rTheta →
      (∀ f g, h3ModEqOn (h3ConeDom V_3) f g → h3ModEqOn (h3ConeDom V_0) (T f) (T g)) →
      (∀ c f, h3ModEqOn (h3ConeDom V_0) (T (h3ModSmul c f)) (h3ModSmul c (T f))) →
      (∀ d f, h3ModIsAnalytic d (h3ConeDom V_3) f → h3ModIsAnalytic d (h3ConeDom V_0) (T f)) →
      (∀ m d P f, f1ZIsAnalytic m (h3Tube V_3 rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom V_3) f →
        h3ModEqOn (h3ConeDom V_0) (T (h3Act m P f)) (h3Act m P (T f))) →
      ∃! c : ℂ, ∀ d f, h3ModIsAnalytic d (h3ConeDom V_3) f →
        h3ModEqOn (h3ConeDom V_0) (T f) (h3ModSmul c f) := by
  intro V_0 V_3 rZ rTheta T hOV0 hConn hNE hOV3 hSub _ _ hCong hSmul hAna hComm
  have hgen3 : h3ModIsAnalytic 0 (h3ConeDom V_3) h3ModGen := h3_modGen_analytic hOV3
  exact h3_schur_lemma_core V_0 V_3 T hOV0 hConn hNE hOV3 hSub hCong (hSmul 0 h3ModGen)
    (hAna 0 h3ModGen hgen3)
    (hComm 1 0 h3OpP0 h3ModGen (h3_opP0_analytic hOV3) hgen3)
    (fun _ i => hComm 1 0 (h3OpDq i) h3ModGen (h3_opDq_analytic hOV3 i) hgen3)
    (fun _ _ d f hf => hComm d 0 (h3FormToSym d f) h3ModGen (h3_formToSym_analytic hOV3 hf) hgen3)

private lemma h3_iter_dir_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hOU : IsOpen U) (v : E) {g1 g2 : E → ℂ} (hEq : Set.EqOn g1 g2 U) (n : ℕ) :
    Set.EqOn ((fun g x => fderiv ℂ g x v)^[n] g1) ((fun g x => fderiv ℂ g x v)^[n] g2) U := by
  induction n with
  | zero => exact hEq
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : (fun g y => fderiv ℂ g y v)^[n] g1 =ᶠ[𝓝 x] (fun g y => fderiv ℂ g y v)^[n] g2 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hx, ih⟩
    exact congrArg (fun L : E →L[ℂ] ℂ => L v) hev.fderiv_eq

private lemma h3_act_congr_right {W : Set H3ModPt} (hOW : IsOpen W) (m : ℤ) (Q : F1ZSym)
    {g1 g2 : H3ModForm} (hg : h3ModEqOn W g1 g2) :
    h3ModEqOn W (h3Act m Q g1) (h3Act m Q g2) := by
  have hWeyl : ∀ (h : ℕ) {f1 f2 : H3ModPt → ℂ}, Set.EqOn f1 f2 W →
      Set.EqOn (h3WeylZ^[h] f1) (h3WeylZ^[h] f2) W := by
    intro h; induction h with
    | zero => intro f1 f2 hf; exact hf
    | succ h ih =>
      intro f1 f2 hf qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hdt := h3_iter_dir_congr hOW ((0 : H3ModQ), (1 : ℂ)) (ih hf) 1 hqt
      simp only [Function.iterate_one] at hdt
      simp only [h3WeylZ, h3ModDt]
      rw [hdt, ih hf hqt]
  intro r qt hqt
  simp only [h3Act]
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  congr 1
  refine hWeyl h (fun qt' hqt' => ?_) hqt
  congr 1
  have hr0 : Set.EqOn (h3ModPiece g1 r0) (h3ModPiece g2 r0) W := fun x hx => hg r0 x hx
  have h0 := h3_iter_dir_congr hOW (Pi.single (0 : Fin 2) (1 : ℂ), (0 : ℂ)) hr0 b0
  exact h3_iter_dir_congr hOW (Pi.single (1 : Fin 2) (1 : ℂ), (0 : ℂ)) h0
    (r - r0 - l - h - b0) hqt'

private lemma h3_modIsAnalytic_congr {d : ℤ} {W : Set H3ModPt} {f g : H3ModForm}
    (hf : h3ModIsAnalytic d W f) (heq : h3ModEqOn W f g) :
    h3ModIsAnalytic d W g := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKW => ?_⟩
  · intro qt hqt
    have hev : h3ModPiece f r =ᶠ[𝓝 qt] h3ModPiece g r :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hf.1.mem_nhds hqt, fun x hx => heq r x hx⟩
    exact ((hf.2.2.2.1 r).1 qt hqt).congr hev
  · intro qt hqt c hc
    have hqt' : (qt.1, c * qt.2) ∈ W := hf.2.1 qt hqt c hc
    simp only [h3ModPiece]
    rw [← heq r _ hqt', ← heq r qt hqt]
    exact (hf.2.2.2.1 r).2 qt hqt c hc
  · obtain ⟨M, A, hM, hA, hG⟩ := hf.2.2.2.2 K hK hKW
    exact ⟨M, A, hM, hA, fun r qt hqt => by
      rw [← heq r qt (hKW hqt)]; exact hG r qt hqt⟩

private lemma h3_deriv_eq_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {a : ℂ} {x : E} (hF : AnalyticAt ℂ F (a, x)) :
    deriv (fun u => F (u, x)) a =
      DirectionalDerivatives.directional ((1 : ℂ), (0 : E)) F (a, x) := by
  have hline : HasDerivAt (fun u : ℂ => (u, x)) ((1 : ℂ), (0 : E)) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a x)
  exact (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt a hline).deriv

private lemma h3_fderiv_snd_eq_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {a : ℂ} {x : E} (hF : AnalyticAt ℂ F (a, x)) (v : E) :
    fderiv ℂ (fun y => F (a, y)) x v =
      DirectionalDerivatives.directional ((0 : ℂ), v) F (a, x) := by
  have hsec : HasFDerivAt (fun y : E => (a, y)) (ContinuousLinearMap.inr ℂ ℂ E) x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  have hcomp := hF.differentiableAt.hasFDerivAt.comp x hsec
  change HasFDerivAt (fun y => F (a, y)) _ x at hcomp
  rw [hcomp.fderiv]; rfl

private lemma h3_deriv_comm_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {U : Set E} (hOD : IsOpen D) (hOU : IsOpen U)
    {F : ℂ × E → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) (v : E) :
    AnalyticOnNhd ℂ (fun p : ℂ × E => fderiv ℂ (fun y => F (p.1, y)) p.2 v) (D ×ˢ U) ∧
    ∀ a ∈ D, ∀ x ∈ U,
      deriv (fun u => fderiv ℂ (fun y => F (u, y)) x v) a =
        fderiv ℂ (fun y => deriv (fun u => F (u, y)) a) x v := by
  have hDirEq : Set.EqOn (fun p : ℂ × E => fderiv ℂ (fun y => F (p.1, y)) p.2 v)
      (DirectionalDerivatives.directional ((0 : ℂ), v) F) (D ×ˢ U) :=
    fun p hp => h3_fderiv_snd_eq_directional (hF p hp) v
  have hAna : AnalyticOnNhd ℂ (fun p : ℂ × E => fderiv ℂ (fun y => F (p.1, y)) p.2 v) (D ×ˢ U) := by
    intro p hp
    have hev : DirectionalDerivatives.directional ((0 : ℂ), v) F =ᶠ[𝓝 p]
        (fun q : ℂ × E => fderiv ℂ (fun y => F (q.1, y)) q.2 v) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D ×ˢ U, (hOD.prod hOU).mem_nhds hp, hDirEq.symm⟩
    exact (DirectionalDerivatives.analyticAt_directional (hF p hp) (0, v)).congr hev
  refine ⟨hAna, fun a ha x hx => ?_⟩
  have h1 : (fun u => fderiv ℂ (fun y => F (u, y)) x v) =ᶠ[𝓝 a]
      (fun u => DirectionalDerivatives.directional ((0 : ℂ), v) F (u, x)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨D, hOD.mem_nhds ha, fun u hu => hDirEq (x := (u, x)) ⟨hu, hx⟩⟩
  have h2 : (fun y => deriv (fun u => F (u, y)) a) =ᶠ[𝓝 x]
      (fun y => DirectionalDerivatives.directional ((1 : ℂ), (0 : E)) F (a, y)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hx,
      fun y hy => h3_deriv_eq_directional (hF (a, y) ⟨ha, hy⟩)⟩
  rw [h1.deriv_eq,
    h3_deriv_eq_directional (DirectionalDerivatives.analyticAt_directional (hF (a, x) ⟨ha, hx⟩) (0, v)),
    congrArg (fun L : E →L[ℂ] ℂ => L v) h2.fderiv_eq,
    h3_fderiv_snd_eq_directional (DirectionalDerivatives.analyticAt_directional (hF (a, x) ⟨ha, hx⟩) (1, 0)) v]
  exact DirectionalDerivatives.directional_commute (hF (a, x) ⟨ha, hx⟩) (1, 0) (0, v)

private lemma h3_deriv_comm_iter_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {U : Set E} (hOD : IsOpen D) (hOU : IsOpen U)
    {F : ℂ × E → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) (v : E) (n : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × E => ((fun g y => fderiv ℂ g y v)^[n] (fun y => F (p.1, y))) p.2) (D ×ˢ U) ∧
    ∀ a ∈ D, ∀ x ∈ U,
      deriv (fun u => ((fun g y => fderiv ℂ g y v)^[n] (fun y => F (u, y))) x) a =
        ((fun g y => fderiv ℂ g y v)^[n] (fun y => deriv (fun u => F (u, y)) a)) x := by
  induction n with
  | zero => exact ⟨hF, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have hstep := h3_deriv_comm_dir hOD hOU ih.1 v
    refine ⟨?_, fun a ha x hx => ?_⟩
    · simpa only [Function.iterate_succ_apply'] using hstep.1
    · rw [Function.iterate_succ_apply']
      have h1 := hstep.2 a ha x hx
      dsimp only at h1
      have hev : (fun y => deriv (fun u =>
            ((fun g z => fderiv ℂ g z v)^[n] (fun z => F (u, z))) y) a) =ᶠ[𝓝 x]
          (fun y => ((fun g z => fderiv ℂ g z v)^[n] (fun z => deriv (fun u => F (u, z)) a)) y) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hx, fun y hy => ih.2 a ha y hy⟩
      have h2 : deriv (fun u => (fun g y => fderiv ℂ g y v)^[n + 1] (fun y => F (u, y)) x) a =
          deriv (fun u => fderiv ℂ (fun y => (fun g z => fderiv ℂ g z v)^[n] (fun z => F (u, z)) y) x v) a := by
        congr 1; funext u; rw [Function.iterate_succ_apply']
      rw [h2, h1, congrArg (fun L : E →L[ℂ] ℂ => L v) hev.fderiv_eq]

private lemma h3_deriv_comm_h3WeylZ_iter
    {D : Set ℂ} {W : Set H3ModPt} (hOD : IsOpen D) (hOW : IsOpen W)
    (hWt : ∀ qt ∈ W, qt.2 ≠ 0) {G : ℂ × H3ModPt → ℂ} (hG : AnalyticOnNhd ℂ G (D ×ˢ W)) (h : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × H3ModPt => h3WeylZ^[h] (fun qt => G (p.1, qt)) p.2) (D ×ˢ W) ∧
    ∀ a ∈ D, ∀ qt ∈ W,
      deriv (fun u => h3WeylZ^[h] (fun qt' => G (u, qt')) qt) a =
        h3WeylZ^[h] (fun qt' => deriv (fun u => G (u, qt')) a) qt := by
  induction h with
  | zero => exact ⟨hG, fun _ _ _ _ => rfl⟩
  | succ h ih =>
    have hdt := h3_deriv_comm_dir hOD hOW ih.1 ((0 : H3ModQ), (1 : ℂ))
    have hcoef_ana : AnalyticOnNhd ℂ (fun p : ℂ × H3ModPt => (1 : ℂ) / (2 * p.2.2)) (D ×ˢ W) := by
      intro p hp
      refine analyticAt_const.div (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)) ?_
      exact mul_ne_zero (by norm_num) (hWt p.2 hp.2)
    refine ⟨?_, fun a ha qt hqt => ?_⟩
    · intro p hp
      have heq : (fun q : ℂ × H3ModPt => h3WeylZ^[h + 1] (fun qt' => G (q.1, qt')) q.2) =
          fun q => -(fderiv ℂ (fun qt' => h3WeylZ^[h] (fun qt'' => G (q.1, qt'')) qt') q.2 (0, 1)) +
            (1 / (2 * q.2.2)) * h3WeylZ^[h] (fun qt' => G (q.1, qt')) q.2 := by
        funext q; rw [Function.iterate_succ_apply']; rfl
      rw [heq]
      exact (hdt.1 p hp).neg.add ((hcoef_ana p hp).mul (ih.1 p hp))
    · have hfun : (fun u => h3WeylZ^[h + 1] (fun qt' => G (u, qt')) qt) =
          fun u => -(fderiv ℂ (fun qt' => h3WeylZ^[h] (fun qt'' => G (u, qt'')) qt') qt (0, 1)) +
            (1 / (2 * qt.2)) * h3WeylZ^[h] (fun qt' => G (u, qt')) qt := by
        funext u; rw [Function.iterate_succ_apply']; rfl
      rw [hfun]
      have hd1 : DifferentiableAt ℂ
          (fun u => fderiv ℂ (fun qt' => h3WeylZ^[h] (fun qt'' => G (u, qt'')) qt') qt (0, 1)) a :=
        (AnalyticAt.comp (f := fun u : ℂ => (u, qt)) (hdt.1 (a, qt) ⟨ha, hqt⟩)
          ((analyticAt_id (𝕜 := ℂ)).prod analyticAt_const)).differentiableAt
      have hd2 : DifferentiableAt ℂ
          (fun u => h3WeylZ^[h] (fun qt' => G (u, qt')) qt) a :=
        (AnalyticAt.comp (f := fun u : ℂ => (u, qt)) (ih.1 (a, qt) ⟨ha, hqt⟩)
          ((analyticAt_id (𝕜 := ℂ)).prod analyticAt_const)).differentiableAt
      have hadd := ((hd1.hasDerivAt.neg).add (hd2.hasDerivAt.const_mul (1 / (2 * qt.2)))).deriv
      change deriv (fun u =>
          -(fderiv ℂ (fun qt' => h3WeylZ^[h] (fun qt'' => G (u, qt'')) qt') qt (0, 1)) +
            (1 / (2 * qt.2)) * h3WeylZ^[h] (fun qt' => G (u, qt')) qt) a = _ at hadd
      have hdt2 := hdt.2 a ha qt hqt
      dsimp only at hdt2
      rw [hadd, hdt2, ih.2 a ha qt hqt, Function.iterate_succ_apply']
      have hev : (fun qt' => deriv (fun u => h3WeylZ^[h] (fun qt'' => G (u, qt'')) qt') a) =ᶠ[𝓝 qt]
          (fun qt' => h3WeylZ^[h] (fun qt'' => deriv (fun u => G (u, qt'')) a) qt') :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hOW.mem_nhds hqt, fun y hy => ih.2 a ha y hy⟩
      simp only [h3WeylZ, h3ModDt]
      rw [congrArg (fun L : H3ModPt →L[ℂ] ℂ => L (0, 1)) hev.fderiv_eq]

private lemma h3_deriv_comm_h3SymTaylorCoeff
    {D : Set ℂ} {U : Set F1PhasePt} (hOD : IsOpen D) (hOU : IsOpen U)
    {mOp : ℤ} {A dA : ℂ → F1ZSym} {l h : ℕ} {β : Fin 2 → ℕ}
    (hAna : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => A p.1 (mOp - (l : ℤ)) p.2.1 p.2.2) (D ×ˢ U))
    (hDeriv : ∀ a ∈ D, ∀ pt ∈ U,
      deriv (fun u => A u (mOp - (l : ℤ)) pt.1 pt.2) a = dA a (mOp - (l : ℤ)) pt.1 pt.2)
    (q : H3ModQ) (hqU : ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ U) :
    AnalyticOnNhd ℂ (fun u => h3SymTaylorCoeff mOp (A u) l h β q) D ∧
    ∀ a ∈ D,
      deriv (fun u => h3SymTaylorCoeff mOp (A u) l h β q) a =
        h3SymTaylorCoeff mOp (dA a) l h β q := by
  have h1 := h3_deriv_comm_iter_dir hOD hOU hAna ((0 : F1Coord), Pi.single (2 : Fin 3) (1 : ℂ)) (β 1)
  have h2 := h3_deriv_comm_iter_dir hOD hOU h1.1 ((0 : F1Coord), Pi.single (1 : Fin 3) (1 : ℂ)) (β 0)
  have h3 := h3_deriv_comm_iter_dir hOD hOU h2.1 (Pi.single (0 : Fin 3) (1 : ℂ), (0 : F1Coord)) h
  dsimp only at h1 h2 h3
  let pt0 : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
  have hpt_ana : AnalyticOnNhd ℂ (fun u =>
      ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece (A u) (mOp - (l : ℤ)))))) pt0) D :=
    fun a ha => AnalyticAt.comp (f := fun u : ℂ => (u, pt0)) (h3.1 (a, pt0) ⟨ha, hqU⟩)
      ((analyticAt_id (𝕜 := ℂ)).prod analyticAt_const)
  refine ⟨fun a ha => analyticAt_const.mul (hpt_ana a ha), fun a ha => ?_⟩
  simp only [h3SymTaylorCoeff]
  rw [deriv_const_mul _ (hpt_ana a ha).differentiableAt]
  congr 1
  change deriv (fun u => ((fun g y => fderiv ℂ g y (Pi.single 0 1, 0))^[h]
    (fun y => ((fun g z => fderiv ℂ g z (0, Pi.single 1 1))^[β 0]
      (fun z => ((fun g w => fderiv ℂ g w (0, Pi.single 2 1))^[β 1]
        (fun w => A u (mOp - (l : ℤ)) w.1 w.2)) z)) y)) pt0) a = _
  rw [h3.2 a ha pt0 hqU]
  have heq2 : Set.EqOn
      (fun y => deriv (fun u => ((fun g z => fderiv ℂ g z (0, Pi.single 1 1))^[β 0]
        (fun z => ((fun g w => fderiv ℂ g w (0, Pi.single 2 1))^[β 1]
          (fun w => A u (mOp - (l : ℤ)) w.1 w.2)) z)) y) a)
      ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece (dA a) (mOp - (l : ℤ))))) U := by
    intro y hy
    dsimp only
    rw [h2.2 a ha y hy]
    have heq1 : Set.EqOn
        (fun z => deriv (fun u => ((fun g w => fderiv ℂ g w (0, Pi.single 2 1))^[β 1]
          (fun w => A u (mOp - (l : ℤ)) w.1 w.2)) z) a)
        ((f1DP 2)^[β 1] (f1ZPiece (dA a) (mOp - (l : ℤ)))) U := by
      intro z hz
      dsimp only
      rw [h1.2 a ha z hz]
      exact h3_iter_dir_congr hOU ((0 : F1Coord), Pi.single 2 1)
        (fun w hw => hDeriv a ha w hw) (β 1) hz
    exact h3_iter_dir_congr hOU ((0 : F1Coord), Pi.single 1 1) heq1 (β 0) hy
  exact h3_iter_dir_congr hOU (Pi.single 0 1, (0 : F1Coord)) heq2 h hqU

private lemma h3_deriv_h3Act
    {D_a : Set ℂ} {V : Set H3ModQ} {rZ rTheta : ℝ} {mOp : ℤ}
    {A dA : ℂ → F1ZSym} {g dg : ℂ → H3ModForm}
    (hODa : IsOpen D_a) (hOV : IsOpen V) (hrZ : 0 < rZ) (hrT : 0 < rTheta)
    (hA_ana : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × F1PhasePt => A p.1 (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ h3Tube V rZ rTheta))
    (hA_der : ∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ h3Tube V rZ rTheta,
      deriv (fun u => A u (mOp - (l : ℤ)) pt.1 pt.2) a = dA a (mOp - (l : ℤ)) pt.1 pt.2)
    (hg_ana : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × H3ModPt => g p.1 r p.2.1 p.2.2) (D_a ×ˢ h3ConeDom V))
    (hg_der : ∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ h3ConeDom V,
      deriv (fun u => g u r qt.1 qt.2) a = dg a r qt.1 qt.2) :
    (∀ r : ℕ, ∀ qt ∈ h3ConeDom V, AnalyticOnNhd ℂ (fun u => h3Act mOp (A u) (g u) r qt.1 qt.2) D_a) ∧
    (∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ h3ConeDom V,
      deriv (fun u => h3Act mOp (A u) (g u) r qt.1 qt.2) a =
        h3Act mOp (dA a) (g a) r qt.1 qt.2 + h3Act mOp (A a) (dg a) r qt.1 qt.2) := by
  have hOU : IsOpen (h3Tube V rZ rTheta) := h3_isOpen_tube hOV
  have hOW : IsOpen (h3ConeDom V) := h3_isOpen_coneDom hOV
  have hWt : ∀ qt ∈ h3ConeDom V, qt.2 ≠ 0 := fun _ h => h.2
  have hterm : ∀ (r r0 l h b0 : ℕ) (qt : H3ModPt), qt ∈ h3ConeDom V →
      let b1 := r - r0 - l - h - b0
      let β : Fin 2 → ℕ := ![b0, b1]
      let s : ℤ := mOp - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
      let cA : ℂ → ℂ := fun u => h3SymTaylorCoeff mOp (A u) l h β qt.1
      let cG : ℂ → ℂ := fun u =>
        (h3WeylZ^[h] (fun qt' => qt'.2 ^ s * h3ModIterQ β (h3ModPiece (g u) r0) qt')) qt
      AnalyticOnNhd ℂ (fun u => cA u * cG u) D_a ∧
      ∀ a ∈ D_a, HasDerivAt (fun u => cA u * cG u)
        (h3SymTaylorCoeff mOp (dA a) l h β qt.1 * cG a +
          cA a * (h3WeylZ^[h] (fun qt' => qt'.2 ^ s * h3ModIterQ β (h3ModPiece (dg a) r0) qt')) qt) a := by
    intro r r0 l h b0 qt hqt
    dsimp only
    set b1 := r - r0 - l - h - b0
    set β : Fin 2 → ℕ := ![b0, b1]
    set s : ℤ := mOp - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
    have hqU : ((![0, qt.1 0, qt.1 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTheta := by
      refine ⟨one_ne_zero, ?_, by simpa using hrZ, by simpa using hrT, by simpa using hrT⟩
      have heq : h3BaseQ (![0, qt.1 0, qt.1 1], ![1, 0, 0]) = qt.1 := by
        ext k; fin_cases k <;> rfl
      rw [heq]; exact hqt.1
    have hcoeff := h3_deriv_comm_h3SymTaylorCoeff (mOp := mOp) (l := l) (h := h) (β := β)
      hODa hOU (hA_ana l) (fun a ha pt hpt => hA_der a ha l pt hpt) qt.1 hqU
    have hq0 := h3_deriv_comm_iter_dir hODa hOW (hg_ana r0)
      (Pi.single (0 : Fin 2) (1 : ℂ), (0 : ℂ)) (β 0)
    have hq1 := h3_deriv_comm_iter_dir hODa hOW hq0.1
      (Pi.single (1 : Fin 2) (1 : ℂ), (0 : ℂ)) (β 1)
    dsimp only at hq0 hq1
    have htz_ana : AnalyticOnNhd ℂ
        (fun p : ℂ × H3ModPt => p.2.2 ^ s * h3ModIterQ β (h3ModPiece (g p.1) r0) p.2)
        (D_a ×ˢ h3ConeDom V) := by
      intro p hp
      exact ((analyticAt_snd.comp analyticAt_snd).zpow (hWt p.2 hp.2)).mul (hq1.1 p hp)
    have hw := h3_deriv_comm_h3WeylZ_iter hODa hOW hWt htz_ana h
    dsimp only at hw
    have hcG_ana : AnalyticOnNhd ℂ
        (fun u => (h3WeylZ^[h] (fun qt' => qt'.2 ^ s * h3ModIterQ β (h3ModPiece (g u) r0) qt')) qt) D_a :=
      fun a ha => AnalyticAt.comp (f := fun u : ℂ => (u, qt)) (hw.1 (a, qt) ⟨ha, hqt⟩)
        ((analyticAt_id (𝕜 := ℂ)).prod analyticAt_const)
    refine ⟨fun a ha => (hcoeff.1 a ha).mul (hcG_ana a ha), fun a ha => ?_⟩
    have hdA : HasDerivAt (fun u => h3SymTaylorCoeff mOp (A u) l h β qt.1)
        (h3SymTaylorCoeff mOp (dA a) l h β qt.1) a := by
      rw [← hcoeff.2 a ha]
      exact (hcoeff.1 a ha).differentiableAt.hasDerivAt
    have hdG_eq : deriv (fun u =>
        (h3WeylZ^[h] (fun qt' => qt'.2 ^ s * h3ModIterQ β (h3ModPiece (g u) r0) qt')) qt) a =
        (h3WeylZ^[h] (fun qt' => qt'.2 ^ s * h3ModIterQ β (h3ModPiece (dg a) r0) qt')) qt := by
      rw [hw.2 a ha qt hqt]
      have hWeyl_congr : ∀ (k : ℕ) {f1 f2 : H3ModPt → ℂ}, Set.EqOn f1 f2 (h3ConeDom V) →
          Set.EqOn (h3WeylZ^[k] f1) (h3WeylZ^[k] f2) (h3ConeDom V) := by
        intro k; induction k with
        | zero => intro f1 f2 hf; exact hf
        | succ k ihk =>
          intro f1 f2 hf x hx
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hdt := h3_iter_dir_congr hOW ((0 : H3ModQ), (1 : ℂ)) (ihk hf) 1 hx
          simp only [Function.iterate_one] at hdt
          simp only [h3WeylZ, h3ModDt]; rw [hdt, ihk hf hx]
      refine hWeyl_congr h (fun qt' hqt' => ?_) hqt
      have hdiff_iter : DifferentiableAt ℂ (fun u => h3ModIterQ β (h3ModPiece (g u) r0) qt') a :=
        (AnalyticAt.comp (f := fun u : ℂ => (u, qt')) (hq1.1 (a, qt') ⟨ha, hqt'⟩)
          ((analyticAt_id (𝕜 := ℂ)).prod analyticAt_const)).differentiableAt
      rw [deriv_const_mul _ hdiff_iter]
      congr 1
      change deriv (fun u => ((fun f y => fderiv ℂ f y (Pi.single 1 1, 0))^[β 1]
        (fun y => ((fun f z => fderiv ℂ f z (Pi.single 0 1, 0))^[β 0]
          (fun z => g u r0 z.1 z.2)) y)) qt') a = _
      rw [hq1.2 a ha qt' hqt']
      have heq0 : Set.EqOn
          (fun y => deriv (fun u => ((fun f z => fderiv ℂ f z (Pi.single 0 1, 0))^[β 0]
            (fun z => g u r0 z.1 z.2)) y) a)
          ((h3ModDq 0)^[β 0] (h3ModPiece (dg a) r0)) (h3ConeDom V) := by
        intro y hy
        dsimp only
        rw [hq0.2 a ha y hy]
        exact h3_iter_dir_congr hOW (Pi.single 0 1, (0 : ℂ))
          (fun z hz => hg_der a ha r0 z hz) (β 0) hy
      exact h3_iter_dir_congr hOW (Pi.single 1 1, (0 : ℂ)) heq0 (β 1) hqt'
    have hdG : HasDerivAt
        (fun u => (h3WeylZ^[h] (fun qt' => qt'.2 ^ s * h3ModIterQ β (h3ModPiece (g u) r0) qt')) qt)
        ((h3WeylZ^[h] (fun qt' => qt'.2 ^ s * h3ModIterQ β (h3ModPiece (dg a) r0) qt')) qt) a := by
      rw [← hdG_eq]
      exact (hcG_ana a ha).differentiableAt.hasDerivAt
    exact hdA.mul hdG
  refine ⟨fun r qt hqt a ha => ?_, fun a ha r qt hqt => ?_⟩
  · simp only [h3Act]
    exact Finset.analyticAt_fun_sum _ fun r0 _ =>
      Finset.analyticAt_fun_sum _ fun l _ =>
        Finset.analyticAt_fun_sum _ fun h _ =>
          Finset.analyticAt_fun_sum _ fun b0 _ => (hterm r r0 l h b0 qt hqt).1 a ha
  · have hd : HasDerivAt (fun u => h3Act mOp (A u) (g u) r qt.1 qt.2)
        (h3Act mOp (dA a) (g a) r qt.1 qt.2 + h3Act mOp (A a) (dg a) r qt.1 qt.2) a := by
      simp only [h3Act]
      have hsum := HasDerivAt.fun_sum (u := Finset.range (r + 1)) fun r0 _ =>
        HasDerivAt.fun_sum (u := Finset.range (r + 1 - r0)) fun l _ =>
          HasDerivAt.fun_sum (u := Finset.range (r + 1 - r0 - l)) fun h _ =>
            HasDerivAt.fun_sum (u := Finset.range (r + 1 - r0 - l - h)) fun b0 _ =>
              (hterm r r0 l h b0 qt hqt).2 a ha
      refine hsum.congr_deriv ?_
      simp only [Finset.sum_add_distrib]
    exact hd.deriv

private lemma h3_act_succ_of_top_zero {U : Set F1PhasePt} (hOU : IsOpen U)
    {mOp : ℤ} {R : F1ZSym} (hTop : ∀ pt ∈ U, R (1 + mOp) pt.1 pt.2 = 0)
    (g : H3ModForm) (r : ℕ) (q : H3ModQ) (t : ℂ)
    (hqU : ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ U) :
    h3Act (1 + mOp) R g (r + 1) q t = h3Act mOp R g r q t := by
  have hzero_coeff : ∀ h β, h3SymTaylorCoeff (1 + mOp) R 0 h β q = 0 := by
    intro h β
    simp only [h3SymTaylorCoeff, Nat.cast_zero, sub_zero]
    have h1 : Set.EqOn ((f1DP 2)^[β 1] (f1ZPiece R (1 + mOp)))
        ((f1DP 2)^[β 1] (fun _ => 0)) U :=
      h3_iter_dir_congr hOU ((0 : F1Coord), Pi.single 2 1) (fun pt hpt => hTop pt hpt) (β 1)
    have h2 : Set.EqOn ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece R (1 + mOp))))
        ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (fun _ => 0))) U :=
      h3_iter_dir_congr hOU ((0 : F1Coord), Pi.single 1 1) h1 (β 0)
    have h3 : ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece R (1 + mOp)))))
        (![0, q 0, q 1], ![1, 0, 0]) =
        ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (fun _ => 0))))
        (![0, q 0, q 1], ![1, 0, 0]) :=
      h3_iter_dir_congr hOU (Pi.single 0 1, (0 : F1Coord)) h2 h hqU
    rw [h3, h3_iter_zero _ (h3_f1DP_const 2 0), h3_iter_zero _ (h3_f1DP_const 1 0),
      h3_iter_zero _ (h3_f1DY0_const 0), mul_zero]
  simp only [h3Act]
  rw [Finset.sum_range_succ]
  have hlast : ∑ l ∈ Finset.range (r + 1 + 1 - (r + 1)),
      ∑ h ∈ Finset.range (r + 1 + 1 - (r + 1) - l),
        ∑ b0 ∈ Finset.range (r + 1 + 1 - (r + 1) - l - h),
          h3SymTaylorCoeff (1 + mOp) R l h ![b0, r + 1 - (r + 1) - l - h - b0] q *
            (h3WeylZ^[h] (fun qt => qt.2 ^ (1 + mOp - (l : ℤ) -
              ((b0 + (r + 1 - (r + 1) - l - h - b0) : ℕ) : ℤ)) *
              h3ModIterQ ![b0, r + 1 - (r + 1) - l - h - b0] (h3ModPiece g (r + 1)) qt)) (q, t) = 0 := by
    have hsub : r + 1 + 1 - (r + 1) = 1 := by omega
    rw [hsub]
    simp [hzero_coeff]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun r0 hr0 => ?_
  have hr0le : r0 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
  have hsub : r + 1 + 1 - r0 = (r + 1 - r0) + 1 := by omega
  rw [hsub, Finset.sum_range_succ']
  have hl0 : ∑ h ∈ Finset.range (r + 1 - r0 + 1 - 0),
      ∑ b0 ∈ Finset.range (r + 1 - r0 + 1 - 0 - h),
        h3SymTaylorCoeff (1 + mOp) R 0 h ![b0, r + 1 - r0 - 0 - h - b0] q *
          (h3WeylZ^[h] (fun qt => qt.2 ^ (1 + mOp - ((0 : ℕ) : ℤ) -
            ((b0 + (r + 1 - r0 - 0 - h - b0) : ℕ) : ℤ)) *
            h3ModIterQ ![b0, r + 1 - r0 - 0 - h - b0] (h3ModPiece g r0) qt)) (q, t) = 0 := by
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
    rw [hzero_coeff, zero_mul]
  rw [hl0, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : r + 1 - r0 + 1 - (l + 1) = r + 1 - r0 - l := by omega
  rw [h1]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  have h2 : r + 1 - r0 - (l + 1) - h - b0 = r - r0 - l - h - b0 := by omega
  have h3 : (1 + mOp) - ((l + 1 : ℕ) : ℤ) = mOp - (l : ℤ) := by omega
  simp only [h2, h3SymTaylorCoeff, h3]

private lemma h3_act_shiftDrop_of_zero {W : Set H3ModPt} (hOW : IsOpen W)
    {g : H3ModForm} (hg0 : ∀ qt ∈ W, g 0 qt.1 qt.2 = 0)
    (mOp : ℤ) (Q : F1ZSym) (r : ℕ) (qt : H3ModPt) (hqt : qt ∈ W) :
    h3Act mOp Q (h3ShiftDrop g) r qt.1 qt.2 = h3Act mOp Q g (r + 1) qt.1 qt.2 := by
  have hWeyl0 : ∀ h : ℕ, Set.EqOn (h3WeylZ^[h] (fun _ => (0 : ℂ))) (fun _ => 0) W := by
    intro h; induction h with
    | zero => intro _ _; rfl
    | succ h ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have hdt := h3_iter_dir_congr hOW ((0 : H3ModQ), (1 : ℂ)) ih 1 hx
      simp only [Function.iterate_one] at hdt
      simp only [h3WeylZ, h3ModDt]
      rw [hdt, ih hx]
      simp
  symm
  simp only [h3Act]
  rw [Finset.sum_range_succ']
  have hz0 : ∑ l ∈ Finset.range (r + 1 + 1 - 0),
      ∑ h ∈ Finset.range (r + 1 + 1 - 0 - l),
        ∑ b0 ∈ Finset.range (r + 1 + 1 - 0 - l - h),
          h3SymTaylorCoeff mOp Q l h ![b0, r + 1 - 0 - l - h - b0] qt.1 *
            (h3WeylZ^[h] (fun qt' => qt'.2 ^ (mOp - (l : ℤ) -
              ((b0 + (r + 1 - 0 - l - h - b0) : ℕ) : ℤ)) *
              h3ModIterQ ![b0, r + 1 - 0 - l - h - b0] (h3ModPiece g 0) qt')) qt = 0 := by
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
      Finset.sum_eq_zero fun b0 _ => ?_
    have hWeyl_c : ∀ (k : ℕ) {f1 f2 : H3ModPt → ℂ}, Set.EqOn f1 f2 W →
        Set.EqOn (h3WeylZ^[k] f1) (h3WeylZ^[k] f2) W := by
      intro k; induction k with
      | zero => intro f1 f2 hf; exact hf
      | succ k ihk =>
        intro f1 f2 hf x hx
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hdt := h3_iter_dir_congr hOW ((0 : H3ModQ), (1 : ℂ)) (ihk hf) 1 hx
        simp only [Function.iterate_one] at hdt
        simp only [h3WeylZ, h3ModDt]; rw [hdt, ihk hf hx]
    have hiter0 : Set.EqOn
        (fun qt' => qt'.2 ^ (mOp - (l : ℤ) - ((b0 + (r + 1 - 0 - l - h - b0) : ℕ) : ℤ)) *
          h3ModIterQ ![b0, r + 1 - 0 - l - h - b0] (h3ModPiece g 0) qt')
        (fun _ => 0) W := by
      intro x hx
      have hq0 := h3_iter_dir_congr hOW (Pi.single (0 : Fin 2) (1 : ℂ), (0 : ℂ))
        (fun y hy => hg0 y hy) b0
      have hq1 := h3_iter_dir_congr hOW (Pi.single (1 : Fin 2) (1 : ℂ), (0 : ℂ))
        hq0 (r + 1 - 0 - l - h - b0) hx
      change (h3ModDq 1)^[r + 1 - 0 - l - h - b0] ((h3ModDq 0)^[b0] (h3ModPiece g 0)) x =
          (h3ModDq 1)^[r + 1 - 0 - l - h - b0] ((h3ModDq 0)^[b0] (fun _ => 0)) x at hq1
      have hconst0 : ∀ (i : Fin 2) (n : ℕ),
          (h3ModDq i)^[n] (fun _ : H3ModPt => (0 : ℂ)) = fun _ => 0 := by
        intro i n; induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', ihn]; funext y; simp [h3ModDq]
      simp only [h3ModIterQ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hq1, hconst0 0 b0, hconst0 1 (r + 1 - 0 - l - h - b0), mul_zero]
    rw [hWeyl_c h hiter0 hqt, hWeyl0 h hqt, mul_zero]
  rw [hz0, add_zero]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  have h1 : r + 1 + 1 - (r0 + 1) = r + 1 - r0 := by omega
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun b0 _ => ?_
  have h2 : r + 1 - (r0 + 1) - l - h - b0 = r - r0 - l - h - b0 := by omega
  simp only [h2]
  rfl

private lemma h3_act_tangent_zero {V : Set H3ModQ} {rZ rTheta : ℝ}
    (hrZ : 0 < rZ) (hrT : 0 < rTheta) {B : F1ZSym}
    (hB : h3IsTangentSkewOp (h3Tube V rZ rTheta) B) (g : H3ModForm)
    (qt : H3ModPt) (hqt : qt ∈ h3ConeDom V) :
    h3Act 1 B g 0 qt.1 qt.2 = 0 := by
  have hpt : ((![0, qt.1 0, qt.1 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set := by
    refine ⟨⟨one_ne_zero, ?_, by simpa using hrZ, by simpa using hrT, by simpa using hrT⟩,
      ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have heq : h3BaseQ (![0, qt.1 0, qt.1 1], ![1, 0, 0]) = qt.1 := by
      ext k; fin_cases k <;> rfl
    rw [heq]; exact hqt.1
  have h0 := hB.2.2 _ hpt
  simp only [f1Principal] at h0
  simp only [h3Act, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    h3SymTaylorCoeff, Nat.cast_zero, sub_zero, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one,
    one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero_apply, f1ZPiece,
    h3ModIterQ, h3ModPiece]
  rw [h0, zero_mul]

private lemma h3_act_f1ZZero (m : ℤ) (f : H3ModForm) (r : ℕ) (q : H3ModQ) (t : ℂ) :
    h3Act m f1ZZero f r q t = 0 := by
  simp only [h3Act]
  refine Finset.sum_eq_zero fun r0 _ => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
  have hc : h3SymTaylorCoeff m f1ZZero l h ![b0, r - r0 - l - h - b0] q = 0 := by
    simp only [h3SymTaylorCoeff]
    have hp : f1ZPiece f1ZZero (m - (l : ℤ)) = fun _ => 0 := rfl
    rw [hp, h3_iter_zero _ (h3_f1DP_const 2 0), h3_iter_zero _ (h3_f1DP_const 1 0),
      h3_iter_zero _ (h3_f1DY0_const 0), mul_zero]
  rw [hc, zero_mul]

private lemma h3_f1ZIsAnalytic_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hdrop := (hF1.1 U m n m (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop m P)
    hP.2 hQ.2 hP.2).2.2.2
  have hto : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    funext r y p
    have hle : m + n - (r : ℤ) ≤ m + n := by omega
    have hnat : (m + n - (m + n - (r : ℤ))).toNat = r := by omega
    simp only [f1ToDrop, f1ZProd, f1OfDrop, hle, ↓reduceIte, hnat]
  refine ⟨fun d hd q _ => by
    have hnot : ¬ d ≤ m + n := not_le.mpr hd
    simp only [f1ZProd, f1OfDrop, hnot, ↓reduceIte], ?_⟩
  rw [hto]; exact hdrop

private lemma h3_f1ZIsAnalytic_adjoint (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hdrop := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1
  have hto : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) := by
    funext r y p
    have hle : m - (r : ℤ) ≤ m := by omega
    have hnat : (m - (m - (r : ℤ))).toNat = r := by omega
    simp only [f1ToDrop, f1ZAdjoint, f1OfDrop, hle, ↓reduceIte, hnat]
  refine ⟨fun d hd q _ => by
    have hnot : ¬ d ≤ m := not_le.mpr hd
    simp only [f1ZAdjoint, f1OfDrop, hnot, ↓reduceIte], ?_⟩
  rw [hto]; exact hdrop

private lemma h3_f1ZComm_top_zero (mOp : ℤ) (B Q : F1ZSym) (y p : F1Coord) :
    f1ZComm 1 mOp B Q (1 + mOp) y p = 0 := by
  have hle1 : (1 + mOp : ℤ) ≤ 1 + mOp := le_refl _
  have hle2 : (1 + mOp : ℤ) ≤ mOp + 1 := by omega
  have hn1 : ((1 + mOp) - (1 + mOp)).toNat = 0 := by omega
  have hn2 : ((mOp + 1) - (1 + mOp)).toNat = 0 := by omega
  simp only [f1ZComm, f1ZSub, f1ZProd, f1OfDrop, hle1, hle2, hn1, hn2, ↓reduceIte,
    f1DropProd, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, Nat.cast_zero, sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    Function.iterate_zero_apply]
  ring

private lemma h3_part4b_semilin
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {D_a : Set ℂ} {V1 V2 : Set H3ModQ} {rZ rTheta : ℝ}
    {B : ℂ → F1ZSym} {ψ : ℂ → F1ZSym → F1ZSym}
    {Sf : ℂ → H3ModForm → H3ModForm} {τ0 : H3ModForm → H3ModForm}
    {mOp d : ℤ} {P : F1ZSym} {f : H3ModForm}
    (hODa : IsOpen D_a) (h1Da : (1 : ℂ) ∈ D_a)
    (hOV1 : IsOpen V1) (hOV2 : IsOpen V2) (hV12 : V1 ⊆ V2)
    (hrZ : 0 < rZ) (hrT : 0 < rTheta)
    (hG1_V1 :
      (∀ m d P f, f1ZIsAnalytic m (h3Tube V1 rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom V1) f →
        h3ModIsAnalytic (m + d) (h3ConeDom V1) (h3Act m P f)) ∧
      (∀ m P P' f f', f1ZEqOn (h3Tube V1 rZ rTheta) P P' → h3ModEqOn (h3ConeDom V1) f f' →
        h3ModEqOn (h3ConeDom V1) (h3Act m P f) (h3Act m P' f')) ∧
      (∀ d f, h3ModIsAnalytic d (h3ConeDom V1) f → h3ModEqOn (h3ConeDom V1) (h3Act 0 f1ZOne f) f) ∧
      (∀ m d P Q f, f1ZIsAnalytic m (h3Tube V1 rZ rTheta) P →
        f1ZIsAnalytic m (h3Tube V1 rZ rTheta) Q → h3ModIsAnalytic d (h3ConeDom V1) f →
        h3ModEqOn (h3ConeDom V1) (h3Act m (f1ZAdd P Q) f) (h3ModAdd (h3Act m P f) (h3Act m Q f))) ∧
      (∀ m d c P f, f1ZIsAnalytic m (h3Tube V1 rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom V1) f →
        h3ModEqOn (h3ConeDom V1) (h3Act m (f1ZSmul c P) f) (h3ModSmul c (h3Act m P f))) ∧
      (∀ m d P f g, f1ZIsAnalytic m (h3Tube V1 rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom V1) f →
        h3ModIsAnalytic d (h3ConeDom V1) g →
        h3ModEqOn (h3ConeDom V1) (h3Act m P (h3ModAdd f g)) (h3ModAdd (h3Act m P f) (h3Act m P g))) ∧
      (∀ m d c P f, f1ZIsAnalytic m (h3Tube V1 rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom V1) f →
        h3ModEqOn (h3ConeDom V1) (h3Act m P (h3ModSmul c f)) (h3ModSmul c (h3Act m P f))) ∧
      (∀ m n d P Q f, f1ZIsAnalytic m (h3Tube V1 rZ rTheta) P →
        f1ZIsAnalytic n (h3Tube V1 rZ rTheta) Q → h3ModIsAnalytic d (h3ConeDom V1) f →
        h3ModEqOn (h3ConeDom V1) (h3Act (m + n) (f1ZProd m n P Q) f) (h3Act m P (h3Act n Q f))))
    (hB_skew : ∀ a ∈ D_a, h3IsTangentSkewOp (h3Tube V1 rZ rTheta) (B a))
    (hψ_ana : ∀ a ∈ D_a, f1ZIsAnalytic mOp (h3Tube V1 rZ rTheta) (ψ a P))
    (hψ_jnt : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × F1PhasePt => ψ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ h3Tube V1 rZ rTheta))
    (hψ_der : ∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ h3Tube V1 rZ rTheta,
      deriv (fun u => ψ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
        f1ZComm 1 mOp (B a) (ψ a P) (mOp - (l : ℤ)) pt.1 pt.2)
    (hSf_0 : h3ModEqOn (h3ConeDom V1) (Sf 0 (τ0 f)) (τ0 f))
    (hSf_ana : ∀ a ∈ D_a, h3ModIsAnalytic d (h3ConeDom V1) (Sf a (τ0 f)))
    (hSf_jnt : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : ℂ × H3ModPt => Sf p.1 (τ0 f) r p.2.1 p.2.2) (D_a ×ˢ h3ConeDom V1))
    (hSf_der : ∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ h3ConeDom V1,
      deriv (fun u => Sf u (τ0 f) r qt.1 qt.2) a =
        h3TangentAct (B a) (Sf a (τ0 f)) r qt.1 qt.2)
    (hτ0_semi : h3ModEqOn (h3ConeDom V1) (τ0 (h3Act mOp P f)) (h3Act mOp (ψ 0 P) (τ0 f)))
    (hSf_uniq : ∀ F : ℂ → H3ModForm,
      (∀ r : ℕ, ∀ qt ∈ h3ConeDom V1, AnalyticOnNhd ℂ (fun u => F u r qt.1 qt.2) D_a) →
      (∀ a ∈ D_a, h3ModIsAnalytic (mOp + d) (h3ConeDom V1) (F a)) →
      h3ModEqOn (h3ConeDom V1) (F 0) (τ0 (h3Act mOp P f)) →
      (∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ h3ConeDom V1,
        deriv (fun u => F u r qt.1 qt.2) a = h3TangentAct (B a) (F a) r qt.1 qt.2) →
      ∀ a ∈ D_a, h3ModEqOn (h3ConeDom V1) (F a) (Sf a (τ0 (h3Act mOp P f)))) :
    h3ModEqOn (h3ConeDom V1) (Sf 1 (τ0 (h3Act mOp P f))) (h3Act mOp (ψ 1 P) (Sf 1 (τ0 f))) := by
  let _ := hOV2; let _ := hV12
  let F : ℂ → H3ModForm := fun a => h3Act mOp (ψ a P) (Sf a (τ0 f))
  have hder := h3_deriv_h3Act (mOp := mOp)
    (A := fun u => ψ u P) (dA := fun a => f1ZComm 1 mOp (B a) (ψ a P))
    (g := fun u => Sf u (τ0 f)) (dg := fun a => h3TangentAct (B a) (Sf a (τ0 f)))
    hODa hOV1 hrZ hrT hψ_jnt hψ_der hSf_jnt hSf_der
  have hF_eq := hSf_uniq F hder.1
    (fun a ha => hG1_V1.1 mOp d (ψ a P) (Sf a (τ0 f)) (hψ_ana a ha) (hSf_ana a ha))
    (fun r qt hqt => by
      have h1 := hG1_V1.2.1 mOp (ψ 0 P) (ψ 0 P) (Sf 0 (τ0 f)) (τ0 f)
        (fun _ _ _ => rfl) hSf_0 r qt hqt
      exact h1.trans (hτ0_semi r qt hqt).symm)
    (fun a ha r qt hqt => by
      rw [hder.2 a ha r qt hqt]
      have hU1 : IsOpen (h3Tube V1 rZ rTheta) := h3_isOpen_tube hOV1
      have hW1 : IsOpen (h3ConeDom V1) := h3_isOpen_coneDom hOV1
      have hqU : ((![0, qt.1 0, qt.1 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V1 rZ rTheta := by
        refine ⟨one_ne_zero, ?_, by simpa using hrZ, by simpa using hrT, by simpa using hrT⟩
        have heq : h3BaseQ (![0, qt.1 0, qt.1 1], ![1, 0, 0]) = qt.1 := by
          ext k; fin_cases k <;> rfl
        rw [heq]; exact hqt.1
      have hterm1 : h3Act mOp (f1ZComm 1 mOp (B a) (ψ a P)) (Sf a (τ0 f)) r qt.1 qt.2 =
          h3Act (1 + mOp) (f1ZComm 1 mOp (B a) (ψ a P)) (Sf a (τ0 f)) (r + 1) qt.1 qt.2 :=
        (h3_act_succ_of_top_zero hU1 (fun pt _ => h3_f1ZComm_top_zero mOp (B a) (ψ a P) pt.1 pt.2)
          (Sf a (τ0 f)) r qt.1 qt.2 hqU).symm
      have hterm2 : h3Act mOp (ψ a P) (h3TangentAct (B a) (Sf a (τ0 f))) r qt.1 qt.2 =
          h3Act mOp (ψ a P) (h3Act 1 (B a) (Sf a (τ0 f))) (r + 1) qt.1 qt.2 :=
        h3_act_shiftDrop_of_zero hW1
          (fun qt' hqt' => h3_act_tangent_zero hrZ hrT (hB_skew a ha) (Sf a (τ0 f)) qt' hqt')
          mOp (ψ a P) r qt hqt
      have hP1 : f1ZIsAnalytic (1 + mOp) (h3Tube V1 rZ rTheta) (f1ZProd 1 mOp (B a) (ψ a P)) :=
        h3_f1ZIsAnalytic_prod hF1 (hB_skew a ha).1 (hψ_ana a ha)
      have hP2' : f1ZIsAnalytic (mOp + 1) (h3Tube V1 rZ rTheta) (f1ZProd mOp 1 (ψ a P) (B a)) :=
        h3_f1ZIsAnalytic_prod hF1 (hψ_ana a ha) (hB_skew a ha).1
      have hP2 : f1ZIsAnalytic (1 + mOp) (h3Tube V1 rZ rTheta) (f1ZProd mOp 1 (ψ a P) (B a)) := by
        simpa only [add_comm mOp 1] using hP2'
      have hcomm_sub : f1ZEqOn (h3Tube V1 rZ rTheta) (f1ZComm 1 mOp (B a) (ψ a P))
          (f1ZAdd (f1ZProd 1 mOp (B a) (ψ a P)) (f1ZSmul (-1) (f1ZProd mOp 1 (ψ a P) (B a)))) :=
        fun deg pt _ => by simp [f1ZComm, f1ZSub, f1ZAdd, f1ZSmul]; ring
      have hc1 := hG1_V1.2.1 (1 + mOp) _ _ (Sf a (τ0 f)) (Sf a (τ0 f)) hcomm_sub
        (fun _ _ _ => rfl) (r + 1) qt hqt
      have hc2 := hG1_V1.2.2.2.1 (1 + mOp) d (f1ZProd 1 mOp (B a) (ψ a P))
        (f1ZSmul (-1) (f1ZProd mOp 1 (ψ a P) (B a))) (Sf a (τ0 f))
        hP1 (h3_f1ZIsAnalytic_smul (-1) hP2) (hSf_ana a ha) (r + 1) qt hqt
      have hc3 := hG1_V1.2.2.2.2.1 (1 + mOp) d (-1) (f1ZProd mOp 1 (ψ a P) (B a)) (Sf a (τ0 f))
        hP2 (hSf_ana a ha) (r + 1) qt hqt
      have hass1 := hG1_V1.2.2.2.2.2.2.2 1 mOp d (B a) (ψ a P) (Sf a (τ0 f))
        (hB_skew a ha).1 (hψ_ana a ha) (hSf_ana a ha) (r + 1) qt hqt
      have hass2' := hG1_V1.2.2.2.2.2.2.2 mOp 1 d (ψ a P) (B a) (Sf a (τ0 f))
        (hψ_ana a ha) (hB_skew a ha).1 (hSf_ana a ha) (r + 1) qt hqt
      have hass2 : h3Act (1 + mOp) (f1ZProd mOp 1 (ψ a P) (B a)) (Sf a (τ0 f)) (r + 1) qt.1 qt.2 =
          h3Act mOp (ψ a P) (h3Act 1 (B a) (Sf a (τ0 f))) (r + 1) qt.1 qt.2 := by
        simpa only [add_comm mOp 1] using hass2'
      rw [hterm1, hterm2, hc1, hc2]
      simp only [h3ModAdd]
      rw [hc3]
      simp only [h3ModSmul]
      rw [hass1, hass2]
      change h3Act 1 (B a) (F a) (r + 1) qt.1 qt.2 +
          (-1) * h3Act mOp (ψ a P) (h3Act 1 (B a) (Sf a (τ0 f))) (r + 1) qt.1 qt.2 +
          h3Act mOp (ψ a P) (h3Act 1 (B a) (Sf a (τ0 f))) (r + 1) qt.1 qt.2 =
        h3Act 1 (B a) (F a) (r + 1) qt.1 qt.2
      ring) 1 h1Da
  exact fun r qt hqt => (hF_eq r qt hqt).symm

private lemma h3_part4b_descent (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    H3TangentModContract →
    ∀ (ι E_μ : Type) [DecidableEq ι]
      [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (W : Set E_μ) (D_a : Set ℂ) (V : Fin 7 → Set H3ModQ) (V_B : Set H3ModQ) (rZ rTheta : ℝ)
      (pt0 : H3ModPt)
      (Bflat : ι → ι → E_μ → ℂ → F1ZSym)
      (χ χInv : ι → ι → E_μ → ℂ → H3ModQ → H3ModQ)
      (lam J : ι → ι → E_μ → ℂ → H3ModQ → ℂ)
      (ψ : ι → ι → E_μ → ℂ → F1ZSym → F1ZSym)
      (COp : ι → ι → ι → E_μ → F1ZSym)
      (τ0 τ0Inv : ι → ι → H3ModForm → H3ModForm)
      (rootTrans : ι → ι → E_μ → H3ModQ → ℂ),
      IsOpen W → Convex ℝ D_a → (0 : ℂ) ∈ D_a → (1 : ℂ) ∈ D_a →
      (∀ a ∈ D_a, (1 : ℂ) - a ∈ D_a) →
      (∀ n : Fin 7, IsOpen (V n)) → IsOpen V_B →
      IsPreconnected (V 1) → pt0 ∈ h3ConeDom (V 0) →
      (∀ n : Fin 6, V n.castSucc ⊆ V n.succ) → V 6 ⊆ V_B →
      0 < rZ → 0 < rTheta →
      (∀ i j,
        (∀ s ∈ W, ∀ a ∈ D_a, h3IsTangentSkewOp (h3Tube V_B rZ rTheta) (Bflat i j s a)) ∧
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × F1PhasePt => Bflat i j p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((W ×ˢ D_a) ×ˢ h3Tube V_B rZ rTheta)) ∧
        (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
          IsCompact K_μ → K_μ ⊆ W → IsCompact K_a → K_a ⊆ D_a →
          IsCompact K_U → K_U ⊆ h3Tube V_B rZ rTheta →
          ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U
            (fun p => f1ToDrop 1 (Bflat i j p.1 p.2)) M A) ∧
        (∀ s ∈ W, ∀ n : Fin 5,
          h3IsTangentConeFlow D_a (V n.castSucc.castSucc) (V n.succ.castSucc) (V n.succ.succ) V_B
            (Bflat i j s) (χ i j s) (χInv i j s) (lam i j s) (J i j s) ∧
          h3IsTangentConeFlow D_a (V n.castSucc.castSucc) (V n.succ.castSucc) (V n.succ.succ) V_B
            (h3RevOp (Bflat i j s) 1)
            (h3RevChi (χ i j s) (χInv i j s) 1) (h3RevChiInv (χ i j s) (χInv i j s) 1)
            (h3RevLam (χ i j s) (χInv i j s) (lam i j s) 1)
            (h3RevJ (χ i j s) (χInv i j s) (J i j s) 1)) ∧
        (∀ k : Fin 2, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModQ => χ i j p.1.1 p.1.2 p.2 k) ((W ×ˢ D_a) ×ˢ V_B)) ∧
        (∀ k : Fin 2, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModQ => χInv i j p.1.1 p.1.2 p.2 k) ((W ×ˢ D_a) ×ˢ V_B)) ∧
        AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModQ => lam i j p.1.1 p.1.2 p.2) ((W ×ˢ D_a) ×ˢ V_B) ∧
        AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModQ => J i j p.1.1 p.1.2 p.2) ((W ×ˢ D_a) ×ˢ V_B)) →
      (∀ i, ∀ s ∈ W, ∀ a ∈ D_a,
        f1ZEqOn (h3Tube V_B rZ rTheta) (Bflat i i s a) f1ZZero ∧
        (∀ q ∈ V_B, χ i i s a q = q ∧ lam i i s a q = 1 ∧ J i i s a q = 1)) →
      (∀ i j, ∀ s ∈ W, ∀ (n : Fin 6) (mOp : ℤ) (P : F1ZSym),
        f1ZIsAnalytic mOp (h3Tube (V n.succ) rZ rTheta) P →
        (∀ a ∈ D_a, f1ZIsAnalytic mOp (h3Tube (V n.castSucc) rZ rTheta) (ψ i j s a P)) ∧
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => ψ i j s p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
          (D_a ×ˢ h3Tube (V n.castSucc) rZ rTheta)) ∧
        (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ h3Tube (V n.castSucc) rZ rTheta,
          deriv (fun u => ψ i j s u P (mOp - (l : ℤ)) pt.1 pt.2) a =
            f1ZComm 1 mOp (Bflat i j s a) (ψ i j s a P) (mOp - (l : ℤ)) pt.1 pt.2)) →
      (∀ i j k, ∀ s ∈ W,
        f1ZIsAnalytic 0 (h3Tube V_B rZ rTheta) (COp i j k s) ∧
        f1FirstUnitClass (h3Tube V_B rZ rTheta) (COp i j k s) ∧
        f1ZEqOn (h3Tube V_B rZ rTheta)
          (f1ZProd 0 0 (f1ZAdjoint 0 (COp i j k s)) (COp i j k s)) f1ZOne ∧
        f1ZEqOn (h3Tube V_B rZ rTheta)
          (f1ZProd 0 0 (COp i j k s) (f1ZAdjoint 0 (COp i j k s))) f1ZOne ∧
        ∀ (mOp : ℤ) (P : F1ZSym), f1ZIsAnalytic mOp (h3Tube (V 6) rZ rTheta) P →
          f1ZEqOn (h3Tube (V 4) rZ rTheta)
            (ψ i j s 1 (ψ j k s 1 P))
            (f1ZProd mOp 0 (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P))
              (f1ZAdjoint 0 (COp i j k s)))) →
      (∀ i j,
        (∀ n : Fin 7,
          (∀ f g, h3ModEqOn (h3ConeDom (V n)) f g →
            h3ModEqOn (h3ConeDom (V n)) (τ0 i j f) (τ0 i j g) ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0Inv i j f) (τ0Inv i j g)) ∧
          (∀ f g, (∀ qt ∈ h3ConeDom (V n), f 0 qt.1 qt.2 = g 0 qt.1 qt.2) →
            ∀ qt ∈ h3ConeDom (V n), τ0 i j f 0 qt.1 qt.2 = τ0 i j g 0 qt.1 qt.2) ∧
          (∀ f g,
            h3ModEqOn (h3ConeDom (V n)) (τ0 i j (h3ModAdd f g)) (h3ModAdd (τ0 i j f) (τ0 i j g)) ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0Inv i j (h3ModAdd f g))
              (h3ModAdd (τ0Inv i j f) (τ0Inv i j g))) ∧
          (∀ (c : ℂ) f,
            h3ModEqOn (h3ConeDom (V n)) (τ0 i j (h3ModSmul c f)) (h3ModSmul c (τ0 i j f)) ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0Inv i j (h3ModSmul c f))
              (h3ModSmul c (τ0Inv i j f))) ∧
          (∀ d f, h3ModIsAnalytic d (h3ConeDom (V n)) f →
            h3ModIsAnalytic d (h3ConeDom (V n)) (τ0 i j f) ∧
            h3ModIsAnalytic d (h3ConeDom (V n)) (τ0Inv i j f) ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0Inv i j (τ0 i j f)) f ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0 i j (τ0Inv i j f)) f)) ∧
        (∀ s ∈ W, ∀ n : Fin 7, ∀ mOp d P f,
          f1ZIsAnalytic mOp (h3Tube (V n) rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom (V n)) f →
          h3ModEqOn (h3ConeDom (V n)) (τ0 i j (h3Act mOp P f))
            (h3Act mOp (ψ i j s 0 P) (τ0 i j f))) ∧
        (∀ qt ∈ h3ConeDom (V 6), τ0 i j h3ModGen 0 qt.1 qt.2 ≠ 0) ∧
        (∀ f, h3ModEqOn (h3ConeDom (V 6)) (τ0 i i f) f)) →
      (∀ i j, AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => rootTrans i j p.1 p.2) (W ×ˢ V 5)) →
      (∀ i j, ∀ s ∈ W, ∀ q ∈ V 5, rootTrans i j s q ≠ 0) →
      (∀ i, ∀ s ∈ W, ∀ q ∈ V 5, rootTrans i i s q = 1) →
      (∀ i j k, ∀ s ∈ W, ∀ q ∈ V 4,
        rootTrans i j s q * rootTrans j k s (χ i j s 1 q) = rootTrans i k s q) →
      (∀ i j, ∀ s ∈ W,
        let ept0 : ℂ := h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
          (h3ModPiece (τ0 i j h3ModGen) 0) pt0
        ept0 ≠ 0 ∧
        ∀ qt ∈ h3ConeDom (V 5),
          h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
            (h3ModPiece (τ0 i j h3ModGen) 0) qt * rootTrans i j s pt0.1 =
          ept0 * rootTrans i j s qt.1) →
      (∀ i j k, ∀ s ∈ W,
        let eij : ℂ := h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
          (h3ModPiece (τ0 i j h3ModGen) 0) pt0
        let ejk_mov : ℂ := h3HalfFormPull (χ j k s 1) (lam j k s 1) (J j k s 1)
          (h3ModPiece (τ0 j k h3ModGen) 0) (χ i j s 1 pt0.1, lam i j s 1 pt0.1 * pt0.2)
        h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
          (h3ModPiece (τ0 i j (fun r q t =>
            h3HalfFormPull (χ j k s 1) (lam j k s 1) (J j k s 1)
              (h3ModPiece (τ0 j k h3ModGen) r) (q, t))) 0) pt0 = eij * ejk_mov) →
      ∃ (tau tauInv : ι → ι → E_μ → H3ModForm → H3ModForm),
        (∀ s ∈ W,
          (∀ i j d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModIsAnalytic d (h3ConeDom (V 5)) (tau i j s f) ∧
            h3ModIsAnalytic d (h3ConeDom (V 4)) (tau i j s f) ∧
            h3ModIsAnalytic d (h3ConeDom (V 3)) (tauInv i j s f) ∧
            h3ModEqOn (h3ConeDom (V 0)) (tauInv i j s (tau i j s f)) f ∧
            h3ModEqOn (h3ConeDom (V 0)) (tau i j s (tauInv i j s f)) f) ∧
          (∀ i j d c f g, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModIsAnalytic d (h3ConeDom (V 6)) g →
            h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3ModAdd f g))
              (h3ModAdd (tau i j s f) (tau i j s g)) ∧
            h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3ModSmul c f))
              (h3ModSmul c (tau i j s f))) ∧
          (∀ i d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModEqOn (h3ConeDom (V 5)) (tau i i s f) f) ∧
          (∀ i j, ∀ qt ∈ h3ConeDom (V 5), tau i j s h3ModGen 0 qt.1 qt.2 = rootTrans i j s qt.1) ∧
          (∀ i j mOp d P f, f1ZIsAnalytic mOp (h3Tube (V 6) rZ rTheta) P →
            h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3Act mOp P f))
              (h3Act mOp (ψ i j s 1 P) (tau i j s f))) ∧
          (∀ i j k d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModEqOn (h3ConeDom (V 0)) (tau i j s (tau j k s f))
              (h3Act 0 (COp i j k s) (tau i k s f)))) ∧
        (∀ i j d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
          (∀ r : ℕ, AnalyticOnNhd ℂ
            (fun p : E_μ × H3ModPt => tau i j p.1 f r p.2.1 p.2.2) (W ×ˢ h3ConeDom (V 5))) ∧
          (∀ (K_μ : Set E_μ) (K_W : Set H3ModPt),
            IsCompact K_μ → K_μ ⊆ W → IsCompact K_W → K_W ⊆ h3ConeDom (V 5) →
            ∃ M A : ℝ, h3ModHasUniformGevrey K_μ K_W (fun s => tau i j s f) M A)) := by
  rintro ⟨hG1, S, hG2⟩ ι E_μ _ _ _ _ W D_a V V_B rZ rTheta pt0
    Bflat χ χInv lam J ψ COp τ0 τ0Inv rootTrans
    hOW hConv h0Da h1Da hSymDa hOV hOVB hConn1 hpt0 hVsub hV6B hrZ hrT
    hBdata hDiag hψ hC hτ0 hrt_ana hrt_ne hrt_id hrt_coc hRatio hLead
  have hVle : ∀ (m n : Fin 7), m ≤ n → V m ⊆ V n := by
    intro m n hmn
    have hnat : ∀ k : ℕ, ∀ (a b : Fin 7), b.1 = a.1 + k → V a ⊆ V b := by
      intro k; induction k with
      | zero =>
        intro a b hab
        have : a = b := Fin.ext (by omega)
        subst this; exact Set.Subset.rfl
      | succ k ih =>
        intro a b hab
        let mid : Fin 7 := ⟨a.1 + k, by omega⟩
        have h1 : V a ⊆ V mid := ih a mid rfl
        have hlt : a.1 + k < 6 := by omega
        let mid6 : Fin 6 := ⟨a.1 + k, hlt⟩
        have h2 : V mid ⊆ V b := by
          have hm : mid6.castSucc = mid := rfl
          have hb : mid6.succ = b := Fin.ext (by simp [mid6]; omega)
          rw [← hm, ← hb]; exact hVsub mid6
        exact h1.trans h2
    exact hnat (n.1 - m.1) m n (by omega)
  have hVsubB : ∀ n : Fin 7, V n ⊆ V_B := fun n =>
    (hVle n 6 (by omega)).trans hV6B
  let Sf : ι → ι → E_μ → ℂ → H3ModForm → H3ModForm := fun i j s a m =>
    S (Bflat i j s) (χ i j s) (χInv i j s) (lam i j s) (J i j s) m a
  let SRev : ι → ι → E_μ → ℂ → H3ModForm → H3ModForm := fun i j s a m =>
    S (h3RevOp (Bflat i j s) 1) (h3RevChi (χ i j s) (χInv i j s) 1)
      (h3RevChiInv (χ i j s) (χInv i j s) 1) (h3RevLam (χ i j s) (χInv i j s) (lam i j s) 1)
      (h3RevJ (χ i j s) (χInv i j s) (J i j s) 1) m a
  -- Forward G.2 properties at level n : Fin 5 (V0 = V n, V1 = V (n+1), V2 = V (n+2))
  have hFwd : ∀ i j (n : Fin 5),
      let V0 := V n.castSucc.castSucc
      let V1 := V n.succ.castSucc
      let V2 := V n.succ.succ
      (∀ s ∈ W, ∀ (d : ℤ) (m : H3ModForm), h3ModIsAnalytic d (h3ConeDom V2) m →
        h3ModEqOn (h3ConeDom V1) (Sf i j s 0 m) m ∧
        (∀ a ∈ D_a,
          h3ModIsAnalytic d (h3ConeDom V1) (Sf i j s a m) ∧
          (∀ qt ∈ h3ConeDom V1,
            Sf i j s a m 0 qt.1 qt.2 = h3HalfFormPull (χ i j s a) (lam i j s a) (J i j s a)
              (h3ModPiece m 0) qt) ∧
          (∀ r : ℕ, ∀ qt ∈ h3ConeDom V1,
            deriv (fun u => Sf i j s u m r qt.1 qt.2) a =
              h3TangentAct (Bflat i j s a) (Sf i j s a m) r qt.1 qt.2)) ∧
        (∀ F : ℂ → H3ModForm,
          (∀ r : ℕ, ∀ qt ∈ h3ConeDom V1, AnalyticOnNhd ℂ (fun u => F u r qt.1 qt.2) D_a) →
          (∀ a ∈ D_a, h3ModIsAnalytic d (h3ConeDom V1) (F a)) →
          h3ModEqOn (h3ConeDom V1) (F 0) m →
          (∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ h3ConeDom V1,
            deriv (fun u => F u r qt.1 qt.2) a = h3TangentAct (Bflat i j s a) (F a) r qt.1 qt.2) →
          ∀ a ∈ D_a, h3ModEqOn (h3ConeDom V1) (F a) (Sf i j s a m))) ∧
      (∀ s ∈ W, ∀ a ∈ D_a, ∀ (d : ℤ) (c : ℂ) (m₁ m₂ : H3ModForm),
        h3ModIsAnalytic d (h3ConeDom V2) m₁ → h3ModIsAnalytic d (h3ConeDom V2) m₂ →
        h3ModEqOn (h3ConeDom V1) (Sf i j s a (h3ModAdd m₁ m₂))
          (h3ModAdd (Sf i j s a m₁) (Sf i j s a m₂)) ∧
        h3ModEqOn (h3ConeDom V1) (Sf i j s a (h3ModSmul c m₁))
          (h3ModSmul c (Sf i j s a m₁))) ∧
      (∀ s ∈ W, ∀ (d : ℤ) (m0 : H3ModForm), h3ModIsAnalytic d (h3ConeDom V2) m0 →
        ∀ r : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × H3ModPt => Sf i j s p.1 m0 r p.2.1 p.2.2)
          (D_a ×ˢ h3ConeDom V1)) ∧
      (∀ s ∈ W, ∀ (d : ℤ) (m : H3ModForm), h3ModIsAnalytic d (h3ConeDom V2) m →
        h3ModIsAnalytic d (h3ConeDom V1) (SRev i j s 1 m) ∧
        h3ModEqOn (h3ConeDom V0) (SRev i j s 1 (Sf i j s 1 m)) m ∧
        h3ModEqOn (h3ConeDom V0) (Sf i j s 1 (SRev i j s 1 m)) m) ∧
      (∀ s ∈ W, ∀ (V_loc : Set H3ModQ) (m₁ m₂ : H3ModForm),
        IsOpen V_loc → V_loc ⊆ V2 →
        h3ModEqOn (h3ConeDom V_loc) m₁ m₂ →
        ∀ qt ∈ h3ConeDom V1, χ i j s 1 qt.1 ∈ V_loc →
          ∀ r : ℕ, Sf i j s 1 m₁ r qt.1 qt.2 = Sf i j s 1 m₂ r qt.1 qt.2) := by
    intro i j n
    have hbd := hBdata i j
    have hcall := hG2 E_μ W D_a (V n.castSucc.castSucc) (V n.succ.castSucc) (V n.succ.succ) V_B
      rZ rTheta (Bflat i j) (χ i j) (χInv i j) (lam i j) (J i j) hOW hConv hrZ hrT
      hbd.1 hbd.2.1 hbd.2.2.1 (fun s hs => (hbd.2.2.2.1 s hs n).1)
      hbd.2.2.2.2.1 hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2
    refine ⟨hcall.1, hcall.2.1, ?_, fun s hs d m hm => hcall.2.2.2.2.1 s hs 1 h1Da d m hm,
      fun s hs => hcall.2.2.2.2.2.2 s hs 1 h1Da⟩
    intro s hs d m0 hm0 r p hp
    have hjnt := (hcall.2.2.1 d (fun _ => m0) (fun _ _ => hm0)
      (fun r' q hq => (hm0.2.2.2.1 r').1 q.2 hq.2 |>.comp analyticAt_snd)
      (fun K_μ K_W2 _ _ hKW2 hKW2sub => by
        obtain ⟨M, A, hM, hA, hG⟩ := hm0.2.2.2.2 K_W2 hKW2 hKW2sub
        exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hG⟩⟩)).1 r
    have hmap : AnalyticAt ℂ (fun x : ℂ × H3ModPt => ((s, x.1), x.2)) p :=
      (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
    exact AnalyticAt.comp (f := fun x : ℂ × H3ModPt => ((s, x.1), x.2))
      (hjnt ((s, p.1), p.2) ⟨⟨hs, hp.1⟩, hp.2⟩) hmap
  -- Reverse G.2 linearity & locality at fixed s ∈ W via constant-in-ℂ parameter instantiation.
  have hRevProps : ∀ i j (n : Fin 5) (s : E_μ), s ∈ W →
      let V1 := V n.succ.castSucc
      let V2 := V n.succ.succ
      (∀ (d : ℤ) (c : ℂ) (m₁ : H3ModForm),
        h3ModIsAnalytic d (h3ConeDom V2) m₁ →
        h3ModEqOn (h3ConeDom V1) (SRev i j s 1 (h3ModSmul c m₁))
          (h3ModSmul c (SRev i j s 1 m₁))) ∧
      (∀ (V_loc : Set H3ModQ) (m₁ m₂ : H3ModForm),
        IsOpen V_loc → V_loc ⊆ V2 →
        h3ModEqOn (h3ConeDom V_loc) m₁ m₂ →
        ∀ qt ∈ h3ConeDom V1, h3RevChi (χ i j s) (χInv i j s) 1 1 qt.1 ∈ V_loc →
          ∀ r : ℕ, SRev i j s 1 m₁ r qt.1 qt.2 = SRev i j s 1 m₂ r qt.1 qt.2) := by
    intro i j n s hs
    have hbd := hBdata i j
    have hfl := (hbd.2.2.2.1 s hs n).2
    have hrev_skew : ∀ x : ℂ, x ∈ (Set.univ : Set ℂ) → ∀ a ∈ D_a,
        h3IsTangentSkewOp (h3Tube V_B rZ rTheta) (h3RevOp (Bflat i j s) 1 a) := by
      intro _ _ a ha
      have hB := hbd.1 s hs (1 - a) (hSymDa a ha)
      refine ⟨h3_f1ZIsAnalytic_smul (-1) hB.1, ?_, ?_⟩
      · intro d q hq
        simp only [h3RevOp]
        rw [h3_f1ZAdjoint_smul (-1) hB.1 d q hq]
        simp only [f1ZSmul]
        rw [hB.2.1 d q hq]; simp [f1ZSmul]
      · intro pt hpt
        simp only [h3RevOp, f1Principal, f1ZSmul]
        rw [show Bflat i j s (1 - a) 1 pt.1 pt.2 = 0 from hB.2.2 pt hpt, mul_zero]
    have hrev_ana : ∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (ℂ × ℂ) × F1PhasePt =>
          h3RevOp (Bflat i j s) 1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        (((Set.univ : Set ℂ) ×ˢ D_a) ×ˢ h3Tube V_B rZ rTheta) := by
      intro l p hp
      have hflip : AnalyticAt ℂ (fun x : (ℂ × ℂ) × F1PhasePt => ((s, 1 - x.1.2), x.2)) p :=
        (analyticAt_const.prod (analyticAt_const.sub (analyticAt_snd.comp analyticAt_fst))).prod
          analyticAt_snd
      have hp' : ((s, 1 - p.1.2), p.2) ∈ (W ×ˢ D_a) ×ˢ h3Tube V_B rZ rTheta :=
        ⟨⟨hs, hSymDa _ hp.1.2⟩, hp.2⟩
      exact analyticAt_const.mul
        (AnalyticAt.comp (f := fun x : (ℂ × ℂ) × F1PhasePt => ((s, 1 - x.1.2), x.2))
          (hbd.2.1 l _ hp') hflip)
    have hrev_gev : ∀ (K_μ : Set ℂ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
        IsCompact K_μ → K_μ ⊆ Set.univ → IsCompact K_a → K_a ⊆ D_a →
        IsCompact K_U → K_U ⊆ h3Tube V_B rZ rTheta →
        ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U
          (fun p => f1ToDrop 1 (h3RevOp (Bflat i j s) 1 p.2)) M A := by
      intro K_μ K_a K_U _ _ hKa hKaD hKU hKUB
      have hKa' : IsCompact ((fun a : ℂ => 1 - a) '' K_a) :=
        hKa.image (continuous_const.sub continuous_id)
      have hKa'D : ((fun a : ℂ => 1 - a) '' K_a) ⊆ D_a := by
        rintro _ ⟨a, ha, rfl⟩; exact hSymDa a (hKaD ha)
      obtain ⟨M, A, hM, hA, hG⟩ := hbd.2.2.1 {s} _ K_U isCompact_singleton
        (Set.singleton_subset_iff.mpr hs) hKa' hKa'D hKU hKUB
      refine ⟨M, A, hM, hA, fun p hp => ⟨hM, hA, fun r q hq => ?_⟩⟩
      have hgp := (hG (s, 1 - p.2) ⟨rfl, ⟨p.2, hp.2, rfl⟩⟩).2.2 r q hq
      simpa [h3RevOp, f1ToDrop, f1ZSmul] using hgp
    have hproj : ∀ (p : (ℂ × ℂ) × H3ModQ),
        AnalyticAt ℂ (fun x : (ℂ × ℂ) × H3ModQ => (x.1.2, x.2)) p := fun _ =>
      (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
    have hcall := hG2 ℂ Set.univ D_a (V n.castSucc.castSucc) (V n.succ.castSucc) (V n.succ.succ) V_B
      rZ rTheta (fun _ => h3RevOp (Bflat i j s) 1)
      (fun _ => h3RevChi (χ i j s) (χInv i j s) 1)
      (fun _ => h3RevChiInv (χ i j s) (χInv i j s) 1)
      (fun _ => h3RevLam (χ i j s) (χInv i j s) (lam i j s) 1)
      (fun _ => h3RevJ (χ i j s) (χInv i j s) (J i j s) 1)
      isOpen_univ hConv hrZ hrT hrev_skew hrev_ana hrev_gev (fun _ _ => hfl)
      (fun k p hp => AnalyticAt.comp (f := fun x : (ℂ × ℂ) × H3ModQ => (x.1.2, x.2))
        (hfl.2.2.2.2.2.2.2.2.2.2.1 k (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) (hproj p))
      (fun k p hp => AnalyticAt.comp (f := fun x : (ℂ × ℂ) × H3ModQ => (x.1.2, x.2))
        (hfl.2.2.2.2.2.2.2.2.2.2.2.1 k (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) (hproj p))
      (fun p hp => AnalyticAt.comp (f := fun x : (ℂ × ℂ) × H3ModQ => (x.1.2, x.2))
        (hfl.2.2.2.2.2.2.2.2.2.2.2.2.1 (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) (hproj p))
      (fun p hp => AnalyticAt.comp (f := fun x : (ℂ × ℂ) × H3ModQ => (x.1.2, x.2))
        (hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) (hproj p))
    exact ⟨fun d c m₁ hm₁ => (hcall.2.1 0 trivial 1 h1Da d c m₁ m₁ hm₁ hm₁).2,
      fun V_loc m₁ m₂ hOVl hVlsub heq qt hqt hχ r =>
        hcall.2.2.2.2.2.2 0 trivial 1 h1Da V_loc m₁ m₂ hOVl hVlsub heq qt hqt hχ r⟩
  -- Congruence shortcuts for Sf (V(n+2) → V(n+1), and V(n+1) → V(n)) and SRev (V(n+2) → V(n+1))
  have hSf_congr : ∀ i j (n : Fin 5) (s : E_μ), s ∈ W → ∀ m₁ m₂,
      h3ModEqOn (h3ConeDom (V n.succ.succ)) m₁ m₂ →
      h3ModEqOn (h3ConeDom (V n.succ.castSucc)) (Sf i j s 1 m₁) (Sf i j s 1 m₂) := by
    intro i j n s hs m₁ m₂ heq r qt hqt
    have hfl := ((hBdata i j).2.2.2.1 s hs n).1
    have hχ : χ i j s 1 qt.1 ∈ V n.succ.succ :=
      (hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Da qt.1 hqt.1).1
    exact (hFwd i j n).2.2.2.2 s hs (V n.succ.succ) m₁ m₂ (hOV _) Set.Subset.rfl heq qt hqt hχ r
  have hSf_congr0 : ∀ i j (n : Fin 5) (s : E_μ), s ∈ W → ∀ m₁ m₂,
      h3ModEqOn (h3ConeDom (V n.succ.castSucc)) m₁ m₂ →
      h3ModEqOn (h3ConeDom (V n.castSucc.castSucc)) (Sf i j s 1 m₁) (Sf i j s 1 m₂) := by
    intro i j n s hs m₁ m₂ heq r qt hqt
    have hfl := ((hBdata i j).2.2.2.1 s hs n).1
    have hχ : χ i j s 1 qt.1 ∈ V n.succ.castSucc :=
      (hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Da qt.1 hqt.1).1
    have hqt1 : qt ∈ h3ConeDom (V n.succ.castSucc) :=
      ⟨hVle _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega) hqt.1, hqt.2⟩
    exact (hFwd i j n).2.2.2.2 s hs (V n.succ.castSucc) m₁ m₂ (hOV _)
      (hVle _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)) heq qt hqt1 hχ r
  have hSRev_congr : ∀ i j (n : Fin 5) (s : E_μ), s ∈ W → ∀ m₁ m₂,
      h3ModEqOn (h3ConeDom (V n.succ.succ)) m₁ m₂ →
      h3ModEqOn (h3ConeDom (V n.succ.castSucc)) (SRev i j s 1 m₁) (SRev i j s 1 m₂) := by
    intro i j n s hs m₁ m₂ heq r qt hqt
    have hfl := ((hBdata i j).2.2.2.1 s hs n).2
    have hχ : h3RevChi (χ i j s) (χInv i j s) 1 1 qt.1 ∈ V n.succ.succ :=
      (hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Da qt.1 hqt.1).1
    exact (hRevProps i j n s hs).2 (V n.succ.succ) m₁ m₂ (hOV _) Set.Subset.rfl heq qt hqt hχ r
  -- Define normalized tau and tauInv
  let eLead : ι → ι → E_μ → ℂ := fun i j s =>
    h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1) (h3ModPiece (τ0 i j h3ModGen) 0) pt0
  have heLead_ne : ∀ i j, ∀ s ∈ W, eLead i j s ≠ 0 := fun i j s hs => (hRatio i j s hs).1
  have heLead_diag : ∀ i, ∀ s ∈ W, eLead i i s = 1 := by
    intro i s hs
    have hdg := (hDiag i s hs 1 h1Da).2 pt0.1 (hVsubB 0 hpt0.1)
    have hτ := (hτ0 i i).2.2.2 h3ModGen 0 pt0 ⟨hVle 0 6 (by omega) hpt0.1, hpt0.2⟩
    simp only [eLead, h3HalfFormPull, h3ModPiece, hdg.1, hdg.2.1, hdg.2.2, one_mul, hτ, h3ModGen,
      ↓reduceIte]
  let tau : ι → ι → E_μ → H3ModForm → H3ModForm := fun i j s f =>
    h3ModSmul (rootTrans i j s pt0.1 / eLead i j s) (Sf i j s 1 (τ0 i j f))
  let tauInv : ι → ι → E_μ → H3ModForm → H3ModForm := fun i j s f =>
    h3ModSmul (eLead i j s / rootTrans i j s pt0.1) (τ0Inv i j (SRev i j s 1 f))
  -- General level-n semilinearity for tau i j s (maps V (n+2) → V (n+1))
  have htau_semi : ∀ (i j : ι) (n : Fin 5) (s : E_μ), s ∈ W → ∀ (mOp d : ℤ) (P : F1ZSym) (f : H3ModForm),
      f1ZIsAnalytic mOp (h3Tube (V n.succ.succ) rZ rTheta) P →
      h3ModIsAnalytic d (h3ConeDom (V n.succ.succ)) f →
      h3ModEqOn (h3ConeDom (V n.succ.castSucc)) (tau i j s (h3Act mOp P f))
        (h3Act mOp (ψ i j s 1 P) (tau i j s f)) := by
    intro i j n s hs mOp d P f hP hf
    have hODa : IsOpen D_a := ((hBdata i j).2.2.2.1 s hs 0).1.1
    have hB_skew : ∀ a ∈ D_a, h3IsTangentSkewOp (h3Tube (V n.succ.castSucc) rZ rTheta) (Bflat i j s a) := by
      intro a ha
      have hB := (hBdata i j).1 s hs a ha
      have hsub : h3Tube (V n.succ.castSucc) rZ rTheta ⊆ h3Tube V_B rZ rTheta :=
        fun pt hpt => ⟨hpt.1, hVsubB _ hpt.2.1, hpt.2.2⟩
      exact ⟨h3_f1ZIsAnalytic_tube_mono (hOV _) (hVsubB _) hB.1,
        fun deg q hq => hB.2.1 deg q (hsub hq),
        fun pt hpt => hB.2.2 pt ⟨hsub hpt.1, hpt.2⟩⟩
    have hψn := hψ i j s hs n.succ mOp P hP
    have hτf : h3ModIsAnalytic d (h3ConeDom (V n.succ.succ)) (τ0 i j f) :=
      ((hτ0 i j).1 n.succ.succ).2.2.2.2 d f hf |>.1
    have hG1_V2 := hG1 (V n.succ.succ) rZ rTheta (hOV _) hrZ hrT
    have hact_ana : h3ModIsAnalytic (mOp + d) (h3ConeDom (V n.succ.succ)) (h3Act mOp P f) :=
      hG1_V2.1 mOp d P f hP hf
    have hτact_ana : h3ModIsAnalytic (mOp + d) (h3ConeDom (V n.succ.succ)) (τ0 i j (h3Act mOp P f)) :=
      ((hτ0 i j).1 n.succ.succ).2.2.2.2 (mOp + d) _ hact_ana |>.1
    have hFwd_τf := (hFwd i j n).1 s hs d (τ0 i j f) hτf
    have hFwd_τact := (hFwd i j n).1 s hs (mOp + d) (τ0 i j (h3Act mOp P f)) hτact_ana
    have hSf_semi := h3_part4b_semilin hF1 hODa h1Da (hOV _) (hOV _)
      (hVle n.succ.castSucc n.succ.succ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)) hrZ hrT
      (hG1 (V n.succ.castSucc) rZ rTheta (hOV _) hrZ hrT)
      hB_skew hψn.1 hψn.2.1 hψn.2.2
      hFwd_τf.1 (fun a ha => (hFwd_τf.2.1 a ha).1)
      ((hFwd i j n).2.2.1 s hs d (τ0 i j f) hτf)
      (fun a ha => (hFwd_τf.2.1 a ha).2.2)
      ((hτ0 i j).2.1 s hs n.succ.castSucc mOp d P f
        (h3_f1ZIsAnalytic_tube_mono (hOV _)
          (hVle n.succ.castSucc n.succ.succ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)) hP)
        (h3_modIsAnalytic_mono (hOV _)
          (hVle n.succ.castSucc n.succ.succ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)) hf))
      hFwd_τact.2.2
    intro r qt hqt
    simp only [tau, h3ModSmul]
    rw [hSf_semi r qt hqt, h3_act_smul_right]
  refine ⟨tau, tauInv, fun s hs => ?_, ?_⟩
  · have hpt0_5V : pt0.1 ∈ V 5 := hVle 0 5 (by omega) hpt0.1
    have h1 : ∀ i j d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
        h3ModIsAnalytic d (h3ConeDom (V 5)) (tau i j s f) ∧
        h3ModIsAnalytic d (h3ConeDom (V 4)) (tau i j s f) ∧
        h3ModIsAnalytic d (h3ConeDom (V 3)) (tauInv i j s f) ∧
        h3ModEqOn (h3ConeDom (V 0)) (tauInv i j s (tau i j s f)) f ∧
        h3ModEqOn (h3ConeDom (V 0)) (tau i j s (tauInv i j s f)) f := by
      intro i j d f hf6
      have hc_ne : rootTrans i j s pt0.1 ≠ 0 := hrt_ne i j s hs pt0.1 hpt0_5V
      have he_ne : eLead i j s ≠ 0 := heLead_ne i j s hs
      have hτf6 := ((hτ0 i j).1 6).2.2.2.2 d f hf6 |>.1
      have hSf5 := ((hFwd i j 4).1 s hs d _ hτf6).2.1 1 h1Da |>.1
      have htau5 : h3ModIsAnalytic d (h3ConeDom (V 5)) (tau i j s f) := h3_modIsAnalytic_smul _ hSf5
      have htau4 : h3ModIsAnalytic d (h3ConeDom (V 4)) (tau i j s f) :=
        h3_modIsAnalytic_mono (hOV 4) (hVle 4 5 (by omega)) htau5
      have hSRev5 : h3ModIsAnalytic d (h3ConeDom (V 5)) (SRev i j s 1 f) :=
        ((hFwd i j 4).2.2.2.1 s hs d f hf6).1
      have hSRev3 := h3_modIsAnalytic_mono (hOV 3) (hVle 3 5 (by omega)) hSRev5
      have htauInv3 : h3ModIsAnalytic d (h3ConeDom (V 3)) (tauInv i j s f) :=
        h3_modIsAnalytic_smul _ (((hτ0 i j).1 3).2.2.2.2 d _ hSRev3).2.1
      refine ⟨htau5, htau4, htauInv3, ?_, ?_⟩
      · -- tauInv (tau f) = f on V 0
        have hSf2 := h3_modIsAnalytic_mono (hOV 2) (hVle 2 5 (by omega)) hSf5
        have hrev_smul := (hRevProps i j 0 s hs).1 d (rootTrans i j s pt0.1 / eLead i j s) _ hSf2
        have hτf2 := h3_modIsAnalytic_mono (hOV 2) (hVle 2 6 (by omega)) hτf6
        have hrev_id := ((hFwd i j 0).2.2.2.1 s hs d _ hτf2).2.1
        have hcomb : h3ModEqOn (h3ConeDom (V 0)) (SRev i j s 1 (tau i j s f))
            (h3ModSmul (rootTrans i j s pt0.1 / eLead i j s) (τ0 i j f)) := fun r qt hqt => by
          have hqt1 : qt ∈ h3ConeDom (V 1) := ⟨hVle 0 1 (by omega) hqt.1, hqt.2⟩
          rw [hrev_smul r qt hqt1]; simp only [h3ModSmul]; rw [hrev_id r qt hqt]
        have hf0 := h3_modIsAnalytic_mono (hOV 0) (hVle 0 6 (by omega)) hf6
        intro r qt hqt
        simp only [tauInv, h3ModSmul]
        rw [(((hτ0 i j).1 0).1 _ _ hcomb).2 r qt hqt,
          (((hτ0 i j).1 0).2.2.2.1 _ _).2 r qt hqt]
        simp only [h3ModSmul]
        rw [(((hτ0 i j).1 0).2.2.2.2 d f hf0).2.2.1 r qt hqt]
        field_simp [hc_ne, he_ne]
      · -- tau (tauInv f) = f on V 0
        have hSRev2 := h3_modIsAnalytic_mono (hOV 2) (hVle 2 5 (by omega)) hSRev5
        have hτ_eq2 : h3ModEqOn (h3ConeDom (V 2)) (τ0 i j (tauInv i j s f))
            (h3ModSmul (eLead i j s / rootTrans i j s pt0.1) (SRev i j s 1 f)) := fun r qt hqt => by
          rw [(((hτ0 i j).1 2).2.2.2.1 _ _).1 r qt hqt]
          simp only [h3ModSmul]
          rw [(((hτ0 i j).1 2).2.2.2.2 d _ hSRev2).2.2.2 r qt hqt]
        have hSf_c := hSf_congr i j 0 s hs _ _ hτ_eq2
        have hSf_smul := ((hFwd i j 0).2.1 s hs 1 h1Da d (eLead i j s / rootTrans i j s pt0.1)
          (SRev i j s 1 f) (SRev i j s 1 f) hSRev2 hSRev2).2
        have hf2 := h3_modIsAnalytic_mono (hOV 2) (hVle 2 6 (by omega)) hf6
        have hSf_id := ((hFwd i j 0).2.2.2.1 s hs d f hf2).2.2
        intro r qt hqt
        have hqt1 : qt ∈ h3ConeDom (V 1) := ⟨hVle 0 1 (by omega) hqt.1, hqt.2⟩
        simp only [tau, h3ModSmul]
        rw [hSf_c r qt hqt1, hSf_smul r qt hqt1]
        simp only [h3ModSmul]
        rw [hSf_id r qt hqt]
        field_simp [hc_ne, he_ne]
    have h2 : ∀ i j d c f g, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
        h3ModIsAnalytic d (h3ConeDom (V 6)) g →
        h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3ModAdd f g))
          (h3ModAdd (tau i j s f) (tau i j s g)) ∧
        h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3ModSmul c f))
          (h3ModSmul c (tau i j s f)) := by
      intro i j d c f g hf6 hg6
      have hτf6 := (((hτ0 i j).1 6).2.2.2.2 d f hf6).1
      have hτg6 := (((hτ0 i j).1 6).2.2.2.2 d g hg6).1
      have hlin := (hFwd i j 4).2.1 s hs 1 h1Da d c (τ0 i j f) (τ0 i j g) hτf6 hτg6
      refine ⟨fun r qt hqt => ?_, fun r qt hqt => ?_⟩
      · simp only [tau, h3ModSmul, h3ModAdd]
        rw [hSf_congr i j 4 s hs _ _ (((hτ0 i j).1 6).2.2.1 f g).1 r qt hqt, hlin.1 r qt hqt]
        simp only [h3ModAdd]; ring
      · simp only [tau, h3ModSmul]
        rw [hSf_congr i j 4 s hs _ _ (((hτ0 i j).1 6).2.2.2.1 c f).1 r qt hqt, hlin.2 r qt hqt]
        simp only [h3ModSmul]; ring
    have h3 : ∀ i d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
        h3ModEqOn (h3ConeDom (V 5)) (tau i i s f) f := by
      intro i d f hf6
      have hSf_c := hSf_congr i i 4 s hs _ _ ((hτ0 i i).2.2.2 f)
      have hf5 := h3_modIsAnalytic_mono (hOV 5) (hVle 5 6 (by omega)) hf6
      have hSf_id : h3ModEqOn (h3ConeDom (V 5)) (Sf i i s 1 f) f := by
        have huniq := ((hFwd i i 4).1 s hs d f hf6).2.2 (fun _ => f)
          (fun _ _ _ => analyticOnNhd_const) (fun _ _ => hf5) (fun _ _ _ => rfl)
          (fun a ha r qt hqt => by
            rw [deriv_const]
            have hB0 : f1ZEqOn (h3Tube (V 5) rZ rTheta) (Bflat i i s a) f1ZZero :=
              fun deg q hq => (hDiag i s hs a ha).1 deg q ⟨hq.1, hVsubB 5 hq.2.1, hq.2.2⟩
            have hact0 := (hG1 (V 5) rZ rTheta (hOV 5) hrZ hrT).2.1 1 _ _ f f hB0
              (fun _ _ _ => rfl) (r + 1) qt hqt
            change 0 = h3Act 1 (Bflat i i s a) f (r + 1) qt.1 qt.2
            rw [hact0, h3_act_f1ZZero]) 1 h1Da
        exact fun r qt hqt => (huniq r qt hqt).symm
      intro r qt hqt
      simp only [tau, h3ModSmul, hrt_id i s hs pt0.1 hpt0_5V, heLead_diag i s hs, div_one, one_mul]
      rw [hSf_c r qt hqt, hSf_id r qt hqt]
    have h4 : ∀ i j, ∀ qt ∈ h3ConeDom (V 5), tau i j s h3ModGen 0 qt.1 qt.2 = rootTrans i j s qt.1 := by
      intro i j qt hqt
      have hτgen := (((hτ0 i j).1 6).2.2.2.2 0 h3ModGen (h3_modGen_analytic (hOV 6))).1
      have hlead := (((hFwd i j 4).1 s hs 0 _ hτgen).2.1 1 h1Da).2.1 qt hqt
      have hrat := (hRatio i j s hs).2 qt hqt
      have he_ne := heLead_ne i j s hs
      simp only [tau, h3ModSmul]
      rw [hlead]
      have hmul : (rootTrans i j s pt0.1 / eLead i j s) *
          h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1) (h3ModPiece (τ0 i j h3ModGen) 0) qt *
          eLead i j s = rootTrans i j s qt.1 * eLead i j s := by
        calc
          (rootTrans i j s pt0.1 / eLead i j s) *
              h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1) (h3ModPiece (τ0 i j h3ModGen) 0) qt *
              eLead i j s
            = h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1) (h3ModPiece (τ0 i j h3ModGen) 0) qt *
                rootTrans i j s pt0.1 := by field_simp [he_ne]
          _ = eLead i j s * rootTrans i j s qt.1 := hrat
          _ = rootTrans i j s qt.1 * eLead i j s := by ring
      exact mul_right_cancel₀ he_ne hmul
    have h5 : ∀ i j mOp d P f, f1ZIsAnalytic mOp (h3Tube (V 6) rZ rTheta) P →
        h3ModIsAnalytic d (h3ConeDom (V 6)) f →
        h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3Act mOp P f))
          (h3Act mOp (ψ i j s 1 P) (tau i j s f)) :=
      fun i j mOp d P f hP hf => htau_semi i j 4 s hs mOp d P f hP hf
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    -- (6) Associator cocycle descent τ_{ij} ∘ τ_{jk} = C_{ijk} · τ_{ik} on V 0 via Schur's lemma
    intro i j k d f hf6
    have hCdata := hC i j k s hs
    have hCstar_ana : f1ZIsAnalytic 0 (h3Tube V_B rZ rTheta) (f1ZAdjoint 0 (COp i j k s)) :=
      h3_f1ZIsAnalytic_adjoint hF1 hCdata.1
    let w : H3ModForm → H3ModForm := fun g =>
      h3Act 0 (f1ZAdjoint 0 (COp i j k s)) (tau i j s (tau j k s g))
    let E : H3ModForm → H3ModForm := fun g => tauInv i k s (w g)
    have hτ_jk_ana : ∀ (d' : ℤ) (g : H3ModForm), h3ModIsAnalytic d' (h3ConeDom (V 6)) g →
        h3ModIsAnalytic d' (h3ConeDom (V 5)) (tau j k s g) := fun d' g hg => (h1 j k d' g hg).1
    have hτ_ij_jk_ana : ∀ (d' : ℤ) (g : H3ModForm), h3ModIsAnalytic d' (h3ConeDom (V 6)) g →
        h3ModIsAnalytic d' (h3ConeDom (V 4)) (tau i j s (tau j k s g)) := by
      intro d' g hg
      have hτ5 := (((hτ0 i j).1 5).2.2.2.2 d' _ (hτ_jk_ana d' g hg)).1
      exact h3_modIsAnalytic_smul _ ((((hFwd i j 3).1 s hs d' _ hτ5).2.1 1 h1Da).1)
    have hw_ana : ∀ (d' : ℤ) (g : H3ModForm), h3ModIsAnalytic d' (h3ConeDom (V 6)) g →
        h3ModIsAnalytic d' (h3ConeDom (V 4)) (w g) := by
      intro d' g hg
      have hact := (hG1 (V 4) rZ rTheta (hOV 4) hrZ hrT).1 0 d' _ _
        (h3_f1ZIsAnalytic_tube_mono (hOV 4) (hVsubB 4) hCstar_ana) (hτ_ij_jk_ana d' g hg)
      simpa only [zero_add] using hact
    have hE_ana3 : ∀ (d' : ℤ) (g : H3ModForm), h3ModIsAnalytic d' (h3ConeDom (V 6)) g →
        h3ModIsAnalytic d' (h3ConeDom (V 3)) (E g) := by
      intro d' g hg
      have hSRev3 := ((hFwd i k 2).2.2.2.1 s hs d' _ (hw_ana d' g hg)).1
      exact h3_modIsAnalytic_smul _ ((((hτ0 i k).1 3).2.2.2.2 d' _ hSRev3).2.1)
    -- tau i k s (E g) = w g on V 2
    have htau_ik_E : ∀ (d' : ℤ) (g : H3ModForm), h3ModIsAnalytic d' (h3ConeDom (V 6)) g →
        h3ModEqOn (h3ConeDom (V 2)) (tau i k s (E g)) (w g) := by
      intro d' g hg
      have hc_ne := hrt_ne i k s hs pt0.1 hpt0_5V
      have he_ne := heLead_ne i k s hs
      have hwg4 := hw_ana d' g hg
      have hSRev3 := ((hFwd i k 2).2.2.2.1 s hs d' _ hwg4).1
      have hτ_eq3 : h3ModEqOn (h3ConeDom (V 3)) (τ0 i k (E g))
          (h3ModSmul (eLead i k s / rootTrans i k s pt0.1) (SRev i k s 1 (w g))) := fun r qt hqt => by
        rw [(((hτ0 i k).1 3).2.2.2.1 _ _).1 r qt hqt]
        simp only [h3ModSmul]
        rw [(((hτ0 i k).1 3).2.2.2.2 d' _ hSRev3).2.2.2 r qt hqt]
      have hSf_c := hSf_congr i k 1 s hs _ _ hτ_eq3
      have hSf_smul := ((hFwd i k 1).2.1 s hs 1 h1Da d' (eLead i k s / rootTrans i k s pt0.1)
        (SRev i k s 1 (w g)) (SRev i k s 1 (w g)) hSRev3 hSRev3).2
      have hSf_id := ((hFwd i k 2).2.2.2.1 s hs d' _ hwg4).2.2
      intro r qt hqt
      simp only [tau, h3ModSmul]
      rw [hSf_c r qt hqt, hSf_smul r qt hqt]
      simp only [h3ModSmul]
      rw [hSf_id r qt hqt]
      field_simp [hc_ne, he_ne]
    -- tauInv i k s (tau i k s g) = g on V 1 for g analytic on V 3
    have htauInv_ik_tau : ∀ (d' : ℤ) (g : H3ModForm), h3ModIsAnalytic d' (h3ConeDom (V 3)) g →
        h3ModEqOn (h3ConeDom (V 1)) (tauInv i k s (tau i k s g)) g := by
      intro d' g hg3
      have hc_ne := hrt_ne i k s hs pt0.1 hpt0_5V
      have he_ne := heLead_ne i k s hs
      have hτg3 := (((hτ0 i k).1 3).2.2.2.2 d' g hg3).1
      have hSf2 := (((hFwd i k 1).1 s hs d' _ hτg3).2.1 1 h1Da).1
      have hrev_smul := (hRevProps i k 0 s hs).1 d' (rootTrans i k s pt0.1 / eLead i k s) _ hSf2
      have hrev_id := ((hFwd i k 1).2.2.2.1 s hs d' _ hτg3).2.1
      have hcomb : h3ModEqOn (h3ConeDom (V 1)) (SRev i k s 1 (tau i k s g))
          (h3ModSmul (rootTrans i k s pt0.1 / eLead i k s) (τ0 i k g)) := fun r qt hqt => by
        rw [hrev_smul r qt hqt]; simp only [h3ModSmul]; rw [hrev_id r qt hqt]
      have hg1 := h3_modIsAnalytic_mono (hOV 1) (hVle 1 3 (by omega)) hg3
      intro r qt hqt
      simp only [tauInv, h3ModSmul]
      rw [(((hτ0 i k).1 1).1 _ _ hcomb).2 r qt hqt,
        (((hτ0 i k).1 1).2.2.2.1 _ _).2 r qt hqt]
      simp only [h3ModSmul]
      rw [(((hτ0 i k).1 1).2.2.2.2 d' g hg1).2.2.1 r qt hqt]
      field_simp [hc_ne, he_ne]
    -- Congruence of E from V 6 to V 1
    have hE_cong : ∀ g1 g2, h3ModEqOn (h3ConeDom (V 6)) g1 g2 →
        h3ModEqOn (h3ConeDom (V 1)) (E g1) (E g2) := by
      intro g1 g2 heq
      have hjk : h3ModEqOn (h3ConeDom (V 5)) (tau j k s g1) (tau j k s g2) := fun r qt hqt => by
        simp only [tau, h3ModSmul]
        rw [hSf_congr j k 4 s hs _ _ ((((hτ0 j k).1 6).1 g1 g2 heq).1) r qt hqt]
      have hij : h3ModEqOn (h3ConeDom (V 4)) (tau i j s (tau j k s g1)) (tau i j s (tau j k s g2)) :=
        fun r qt hqt => by
          simp only [tau, h3ModSmul]
          rw [hSf_congr i j 3 s hs _ _ ((((hτ0 i j).1 5).1 _ _ hjk).1) r qt hqt]
      have hw_eq : h3ModEqOn (h3ConeDom (V 4)) (w g1) (w g2) :=
        h3_act_congr_right (h3_isOpen_coneDom (hOV 4)) 0 _ hij
      have hsr : h3ModEqOn (h3ConeDom (V 3)) (SRev i k s 1 (w g1)) (SRev i k s 1 (w g2)) :=
        hSRev_congr i k 2 s hs _ _ hw_eq
      intro r qt hqt
      have hqt3 : qt ∈ h3ConeDom (V 3) := ⟨hVle 1 3 (by omega) hqt.1, hqt.2⟩
      simp only [E, tauInv, h3ModSmul]
      rw [(((hτ0 i k).1 3).1 _ _ hsr).2 r qt hqt3]
    -- E commutes with h3Act mOp P on V 1 for P analytic on V 6 and g analytic on V 6
    have hE_comm : ∀ (mOp d' : ℤ) (P : F1ZSym) (g : H3ModForm),
        f1ZIsAnalytic mOp (h3Tube (V 6) rZ rTheta) P → h3ModIsAnalytic d' (h3ConeDom (V 6)) g →
        h3ModEqOn (h3ConeDom (V 1)) (E (h3Act mOp P g)) (h3Act mOp P (E g)) := by
      intro mOp d' P g hP6 hg6
      have hact_ana6 : h3ModIsAnalytic (mOp + d') (h3ConeDom (V 6)) (h3Act mOp P g) :=
        (hG1 (V 6) rZ rTheta (hOV 6) hrZ hrT).1 mOp d' P g hP6 hg6
      have hlhs2 : h3ModEqOn (h3ConeDom (V 2)) (tau i k s (E (h3Act mOp P g)))
          (h3Act mOp (ψ i k s 1 P) (w g)) := by
        have h1a := htau_ik_E (mOp + d') (h3Act mOp P g) hact_ana6
        have hjk5 := htau_semi j k 4 s hs mOp d' P g hP6 hg6
        have hPjk5 : f1ZIsAnalytic mOp (h3Tube (V 5) rZ rTheta) (ψ j k s 1 P) :=
          (hψ j k s hs 5 mOp P hP6).1 1 h1Da
        have hij4a : h3ModEqOn (h3ConeDom (V 4)) (tau i j s (tau j k s (h3Act mOp P g)))
            (tau i j s (h3Act mOp (ψ j k s 1 P) (tau j k s g))) := fun r qt hqt => by
          simp only [tau, h3ModSmul]
          rw [hSf_congr i j 3 s hs _ _ ((((hτ0 i j).1 5).1 _ _ hjk5).1) r qt hqt]
        have hij4b := htau_semi i j 3 s hs mOp d' (ψ j k s 1 P) (tau j k s g) hPjk5 (hτ_jk_ana d' g hg6)
        have hG1_4 := hG1 (V 4) rZ rTheta (hOV 4) hrZ hrT
        have hC4 := h3_f1ZIsAnalytic_tube_mono (hOV 4) (hVsubB 4) hCdata.1
        have hCs4 := h3_f1ZIsAnalytic_tube_mono (hOV 4) (hVsubB 4) hCstar_ana
        have hPik4 : f1ZIsAnalytic mOp (h3Tube (V 4) rZ rTheta) (ψ i k s 1 P) :=
          h3_f1ZIsAnalytic_tube_mono (hOV 4) (hVle 4 5 (by omega)) ((hψ i k s hs 5 mOp P hP6).1 1 h1Da)
        have hQ4 := hτ_ij_jk_ana d' g hg6
        have hw4 : h3ModEqOn (h3ConeDom (V 4)) (w (h3Act mOp P g))
            (h3Act mOp (ψ i k s 1 P) (w g)) := by
          intro r qt hqt
          have hstep1 := hG1_4.2.1 0 (f1ZAdjoint 0 (COp i j k s)) (f1ZAdjoint 0 (COp i j k s))
            _ _ (fun _ _ _ => rfl) (fun r' qt' hqt' => (hij4a r' qt' hqt').trans (hij4b r' qt' hqt'))
            r qt hqt
          have hstep2 := hG1_4.2.1 0 (f1ZAdjoint 0 (COp i j k s)) (f1ZAdjoint 0 (COp i j k s))
            _ _ (fun _ _ _ => rfl)
            (hG1_4.2.1 mOp _ _ (tau i j s (tau j k s g)) (tau i j s (tau j k s g))
              (hCdata.2.2.2.2 mOp P hP6) (fun _ _ _ => rfl)) r qt hqt
          have hP_CP : f1ZIsAnalytic (0 + mOp) (h3Tube (V 4) rZ rTheta)
              (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P)) :=
            h3_f1ZIsAnalytic_prod hF1 hC4 hPik4
          have hP_CP' : f1ZIsAnalytic mOp (h3Tube (V 4) rZ rTheta)
              (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P)) := by
            simpa only [zero_add] using hP_CP
          have hstep3a := hG1_4.2.2.2.2.2.2.2 mOp 0 d'
            (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P)) (f1ZAdjoint 0 (COp i j k s))
            (tau i j s (tau j k s g)) hP_CP' hCs4 hQ4
          have hstep3b := hG1_4.2.2.2.2.2.2.2 0 mOp (0 + d')
            (COp i j k s) (ψ i k s 1 P) (w g) hC4 hPik4
            (hG1_4.1 0 d' _ _ hCs4 hQ4)
          have hstep3d := hG1_4.2.2.2.2.2.2.2 0 0 (mOp + (0 + d'))
            (f1ZAdjoint 0 (COp i j k s)) (COp i j k s) (h3Act mOp (ψ i k s 1 P) (w g))
            hCs4 hC4 (hG1_4.1 mOp (0 + d') _ _ hPik4 (hG1_4.1 0 d' _ _ hCs4 hQ4))
          have hstep3e := hG1_4.2.1 0 _ _
            (h3Act mOp (ψ i k s 1 P) (w g)) (h3Act mOp (ψ i k s 1 P) (w g))
            (fun deg q hq => hCdata.2.2.1 deg q ⟨hq.1, hVsubB 4 hq.2.1, hq.2.2⟩)
            (fun _ _ _ => rfl) r qt hqt
          have hstep3f := hG1_4.2.2.1 (mOp + (0 + d')) (h3Act mOp (ψ i k s 1 P) (w g))
            (hG1_4.1 mOp (0 + d') _ _ hPik4 (hG1_4.1 0 d' _ _ hCs4 hQ4)) r qt hqt
          have hstep_b_eq : h3ModEqOn (h3ConeDom (V 4))
              (h3Act mOp (f1ZProd mOp 0 (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P))
                (f1ZAdjoint 0 (COp i j k s))) (tau i j s (tau j k s g)))
              (h3Act 0 (COp i j k s) (h3Act mOp (ψ i k s 1 P) (w g))) := fun r' qt' hqt' => by
            have ha1 : h3Act (mOp + 0) (f1ZProd mOp 0 (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P))
                  (f1ZAdjoint 0 (COp i j k s))) (tau i j s (tau j k s g)) r' qt'.1 qt'.2 =
                h3Act mOp (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P)) (w g) r' qt'.1 qt'.2 :=
              hstep3a r' qt' hqt'
            have ha2 : h3Act (0 + mOp) (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P)) (w g) r' qt'.1 qt'.2 =
                h3Act 0 (COp i j k s) (h3Act mOp (ψ i k s 1 P) (w g)) r' qt'.1 qt'.2 :=
              hstep3b r' qt' hqt'
            simp only [add_zero] at ha1
            simp only [zero_add] at ha2
            exact ha1.trans ha2
          have hstep4 := hG1_4.2.1 0 (f1ZAdjoint 0 (COp i j k s)) (f1ZAdjoint 0 (COp i j k s))
            _ _ (fun _ _ _ => rfl) hstep_b_eq r qt hqt
          have hstep3d' := hstep3d r qt hqt
          simp only [zero_add] at hstep3d'
          exact hstep1.trans (hstep2.trans (hstep4.trans (hstep3d'.symm.trans (hstep3e.trans hstep3f))))
        intro r qt hqt
        have hqt4 : qt ∈ h3ConeDom (V 4) := ⟨hVle 2 4 (by omega) hqt.1, hqt.2⟩
        exact (h1a r qt hqt).trans (hw4 r qt hqt4)
      have hrhs2 : h3ModEqOn (h3ConeDom (V 2)) (tau i k s (h3Act mOp P (E g)))
          (h3Act mOp (ψ i k s 1 P) (w g)) := by
        have hP3 := h3_f1ZIsAnalytic_tube_mono (hOV 3) (hVle 3 6 (by omega)) hP6
        have hsemi2 := htau_semi i k 1 s hs mOp d' P (E g) hP3 (hE_ana3 d' g hg6)
        have hcongr2 := h3_act_congr_right (h3_isOpen_coneDom (hOV 2)) mOp (ψ i k s 1 P)
          (htau_ik_E d' g hg6)
        exact fun r qt hqt => (hsemi2 r qt hqt).trans (hcongr2 r qt hqt)
      have heq2 : h3ModEqOn (h3ConeDom (V 2))
          (tau i k s (E (h3Act mOp P g))) (tau i k s (h3Act mOp P (E g))) :=
        fun r qt hqt => (hlhs2 r qt hqt).trans (hrhs2 r qt hqt).symm
      have hsr1 := hSRev_congr i k 0 s hs _ _ heq2
      have hinv_eq1 : h3ModEqOn (h3ConeDom (V 1))
          (tauInv i k s (tau i k s (E (h3Act mOp P g))))
          (tauInv i k s (tau i k s (h3Act mOp P (E g)))) := fun r qt hqt => by
        simp only [tauInv, h3ModSmul]
        rw [(((hτ0 i k).1 1).1 _ _ hsr1).2 r qt hqt]
      have hEact_ana3 := hE_ana3 (mOp + d') (h3Act mOp P g) hact_ana6
      have hactE_ana3 : h3ModIsAnalytic (mOp + d') (h3ConeDom (V 3)) (h3Act mOp P (E g)) :=
        (hG1 (V 3) rZ rTheta (hOV 3) hrZ hrT).1 mOp d' P (E g)
          (h3_f1ZIsAnalytic_tube_mono (hOV 3) (hVle 3 6 (by omega)) hP6) (hE_ana3 d' g hg6)
      intro r qt hqt
      have hL := htauInv_ik_tau (mOp + d') (E (h3Act mOp P g)) hEact_ana3 r qt hqt
      have hR := htauInv_ik_tau (mOp + d') (h3Act mOp P (E g)) hactE_ana3 r qt hqt
      exact hL.symm.trans ((hinv_eq1 r qt hqt).trans hR)
    -- E (0 • h3ModGen) = 0 • E h3ModGen on V 1
    have hE_smul0 : h3ModEqOn (h3ConeDom (V 1)) (E (h3ModSmul 0 h3ModGen))
        (h3ModSmul 0 (E h3ModGen)) := by
      have hgen6 := h3_modGen_analytic (hOV 6)
      have hjk0 := (h2 j k 0 0 h3ModGen h3ModGen hgen6 hgen6).2
      have hτjk5 := hτ_jk_ana 0 h3ModGen hgen6
      have hij_smul : h3ModEqOn (h3ConeDom (V 4)) (tau i j s (tau j k s (h3ModSmul 0 h3ModGen)))
          (h3ModSmul 0 (tau i j s (tau j k s h3ModGen))) := fun r qt hqt => by
        simp only [tau, h3ModSmul]
        rw [hSf_congr i j 3 s hs _ _ ((((hτ0 i j).1 5).1 _ _ hjk0).1) r qt hqt,
          hSf_congr i j 3 s hs _ _ ((((hτ0 i j).1 5).2.2.2.1 0 _).1) r qt hqt,
          ((hFwd i j 3).2.1 s hs 1 h1Da 0 0 _ _ ((((hτ0 i j).1 5).2.2.2.2 0 _ hτjk5).1)
            ((((hτ0 i j).1 5).2.2.2.2 0 _ hτjk5).1)).2 r qt hqt]
        simp only [h3ModSmul]; ring
      have hw0 : h3ModEqOn (h3ConeDom (V 4)) (w (h3ModSmul 0 h3ModGen))
          (h3ModSmul 0 (w h3ModGen)) := fun r qt hqt => by
        simp only [w]
        rw [h3_act_congr_right (h3_isOpen_coneDom (hOV 4)) 0 _ hij_smul r qt hqt,
          h3_act_smul_right]; rfl
      have hsr0 : h3ModEqOn (h3ConeDom (V 3)) (SRev i k s 1 (w (h3ModSmul 0 h3ModGen)))
          (h3ModSmul 0 (SRev i k s 1 (w h3ModGen))) := fun r qt hqt => by
        rw [hSRev_congr i k 2 s hs _ _ hw0 r qt hqt,
          (hRevProps i k 2 s hs).1 0 0 (w h3ModGen) (hw_ana 0 h3ModGen hgen6) r qt hqt]
      intro r qt hqt
      have hqt3 : qt ∈ h3ConeDom (V 3) := ⟨hVle 1 3 (by omega) hqt.1, hqt.2⟩
      simp only [E, tauInv, h3ModSmul]
      rw [(((hτ0 i k).1 3).1 _ _ hsr0).2 r qt hqt3,
        (((hτ0 i k).1 3).2.2.2.1 0 _).2 r qt hqt3]
      simp only [h3ModSmul]; ring
    -- Apply Schur's lemma on connected V 1 ⊆ V 6
    have hgen6 := h3_modGen_analytic (hOV 6)
    have hNE1 : (V 1).Nonempty := ⟨pt0.1, hVle 0 1 (by omega) hpt0.1⟩
    obtain ⟨cSchur, hcSchur, _⟩ := h3_schur_lemma_core (V 1) (V 6) E
      (hOV 1) hConn1 hNE1 (hOV 6) (hVle 1 6 (by omega))
      hE_cong hE_smul0
      (h3_modIsAnalytic_mono (hOV 1) (hVle 1 3 (by omega)) (hE_ana3 0 h3ModGen hgen6))
      (hE_comm 1 0 h3OpP0 h3ModGen (h3_opP0_analytic (hOV 6)) hgen6)
      (fun _ a => hE_comm 1 0 (h3OpDq a) h3ModGen (h3_opDq_analytic (hOV 6) a) hgen6)
      (fun _ _ d' g hg => hE_comm d' 0 (h3FormToSym d' g) h3ModGen
        (h3_formToSym_analytic (hOV 6) hg) hgen6)
    -- Push E g = cSchur • g on V 1 forward via tau i k s to V 0, then left-multiply by COp
    have hcomp_c : ∀ (d' : ℤ) (g : H3ModForm), h3ModIsAnalytic d' (h3ConeDom (V 6)) g →
        h3ModEqOn (h3ConeDom (V 0)) (tau i j s (tau j k s g))
          (h3ModSmul cSchur (h3Act 0 (COp i j k s) (tau i k s g))) := by
      intro d' g hg6
      have hE_eq1 := hcSchur d' g hg6
      have hτ_eq1 := (((hτ0 i k).1 1).1 _ _ hE_eq1).1
      have hSf_eq0 := hSf_congr0 i k 0 s hs _ _ hτ_eq1
      have htau_smul5 := (h2 i k d' cSchur g g hg6 hg6).2
      have hw_eq0 : h3ModEqOn (h3ConeDom (V 0)) (w g) (h3ModSmul cSchur (tau i k s g)) := by
        intro r qt hqt
        have hqt2 : qt ∈ h3ConeDom (V 2) := ⟨hVle 0 2 (by omega) hqt.1, hqt.2⟩
        have hqt5 : qt ∈ h3ConeDom (V 5) := ⟨hVle 0 5 (by omega) hqt.1, hqt.2⟩
        rw [← htau_ik_E d' g hg6 r qt hqt2]
        have hstep : tau i k s (E g) r qt.1 qt.2 = tau i k s (h3ModSmul cSchur g) r qt.1 qt.2 := by
          simp only [tau, h3ModSmul]; rw [hSf_eq0 r qt hqt]
        rw [hstep, htau_smul5 r qt hqt5]
      have hG1_0 := hG1 (V 0) rZ rTheta (hOV 0) hrZ hrT
      have hC0 := h3_f1ZIsAnalytic_tube_mono (hOV 0) (hVsubB 0) hCdata.1
      have hCs0 := h3_f1ZIsAnalytic_tube_mono (hOV 0) (hVsubB 0) hCstar_ana
      have hQ0 := h3_modIsAnalytic_mono (hOV 0) (hVle 0 4 (by omega)) (hτ_ij_jk_ana d' g hg6)
      intro r qt hqt
      have hL1 := hG1_0.2.2.1 d' _ hQ0 r qt hqt
      have hL2 := hG1_0.2.1 0 _ _ (tau i j s (tau j k s g)) (tau i j s (tau j k s g))
        (fun deg q hq => hCdata.2.2.2.1 deg q ⟨hq.1, hVsubB 0 hq.2.1, hq.2.2⟩)
        (fun _ _ _ => rfl) r qt hqt
      have hL3 := hG1_0.2.2.2.2.2.2.2 0 0 d' (COp i j k s) (f1ZAdjoint 0 (COp i j k s))
        (tau i j s (tau j k s g)) hC0 hCs0 hQ0 r qt hqt
      simp only [zero_add] at hL3
      have hR1 := h3_act_congr_right (h3_isOpen_coneDom (hOV 0)) 0 (COp i j k s) hw_eq0 r qt hqt
      have hR2 := h3_act_smul_right 0 (COp i j k s) cSchur (tau i k s g) r qt.1 qt.2
      exact hL1.symm.trans (hL2.symm.trans (hL3.trans (hR1.trans hR2)))
    -- Pin cSchur = 1 by evaluating at f = h3ModGen, r = 0, pt0 using hLead + hRatio + hrt_coc
    have hc_one : cSchur = 1 := by
      have hev := hcomp_c 0 h3ModGen hgen6 0 pt0 hpt0
      have hR : h3Act 0 (COp i j k s) (tau i k s h3ModGen) 0 pt0.1 pt0.2 = rootTrans i k s pt0.1 := by
        have hfu : f1FirstUnitClass (h3Tube (V 0) rZ rTheta) (COp i j k s) :=
          ⟨fun d' hd' q hq => hCdata.2.1.1 d' hd' q ⟨hq.1, hVsubB 0 hq.2.1, hq.2.2⟩,
            fun q hq => hCdata.2.1.2 q ⟨hq.1, hVsubB 0 hq.2.1, hq.2.2⟩⟩
        rw [h3_act_zero_firstUnit rfl hrZ hrT hfu (tau i k s h3ModGen) hpt0,
          h4 i k pt0 ⟨hpt0_5V, hpt0.2⟩]
      have hL : tau i j s (tau j k s h3ModGen) 0 pt0.1 pt0.2 = rootTrans i k s pt0.1 := by
        have hτjk_gen := (((hτ0 j k).1 6).2.2.2.2 0 h3ModGen hgen6).1
        have hSjk_ana5 := (((hFwd j k 4).1 s hs 0 _ hτjk_gen).2.1 1 h1Da).1
        let g_jk : H3ModForm := fun r q t =>
          h3HalfFormPull (χ j k s 1) (lam j k s 1) (J j k s 1)
            (h3ModPiece (τ0 j k h3ModGen) r) (q, t)
        have hg_eq0 : ∀ qt ∈ h3ConeDom (V 5), Sf j k s 1 (τ0 j k h3ModGen) 0 qt.1 qt.2 = g_jk 0 qt.1 qt.2 :=
          fun qt hqt => (((hFwd j k 4).1 s hs 0 _ hτjk_gen).2.1 1 h1Da).2.1 qt hqt
        have hτ0_eq5 : ∀ qt ∈ h3ConeDom (V 5),
            τ0 i j (Sf j k s 1 (τ0 j k h3ModGen)) 0 qt.1 qt.2 = τ0 i j g_jk 0 qt.1 qt.2 :=
          ((hτ0 i j).1 5).2.1 _ _ hg_eq0
        have hτSjk5 := (((hτ0 i j).1 5).2.2.2.2 0 _ hSjk_ana5).1
        have hpt0_4 : pt0 ∈ h3ConeDom (V 4) := ⟨hVle 0 4 (by omega) hpt0.1, hpt0.2⟩
        have hSf_ij_smul : Sf i j s 1 (τ0 i j (tau j k s h3ModGen)) 0 pt0.1 pt0.2 =
            (rootTrans j k s pt0.1 / eLead j k s) *
              Sf i j s 1 (τ0 i j (Sf j k s 1 (τ0 j k h3ModGen))) 0 pt0.1 pt0.2 := by
          rw [hSf_congr i j 3 s hs _ _ ((((hτ0 i j).1 5).2.2.2.1 _ _).1) 0 pt0 hpt0_4,
            ((hFwd i j 3).2.1 s hs 1 h1Da 0 _ _ _ hτSjk5 hτSjk5).2 0 pt0 hpt0_4]; rfl
        have hfl3 := ((hBdata i j).2.2.2.1 s hs 3).1
        have hχ5 : χ i j s 1 pt0.1 ∈ V 5 :=
          (hfl3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Da pt0.1 hpt0_4.1).1
        have hlam_ne : lam i j s 1 pt0.1 ≠ 0 :=
          (hfl3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Da pt0.1 (hVsubB 0 hpt0.1)).1
        have hqt5 : (χ i j s 1 pt0.1, lam i j s 1 pt0.1 * pt0.2) ∈ h3ConeDom (V 5) :=
          ⟨hχ5, mul_ne_zero hlam_ne hpt0.2⟩
        let ejk_mov : ℂ := h3HalfFormPull (χ j k s 1) (lam j k s 1) (J j k s 1)
          (h3ModPiece (τ0 j k h3ModGen) 0) (χ i j s 1 pt0.1, lam i j s 1 pt0.1 * pt0.2)
        have hpull_eq : Sf i j s 1 (τ0 i j (Sf j k s 1 (τ0 j k h3ModGen))) 0 pt0.1 pt0.2 =
            eLead i j s * ejk_mov := by
          rw [(((hFwd i j 3).1 s hs 0 _ hτSjk5).2.1 1 h1Da).2.1 pt0 hpt0_4]
          have hstep : h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
                (h3ModPiece (τ0 i j (Sf j k s 1 (τ0 j k h3ModGen))) 0) pt0 =
              h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
                (h3ModPiece (τ0 i j g_jk) 0) pt0 := by
            simp only [h3HalfFormPull, h3ModPiece]
            rw [hτ0_eq5 _ hqt5]
          exact hstep.trans (hLead i j k s hs)
        have hrat_jk : ejk_mov * rootTrans j k s pt0.1 = eLead j k s * rootTrans j k s (χ i j s 1 pt0.1) :=
          (hRatio j k s hs).2 _ hqt5
        simp only [tau, h3ModSmul]
        rw [hSf_ij_smul, hpull_eq]
        have he1 := heLead_ne i j s hs
        have he2 := heLead_ne j k s hs
        have hcoc := hrt_coc i j k s hs pt0.1 hpt0_4.1
        rw [← hcoc]
        have hmul_eq : (rootTrans i j s pt0.1 / eLead i j s) *
            ((rootTrans j k s pt0.1 / eLead j k s) * (eLead i j s * ejk_mov)) *
            (eLead i j s * eLead j k s) =
            (rootTrans i j s pt0.1 * rootTrans j k s (χ i j s 1 pt0.1)) *
            (eLead i j s * eLead j k s) := by
          calc
            (rootTrans i j s pt0.1 / eLead i j s) *
                ((rootTrans j k s pt0.1 / eLead j k s) * (eLead i j s * ejk_mov)) *
                (eLead i j s * eLead j k s)
              = rootTrans i j s pt0.1 * (ejk_mov * rootTrans j k s pt0.1) * eLead i j s := by
                  field_simp [he1, he2]
            _ = rootTrans i j s pt0.1 * (eLead j k s * rootTrans j k s (χ i j s 1 pt0.1)) * eLead i j s := by
                  rw [hrat_jk]
            _ = (rootTrans i j s pt0.1 * rootTrans j k s (χ i j s 1 pt0.1)) *
                (eLead i j s * eLead j k s) := by ring
        exact mul_right_cancel₀ (mul_ne_zero he1 he2) hmul_eq
      simp only [h3ModSmul] at hev
      rw [hL, hR] at hev
      have hmul : (cSchur - 1) * rootTrans i k s pt0.1 = 0 := by linear_combination -hev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hrt_ne i k s hs pt0.1 hpt0_5V))
    intro r qt hqt
    have h0 := hcomp_c d f hf6 r qt hqt
    simpa only [hc_one, h3ModSmul, one_mul] using h0
  · -- Joint passive holomorphy in (s, q, t) and uniform Gevrey-1 factorial bounds on compacts
    intro i j d f hf6
    have hbd := hBdata i j
    have hτf6 : h3ModIsAnalytic d (h3ConeDom (V 6)) (τ0 i j f) :=
      (((hτ0 i j).1 6).2.2.2.2 d f hf6).1
    have hcall4 := hG2 E_μ W D_a (V 4) (V 5) (V 6) V_B
      rZ rTheta (Bflat i j) (χ i j) (χInv i j) (lam i j) (J i j) hOW hConv hrZ hrT
      hbd.1 hbd.2.1 hbd.2.2.1 (fun s hs => (hbd.2.2.2.1 s hs 4).1)
      hbd.2.2.2.2.1 hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2
    have hG2_fam := hcall4.2.2.1 d (fun _ => τ0 i j f) (fun _ _ => hτf6)
      (fun r' q hq => ((hτf6.2.2.2.1 r').1 q.2 hq.2).comp analyticAt_snd)
      (fun _ K_W2 _ _ hKW2 hKW2sub => by
        obtain ⟨M, A, hM, hA, hG⟩ := hτf6.2.2.2.2 K_W2 hKW2 hKW2sub
        exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hG⟩⟩)
    have halpha_ana : AnalyticOnNhd ℂ (fun s => rootTrans i j s pt0.1 / eLead i j s) W := by
      intro s hs
      have hrt_s : AnalyticAt ℂ (fun u => rootTrans i j u pt0.1) s :=
        AnalyticAt.comp (f := fun u : E_μ => (u, pt0.1))
          (hrt_ana i j (s, pt0.1) ⟨hs, hVle 0 5 (by omega) hpt0.1⟩)
          (analyticAt_id.prod analyticAt_const)
      have hmap : AnalyticAt ℂ (fun u : E_μ => ((u, (1 : ℂ)), pt0.1)) s :=
        (analyticAt_id.prod analyticAt_const).prod analyticAt_const
      have hmemB : ((s, (1 : ℂ)), pt0.1) ∈ (W ×ˢ D_a) ×ˢ V_B := ⟨⟨hs, h1Da⟩, hVsubB 0 hpt0.1⟩
      have hJ_s : AnalyticAt ℂ (fun u => J i j u 1 pt0.1) s :=
        AnalyticAt.comp (f := fun u : E_μ => ((u, (1 : ℂ)), pt0.1))
          (hbd.2.2.2.2.2.2.2 _ hmemB) hmap
      have hlam_s : AnalyticAt ℂ (fun u => lam i j u 1 pt0.1) s :=
        AnalyticAt.comp (f := fun u : E_μ => ((u, (1 : ℂ)), pt0.1))
          (hbd.2.2.2.2.2.2.1 _ hmemB) hmap
      have hχk : ∀ k : Fin 2, AnalyticAt ℂ (fun u => χ i j u 1 pt0.1 k) s := fun k =>
        AnalyticAt.comp (f := fun u : E_μ => ((u, (1 : ℂ)), pt0.1))
          (hbd.2.2.2.2.1 k _ hmemB) hmap
      have hχ_s : AnalyticAt ℂ (fun u => χ i j u 1 pt0.1) s := by
        have hrew : (fun u : E_μ => χ i j u 1 pt0.1) = fun u =>
            χ i j u 1 pt0.1 0 • (Pi.single 0 (1 : ℂ) : H3ModQ) +
            χ i j u 1 pt0.1 1 • (Pi.single 1 (1 : ℂ) : H3ModQ) := by
          funext u; funext k; fin_cases k <;> simp
        rw [hrew]
        exact ((hχk 0).smul analyticAt_const).add ((hχk 1).smul analyticAt_const)
      have hfl4 := (hbd.2.2.2.1 s hs 4).1
      have hχ_in6 : χ i j s 1 pt0.1 ∈ V 6 :=
        (hfl4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Da pt0.1 (hVle 0 5 (by omega) hpt0.1)).1
      have hlam_ne : lam i j s 1 pt0.1 ≠ 0 :=
        (hfl4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Da pt0.1 (hVsubB 0 hpt0.1)).1
      have hτ0_ana := ((((hτ0 i j).1 6).2.2.2.2 0 h3ModGen (h3_modGen_analytic (hOV 6))).1.2.2.2.1 0).1
      have hτ0_s : AnalyticAt ℂ
          (fun u => τ0 i j h3ModGen 0 (χ i j u 1 pt0.1) (lam i j u 1 pt0.1 * pt0.2)) s :=
        AnalyticAt.comp (f := fun u : E_μ => (χ i j u 1 pt0.1, lam i j u 1 pt0.1 * pt0.2))
          (hτ0_ana (χ i j s 1 pt0.1, lam i j s 1 pt0.1 * pt0.2) ⟨hχ_in6, mul_ne_zero hlam_ne hpt0.2⟩)
          (hχ_s.prod (hlam_s.mul analyticAt_const))
      have heLead_s : AnalyticAt ℂ (fun u => eLead i j u) s := hJ_s.mul hτ0_s
      exact hrt_s.div heLead_s (heLead_ne i j s hs)
    refine ⟨fun r p hp => ?_, fun K_μ K_W hKμ hKμsub hKW hKWsub => ?_⟩
    · have hSf_p : AnalyticAt ℂ (fun x : E_μ × H3ModPt => Sf i j x.1 1 (τ0 i j f) r x.2.1 x.2.2) p :=
        AnalyticAt.comp (f := fun x : E_μ × H3ModPt => ((x.1, (1 : ℂ)), x.2))
          (hG2_fam.1 r ((p.1, (1 : ℂ)), p.2) ⟨⟨hp.1, h1Da⟩, hp.2⟩)
          ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
      exact ((halpha_ana p.1 hp.1).comp analyticAt_fst).mul hSf_p
    · let K_a : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1
      have hKa_comp : IsCompact K_a := isCompact_Icc.image Complex.continuous_ofReal
      have hKa_sub : K_a ⊆ D_a := by
        rintro _ ⟨t, ht, rfl⟩
        have hc := hConv h0Da h1Da (sub_nonneg.mpr ht.2) ht.1 (by ring)
        simpa [Complex.real_smul] using hc
      have hKa_star : ∀ a ∈ K_a, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * a ∈ K_a := by
        rintro _ ⟨u, hu, rfl⟩ t ht
        refine ⟨t * u, ⟨mul_nonneg ht.1 hu.1,
          ((mul_le_mul_of_nonneg_right ht.2 hu.1).trans_eq (one_mul u)).trans hu.2⟩, ?_⟩
        push_cast; rfl
      have h1Ka : (1 : ℂ) ∈ K_a := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      obtain ⟨M', A', hM', hA', hG'⟩ :=
        hG2_fam.2 K_μ K_a K_W hKμ hKμsub hKa_comp hKa_sub hKa_star hKW hKWsub
      obtain ⟨Cα, hCα⟩ := hKμ.exists_bound_of_continuousOn (halpha_ana.continuousOn.mono hKμsub)
      refine ⟨max Cα 0 * M', A', mul_nonneg (le_max_right Cα 0) hM', hA', fun s hs =>
        ⟨mul_nonneg (le_max_right Cα 0) hM', hA', fun r qt hqt => ?_⟩⟩
      have h1 : ‖rootTrans i j s pt0.1 / eLead i j s‖ ≤ max Cα 0 :=
        (hCα s hs).trans (le_max_left Cα 0)
      have h2 := (hG' (s, (1 : ℂ)) ⟨hs, h1Ka⟩).2.2 r qt hqt
      simp only [tau, h3ModSmul, norm_mul]
      calc
        ‖rootTrans i j s pt0.1 / eLead i j s‖ * ‖Sf i j s 1 (τ0 i j f) r qt.1 qt.2‖
          ≤ max Cα 0 * (M' * A' ^ r * (r.factorial : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (le_max_right Cα 0)
        _ = max Cα 0 * M' * A' ^ r * (r.factorial : ℝ) := by ring

private lemma h3_act_opP0_isAnalytic {V : Set H3ModQ} {g : H3ModForm}
    (hg : h3ModIsAnalytic 0 (h3ConeDom V) g) :
    h3ModIsAnalytic 1 (h3ConeDom V) (h3Act 1 h3OpP0 g) := by
  have heq_succ : ∀ (k : ℕ) (qt : H3ModPt), qt ∈ h3ConeDom V →
      h3Act 1 h3OpP0 g (k + 1) qt.1 qt.2 = (k : ℂ) * g k qt.1 qt.2 := by
    intro k qt hqt
    have hdiff : DifferentiableAt ℂ (h3ModPiece g k) qt :=
      ((hg.2.2.2.1 k).1 qt hqt).differentiableAt
    rw [h3_act_opP0_succ g k qt.1 qt.2 hqt.2 hdiff]
    have hline : HasDerivAt (fun c : ℂ => (qt.1, c * qt.2)) (0, qt.2) 1 := by
      have h1 : HasDerivAt (fun _ : ℂ => qt.1) 0 1 := hasDerivAt_const 1 qt.1
      have h2 : HasDerivAt (fun c : ℂ => c * qt.2) qt.2 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).mul_const qt.2
      exact h1.prodMk h2
    have hcomp : HasDerivAt (fun c : ℂ => h3ModPiece g k (qt.1, c * qt.2))
        (fderiv ℂ (h3ModPiece g k) qt (0, qt.2)) 1 := by
      have hpt : (qt.1, (1 : ℂ) * qt.2) = qt := by ext <;> simp
      have hdiff' : HasFDerivAt (h3ModPiece g k)
          (fderiv ℂ (h3ModPiece g k) qt) (qt.1, (1 : ℂ) * qt.2) := by
        rw [hpt]; exact hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt (1 : ℂ) hline
    have hsmul_fd : fderiv ℂ (h3ModPiece g k) qt (0, qt.2) =
        qt.2 * h3ModDt (h3ModPiece g k) qt := by
      have hvec : ((0 : H3ModQ), qt.2) = qt.2 • ((0 : H3ModQ), (1 : ℂ)) := by ext <;> simp
      rw [hvec, map_smul]; simp [h3ModDt]
    have hpow :=
      (hasDerivAt_zpow ((0 : ℤ) - (k : ℤ)) (1 : ℂ) (Or.inl one_ne_zero)).mul_const
        (g k qt.1 qt.2)
    have hev : (fun c : ℂ => h3ModPiece g k (qt.1, c * qt.2)) =ᶠ[𝓝 (1 : ℂ)]
        (fun c : ℂ => c ^ ((0 : ℤ) - (k : ℤ)) * g k qt.1 qt.2) :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds one_ne_zero) fun c hc =>
        (hg.2.2.2.1 k).2 qt hqt c hc
    have heq := (hcomp.congr_of_eventuallyEq hev.symm).unique hpow
    rw [hsmul_fd] at heq
    have heq' : qt.2 * h3ModDt (h3ModPiece g k) qt = -(k : ℂ) * g k qt.1 qt.2 := by
      simpa using heq
    linear_combination -heq'
  refine ⟨hg.1, hg.2.1, hg.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKW => ?_⟩
  · rcases r with _ | k
    · have hp : h3ModPiece (h3Act 1 h3OpP0 g) 0 = fun _ => 0 := by
        funext qt; exact h3_act_opP0_zero g qt.1 qt.2
      rw [hp]; exact analyticOnNhd_const
    · intro qt hqt
      have hev : (fun x : H3ModPt => (k : ℂ) * g k x.1 x.2) =ᶠ[𝓝 qt]
          h3ModPiece (h3Act 1 h3OpP0 g) (k + 1) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨h3ConeDom V, hg.1.mem_nhds hqt,
          fun x hx => (heq_succ k x hx).symm⟩
      exact (analyticAt_const.mul ((hg.2.2.2.1 k).1 qt hqt)).congr hev
  · rcases r with _ | k
    · intro qt _ c _; simp [h3ModPiece, h3_act_opP0_zero]
    · intro qt hqt c hc
      have hqt' : (qt.1, c * qt.2) ∈ h3ConeDom V := hg.2.1 qt hqt c hc
      simp only [h3ModPiece]
      rw [heq_succ k (qt.1, c * qt.2) hqt', heq_succ k qt hqt]
      have hhom := (hg.2.2.2.1 k).2 qt hqt c hc
      simp only [h3ModPiece] at hhom
      have hexp : (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = (0 : ℤ) - (k : ℤ) := by omega
      rw [hexp, hhom]; ring
  · obtain ⟨M, A, hM, hA, hG⟩ := hg.2.2.2.2 K hK hKW
    let A' : ℝ := max A 1
    have hA'1 : 1 ≤ A' := le_max_right A 1
    have hAA' : A ≤ A' := le_max_left A 1
    have hA'pos : 0 < A' := lt_of_lt_of_le zero_lt_one hA'1
    refine ⟨M, A', hM, hA'pos, fun r qt hqt => ?_⟩
    rcases r with _ | k
    · rw [h3_act_opP0_zero, norm_zero]; positivity
    · rw [heq_succ k qt (hKW hqt), norm_mul, Complex.norm_natCast]
      have h1 := hG k qt hqt
      have hAk : A ^ k ≤ A' ^ (k + 1) := by
        calc
          A ^ k ≤ A' ^ k := pow_le_pow_left₀ (le_of_lt hA) hAA' k
          _ = A' ^ k * 1 := (mul_one _).symm
          _ ≤ A' ^ k * A' := mul_le_mul_of_nonneg_left hA'1 (pow_nonneg (le_of_lt hA'pos) k)
          _ = A' ^ (k + 1) := (pow_succ A' k).symm
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      calc
        (k : ℝ) * ‖g k qt.1 qt.2‖
          ≤ ((k + 1 : ℕ) : ℝ) * (M * A ^ k * (k.factorial : ℝ)) :=
            mul_le_mul hk_le h1 (norm_nonneg _) (by positivity)
        _ = M * A ^ k * (((k + 1).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
        _ ≤ M * A' ^ (k + 1) * (((k + 1).factorial : ℕ) : ℝ) := by
            have hfac0 : 0 ≤ (((k + 1).factorial : ℕ) : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAk hM) hfac0

private lemma h3_act_opDq_isAnalytic_of_r0 {V : Set H3ModQ} {g : H3ModForm}
    (hg : h3ModIsAnalytic 0 (h3ConeDom V) g)
    (hhi : ∀ k : ℕ, 1 ≤ k → ∀ qt ∈ h3ConeDom V, g k qt.1 qt.2 = 0) (i : Fin 2) :
    h3ModIsAnalytic 1 (h3ConeDom V) (h3Act 1 (h3OpDq i) g) := by
  have h1_ana : AnalyticOnNhd ℂ (h3ModDq i (h3ModPiece g 0)) (h3ConeDom V) := fun qt hqt =>
    DirectionalDerivatives.analyticAt_directional ((hg.2.2.2.1 0).1 qt hqt) (Pi.single i 1, 0)
  have h1_hom : h3ModIsHomog 0 (h3ConeDom V) (h3ModDq i (h3ModPiece g 0)) := by
    intro qt hqt c hc
    have hqt' : (qt.1, c * qt.2) ∈ h3ConeDom V := hg.2.1 qt hqt c hc
    let sc : H3ModPt →L[ℂ] H3ModPt :=
      (ContinuousLinearMap.id ℂ H3ModQ).prodMap (c • ContinuousLinearMap.id ℂ ℂ)
    have hcomp := ((hg.2.2.2.1 0).1 (qt.1, c * qt.2) hqt').differentiableAt.hasFDerivAt.comp qt sc.hasFDerivAt
    change HasFDerivAt (fun x : H3ModPt => h3ModPiece g 0 (x.1, c * x.2)) _ qt at hcomp
    have hev : (fun x : H3ModPt => h3ModPiece g 0 (x.1, c * x.2)) =ᶠ[𝓝 qt] h3ModPiece g 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨h3ConeDom V, hg.1.mem_nhds hqt, fun x hx => by
        simpa [h3ModPiece] using (hg.2.2.2.1 0).2 x hx c hc⟩
    have heq := congrArg (fun L : H3ModPt →L[ℂ] ℂ => L (Pi.single i 1, 0))
      (hcomp.fderiv.symm.trans hev.fderiv_eq)
    simpa [h3ModDq, sc] using heq
  have hhi_act : ∀ k : ℕ, 1 ≤ k → ∀ qt ∈ h3ConeDom V, h3Act 1 (h3OpDq i) g (k + 1) qt.1 qt.2 = 0 := by
    intro k hk qt hqt
    rw [h3_act_opDq_succ]
    have hev : h3ModPiece g k =ᶠ[𝓝 qt] fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨h3ConeDom V, hg.1.mem_nhds hqt,
        fun x hx => hhi k hk x hx⟩
    simp [h3ModDq, hev.fderiv_eq]
  refine ⟨hg.1, hg.2.1, hg.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKW => ?_⟩
  · rcases r with _ | _ | k
    · have hp : h3ModPiece (h3Act 1 (h3OpDq i) g) 0 = fun _ => 0 := by
        funext qt; exact h3_act_opDq_zero i g qt.1 qt.2
      rw [hp]; exact analyticOnNhd_const
    · have hp : h3ModPiece (h3Act 1 (h3OpDq i) g) 1 = h3ModDq i (h3ModPiece g 0) := by
        funext qt; exact h3_act_opDq_succ i g 0 qt.1 qt.2
      rw [hp]; exact h1_ana
    · intro qt hqt
      have hev : (fun _ : H3ModPt => (0 : ℂ)) =ᶠ[𝓝 qt] h3ModPiece (h3Act 1 (h3OpDq i) g) (k + 2) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨h3ConeDom V, hg.1.mem_nhds hqt,
          fun x hx => (hhi_act (k + 1) (Nat.succ_pos k) x hx).symm⟩
      exact analyticAt_const.congr hev
  · rcases r with _ | _ | k
    · intro qt _ c _; simp [h3ModPiece, h3_act_opDq_zero]
    · intro qt hqt c hc
      simp only [h3ModPiece, h3_act_opDq_succ]
      simpa using h1_hom qt hqt c hc
    · intro qt hqt c hc
      have hqt' : (qt.1, c * qt.2) ∈ h3ConeDom V := hg.2.1 qt hqt c hc
      simp only [h3ModPiece]
      rw [hhi_act (k + 1) (Nat.succ_pos k) (qt.1, c * qt.2) hqt',
        hhi_act (k + 1) (Nat.succ_pos k) qt hqt, mul_zero]
  · by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun qt => ‖h3ModDq i (h3ModPiece g 0) qt‖) K :=
        (h1_ana.continuousOn.mono hKW).norm
      obtain ⟨q0, _, hmax⟩ := hK.exists_isMaxOn hKne hcont
      refine ⟨‖h3ModDq i (h3ModPiece g 0) q0‖, 1, norm_nonneg _, zero_lt_one, fun r qt hqt => ?_⟩
      rcases r with _ | _ | k
      · rw [h3_act_opDq_zero, norm_zero]; positivity
      · rw [h3_act_opDq_succ]; simpa using hmax hqt
      · rw [hhi_act (k + 1) (Nat.succ_pos k) qt (hKW hqt), norm_zero]; positivity
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ h => False.elim h⟩

private lemma h3_part4c_framed_uniq :
    ∀ (ι E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S]
      (W : Set E_S) (V : ι → Set H3ModQ) (Ov : ι → ι → Prop) (Vov : ι → ι → Set H3ModQ)
      (rZ rTheta : ℝ) (pt0 : H3ModPt) (ptOv : ι → ι → H3ModPt) (i0 : ι)
      (k : ι → E_S → F1ZSym → F1ZSym)
      (T : ι → ι → E_S → F1ZSym)
      (τs τt : ι → ι → E_S → H3ModForm → H3ModForm)
      (F1 F2 F1Inv : ι → E_S → H3ModForm → H3ModForm)
      (vSrc vTgt : E_S → ℂ),
      IsOpen W →
      (∀ i, IsOpen (V i) ∧ IsPreconnected (V i) ∧ (V i).Nonempty) →
      (∀ i j, Ov i j → IsOpen (Vov i j) ∧ Vov i j ⊆ V i ∩ V j ∧ ptOv i j ∈ h3ConeDom (Vov i j)) →
      (∀ i : ι, Relation.ReflTransGen Ov i0 i) →
      0 < rZ → 0 < rTheta → pt0 ∈ h3ConeDom (V i0) →
      (∀ i, ∀ s ∈ W,
        (∀ U : Set H3ModQ, IsOpen U → U ⊆ V i →
          (∀ f g, h3ModEqOn (h3ConeDom U) f g →
            h3ModEqOn (h3ConeDom U) (F1 i s f) (F1 i s g) ∧
            h3ModEqOn (h3ConeDom U) (F2 i s f) (F2 i s g) ∧
            h3ModEqOn (h3ConeDom U) (F1Inv i s f) (F1Inv i s g)) ∧
          (∀ mOp d P f, f1ZIsAnalytic mOp (h3Tube U rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom U) f →
            h3ModEqOn (h3ConeDom U) (F1 i s (h3Act mOp P f)) (h3Act mOp (k i s P) (F1 i s f)) ∧
            h3ModEqOn (h3ConeDom U) (F2 i s (h3Act mOp P f)) (h3Act mOp (k i s P) (F2 i s f)))) ∧
        (∀ (c : ℂ) f,
          h3ModEqOn (h3ConeDom (V i)) (F1 i s (h3ModSmul c f)) (h3ModSmul c (F1 i s f)) ∧
          h3ModEqOn (h3ConeDom (V i)) (F2 i s (h3ModSmul c f)) (h3ModSmul c (F2 i s f)) ∧
          h3ModEqOn (h3ConeDom (V i)) (F1Inv i s (h3ModSmul c f)) (h3ModSmul c (F1Inv i s f))) ∧
        (∀ d f, h3ModIsAnalytic d (h3ConeDom (V i)) f →
          h3ModIsAnalytic d (h3ConeDom (V i)) (F1 i s f) ∧
          h3ModIsAnalytic d (h3ConeDom (V i)) (F2 i s f) ∧
          h3ModIsAnalytic d (h3ConeDom (V i)) (F1Inv i s f) ∧
          h3ModEqOn (h3ConeDom (V i)) (F1Inv i s (F1 i s f)) f ∧
          h3ModEqOn (h3ConeDom (V i)) (F1 i s (F1Inv i s f)) f)) →
      (∀ i j, Ov i j → ∀ s ∈ W,
        f1FirstUnitClass (h3Tube (Vov i j) rZ rTheta) (T j i s) ∧
        h3ModIsAnalytic 0 (h3ConeDom (Vov i j)) (τs j i s h3ModGen) ∧
        (∀ g1 g2, h3ModEqOn (h3ConeDom (V i)) g1 g2 →
          h3ModEqOn (h3ConeDom (Vov i j)) (τt j i s g1) (τt j i s g2)) ∧
        (∀ (c : ℂ) f, h3ModEqOn (h3ConeDom (Vov i j)) (τt j i s (h3ModSmul c f))
          (h3ModSmul c (τt j i s f))) ∧
        (∀ d f, h3ModIsAnalytic d (h3ConeDom (V i)) f →
          h3ModEqOn (h3ConeDom (Vov i j)) (F1 j s (τs j i s f))
            (h3Act 0 (T j i s) (τt j i s (F1 i s f))) ∧
          h3ModEqOn (h3ConeDom (Vov i j)) (F2 j s (τs j i s f))
            (h3Act 0 (T j i s) (τt j i s (F2 i s f)))) ∧
        (τt j i s (F1 i s h3ModGen)) 0 (ptOv i j).1 (ptOv i j).2 ≠ 0) →
      (∀ s ∈ W, vSrc s ≠ 0 ∧ vTgt s ≠ 0 ∧
        (F1 i0 s (h3ModSmul (vSrc s) h3ModGen)) 0 pt0.1 pt0.2 = vTgt s ∧
        (F2 i0 s (h3ModSmul (vSrc s) h3ModGen)) 0 pt0.1 pt0.2 = vTgt s) →
      ∀ i, ∀ s ∈ W, ∀ d f, h3ModIsAnalytic d (h3ConeDom (V i)) f →
        h3ModEqOn (h3ConeDom (V i)) (F2 i s f) (F1 i s f) := by
  intro ι E_S _ _ W V Ov Vov rZ rTheta pt0 ptOv i0 k T τs τt F1 F2 F1Inv vSrc vTgt
    _ hV hOvDom hConnOv hrZ hrT hpt0 hF hOv hFrame i s hs
  -- For each chart j, E j := F1Inv j s ∘ F2 j s is a scalar c j • id on V j
  have hchart_scal : ∀ j : ι, ∃ c : ℂ, ∀ d f, h3ModIsAnalytic d (h3ConeDom (V j)) f →
      h3ModEqOn (h3ConeDom (V j)) (F2 j s f) (h3ModSmul c (F1 j s f)) := by
    intro j
    have hVj := hV j
    have hgen : h3ModIsAnalytic 0 (h3ConeDom (V j)) h3ModGen := h3_modGen_analytic hVj.1
    have hOW : IsOpen (h3ConeDom (V j)) := h3_isOpen_coneDom hVj.1
    have hFj := hF j s hs
    have hFjV := hFj.1 (V j) hVj.1 Set.Subset.rfl
    let E : H3ModForm → H3ModForm := fun f => F1Inv j s (F2 j s f)
    have hE_cong : ∀ f g, h3ModEqOn (h3ConeDom (V j)) f g → h3ModEqOn (h3ConeDom (V j)) (E f) (E g) :=
      fun f g heq => (hFjV.1 _ _ (hFjV.1 f g heq).2.1).2.2
    have hE_smul0 : h3ModEqOn (h3ConeDom (V j)) (E (h3ModSmul 0 h3ModGen))
        (h3ModSmul 0 (E h3ModGen)) := fun r qt hqt => by
      have h1 := (hFjV.1 _ _ (hFj.2.1 0 h3ModGen).2.1).2.2 r qt hqt
      have h2 := (hFj.2.1 0 (F2 j s h3ModGen)).2.2 r qt hqt
      exact h1.trans h2
    have hEg_ana : h3ModIsAnalytic 0 (h3ConeDom (V j)) (E h3ModGen) :=
      (hFj.2.2 0 _ (hFj.2.2 0 h3ModGen hgen).2.1).2.2.1
    -- Helper: F1 j s (h3Act mOp P (E h3ModGen)) = F2 j s (h3Act mOp P h3ModGen) on V j
    have hF1_eq_F2 : ∀ (mOp : ℤ) (P : F1ZSym), f1ZIsAnalytic mOp (h3Tube (V j) rZ rTheta) P →
        h3ModEqOn (h3ConeDom (V j)) (F1 j s (h3Act mOp P (E h3ModGen)))
          (F2 j s (h3Act mOp P h3ModGen)) := by
      intro mOp P hP
      have h1 := (hFjV.2 mOp 0 P (E h3ModGen) hP hEg_ana).1
      have h2 := h3_act_congr_right hOW mOp (k j s P)
        ((hFj.2.2 0 _ (hFj.2.2 0 h3ModGen hgen).2.1).2.2.2.2)
      have h3 := (hFjV.2 mOp 0 P h3ModGen hP hgen).2
      exact fun r qt hqt => (h1 r qt hqt).trans ((h2 r qt hqt).trans (h3 r qt hqt).symm)
    obtain ⟨c, hc, _⟩ := h3_schur_lemma_core (V j) (V j) E hVj.1 hVj.2.1 hVj.2.2 hVj.1 Set.Subset.rfl
      hE_cong hE_smul0 hEg_ana
      (fun r qt hqt => by
        have hP0_ana : h3ModIsAnalytic 1 (h3ConeDom (V j)) (h3Act 1 h3OpP0 (E h3ModGen)) :=
          h3_act_opP0_isAnalytic hEg_ana
        have h1 := (hFjV.1 _ _ (hF1_eq_F2 1 h3OpP0 (h3_opP0_analytic hVj.1))).2.2 r qt hqt
        have h2 := (hFj.2.2 1 _ hP0_ana).2.2.2.1 r qt hqt
        exact h1.symm.trans h2)
      (fun hhi a r qt hqt => by
        have hDq_ana : h3ModIsAnalytic 1 (h3ConeDom (V j)) (h3Act 1 (h3OpDq a) (E h3ModGen)) :=
          h3_act_opDq_isAnalytic_of_r0 hEg_ana hhi a
        have h1 := (hFjV.1 _ _ (hF1_eq_F2 1 (h3OpDq a) (h3_opDq_analytic hVj.1 a))).2.2 r qt hqt
        have h2 := (hFj.2.2 1 _ hDq_ana).2.2.2.1 r qt hqt
        exact h1.symm.trans h2)
      (fun c0 hc0 d f hf r qt hqt => by
        have hForm_eq : h3ModEqOn (h3ConeDom (V j))
            (h3Act d (h3FormToSym d f) (E h3ModGen)) (h3ModSmul c0 f) := fun r' qt' hqt' => by
          rw [h3_act_formToSym_congr (d := d) (f := f) hc0 r' qt' hqt',
            h3_act_smul_right, h3_act_formToSym_gen hf r' qt' hqt']; rfl
        have hForm_ana : h3ModIsAnalytic d (h3ConeDom (V j))
            (h3Act d (h3FormToSym d f) (E h3ModGen)) :=
          h3_modIsAnalytic_congr (h3_modIsAnalytic_smul c0 hf)
            (fun r' qt' hqt' => (hForm_eq r' qt' hqt').symm)
        have h1 := (hFjV.1 _ _ (hF1_eq_F2 d (h3FormToSym d f) (h3_formToSym_analytic hVj.1 hf))).2.2
          r qt hqt
        have h2 := (hFj.2.2 d _ hForm_ana).2.2.2.1 r qt hqt
        exact h1.symm.trans h2)
    refine ⟨c, fun d f hf r qt hqt => ?_⟩
    have h1 := (hFj.2.2 d _ (hFj.2.2 d f hf).2.1).2.2.2.2 r qt hqt
    have h2 := (hFjV.1 _ _ (hc d f hf)).1 r qt hqt
    have h3 := (hFj.2.1 c f).1 r qt hqt
    exact h1.symm.trans (h2.trans h3)
  choose cChart hcChart using hchart_scal
  -- Framing at (i0, pt0) pins cChart i0 = 1
  have hci0 : cChart i0 = 1 := by
    have hfr := hFrame s hs
    have hsm_ana : h3ModIsAnalytic 0 (h3ConeDom (V i0)) (h3ModSmul (vSrc s) h3ModGen) :=
      h3_modIsAnalytic_smul (vSrc s) (h3_modGen_analytic (hV i0).1)
    have hev := hcChart i0 0 (h3ModSmul (vSrc s) h3ModGen) hsm_ana 0 pt0 hpt0
    simp only [h3ModSmul] at hev
    rw [hfr.2.2.1, hfr.2.2.2] at hev
    have hmul : (cChart i0 - 1) * vTgt s = 0 := by linear_combination -hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hfr.2.1)
  -- Induction along the connected overlap chain Relation.ReflTransGen Ov i0 i
  have hci : cChart i = cChart i0 := by
    induction hConnOv i with
    | refl => rfl
    | @tail a b _ hab ih =>
      have hVov := hOvDom a b hab
      have hov := hOv a b hab s hs
      have hOWov : IsOpen (h3ConeDom (Vov a b)) := h3_isOpen_coneDom hVov.1
      have hsub_b : Vov a b ⊆ V b := hVov.2.1.trans Set.inter_subset_right
      have hFb_ov := (hF b s hs).1 (Vov a b) hVov.1 hsub_b
      have hgen_ov : h3ModIsAnalytic 0 (h3ConeDom (Vov a b)) h3ModGen := h3_modGen_analytic hVov.1
      have hgen_a : h3ModIsAnalytic 0 (h3ConeDom (V a)) h3ModGen := h3_modGen_analytic (hV a).1
      have hgen_b : h3ModIsAnalytic 0 (h3ConeDom (V b)) h3ModGen := h3_modGen_analytic (hV b).1
      -- Show F2 b s (τs b a s h3ModGen) = cChart b • F1 b s (τs b a s h3ModGen) on Vov a b
      let g : H3ModForm := τs b a s h3ModGen
      let P : F1ZSym := h3FormToSym 0 g
      have hP_ana : f1ZIsAnalytic 0 (h3Tube (Vov a b) rZ rTheta) P :=
        h3_formToSym_analytic hVov.1 hov.2.1
      have hact_eq : h3ModEqOn (h3ConeDom (Vov a b)) (h3Act 0 P h3ModGen) g :=
        h3_act_formToSym_gen hov.2.1
      have hF2b_eq : h3ModEqOn (h3ConeDom (Vov a b)) (F2 b s h3ModGen)
          (h3ModSmul (cChart b) (F1 b s h3ModGen)) := fun r qt hqt =>
        hcChart b 0 h3ModGen hgen_b r qt ⟨hsub_b hqt.1, hqt.2⟩
      have h1 : F2 b s g 0 (ptOv a b).1 (ptOv a b).2 =
          cChart b * F1 b s g 0 (ptOv a b).1 (ptOv a b).2 := by
        have hs1 := (hFb_ov.1 _ _ hact_eq).2.1 0 (ptOv a b) hVov.2.2
        have hs2 := (hFb_ov.2 0 0 P h3ModGen hP_ana hgen_ov).2 0 (ptOv a b) hVov.2.2
        have hs3 := h3_act_congr_right hOWov 0 (k b s P) hF2b_eq 0 (ptOv a b) hVov.2.2
        have hs4 := h3_act_smul_right 0 (k b s P) (cChart b) (F1 b s h3ModGen) 0 (ptOv a b).1 (ptOv a b).2
        have hs5 := (hFb_ov.2 0 0 P h3ModGen hP_ana hgen_ov).1 0 (ptOv a b) hVov.2.2
        have hs6 := (hFb_ov.1 _ _ hact_eq).1 0 (ptOv a b) hVov.2.2
        rw [← hs1, hs2, hs3, hs4, ← hs5, hs6]
      have h2 := (hov.2.2.2.2.1 0 h3ModGen hgen_a).1 0 (ptOv a b) hVov.2.2
      have h3 := (hov.2.2.2.2.1 0 h3ModGen hgen_a).2 0 (ptOv a b) hVov.2.2
      have h4 := hov.2.2.1 _ _ (hcChart a 0 h3ModGen hgen_a)
      have h5 := hov.2.2.2.1 (cChart a) (F1 a s h3ModGen)
      have h6 : h3ModEqOn (h3ConeDom (Vov a b)) (τt b a s (F2 a s h3ModGen))
          (h3ModSmul (cChart a) (τt b a s (F1 a s h3ModGen))) :=
        fun r qt hqt => (h4 r qt hqt).trans (h5 r qt hqt)
      have h7 := h3_act_congr_right hOWov 0 (T b a s) h6 0 (ptOv a b) hVov.2.2
      have h8 := h3_act_smul_right 0 (T b a s) (cChart a) (τt b a s (F1 a s h3ModGen))
        0 (ptOv a b).1 (ptOv a b).2
      have h9 := h3_act_zero_firstUnit rfl hrZ hrT hov.1 (τt b a s (F1 a s h3ModGen)) hVov.2.2
      rw [show g = τs b a s h3ModGen from rfl, h2, h3, h7, h8, h9] at h1
      have hmul : (cChart b - cChart a) * (τt b a s (F1 a s h3ModGen) 0 (ptOv a b).1 (ptOv a b).2) = 0 := by
        linear_combination -h1
      have hba : cChart b = cChart a :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hov.2.2.2.2.2)
      exact hba.trans ih
  intro d f hf r qt hqt
  have h0 := hcChart i d f hf r qt hqt
  simpa only [hci, hci0, h3ModSmul, one_mul] using h0

/-! ### Private Helpers for Part 4d (Strengthened Witnesses) -/

private lemma h3_witnessModAct_one {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModInFiltration 0 W v) :
    opModEqOn W (h3WitnessModAct f1ZOne v) v := by
  intro d x hx
  simp only [h3WitnessModAct]
  split_ifs with hd
  · set N : ℕ := (-d).toNat
    have hterm : ∀ k ∈ Finset.range (N + 1),
        f1ZOne (-(k : ℤ)) 0 ![x.2, 0, 0] * v (d + (k : ℤ)) x.1 x.2 =
        if k = 0 then v d x.1 x.2 else 0 := by
      intro k _
      rcases k with _ | k
      · simp [f1ZOne, f1OfDrop, f1DropOne]
      · have hle : -((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
        have hne : (0 - -((k + 1 : ℕ) : ℤ)).toNat ≠ 0 := by omega
        simp only [f1ZOne, f1OfDrop, f1DropOne, hle, ↓reduceIte, hne, zero_mul, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  · exact (hv d (not_le.mp hd) x hx).symm

private lemma h3_witnessModAct_prod_yIndep {W : Set ((ℂ × ℂ) × ℂ)} {P Q : F1ZSym} {v : OpModSec}
    (_hPy : ∀ d y1 y2 p, P d y1 p = P d y2 p) (hQy : ∀ d y1 y2 p, Q d y1 p = Q d y2 p) :
    opModEqOn W (h3WitnessModAct (f1ZProd 0 0 P Q) v)
      (h3WitnessModAct P (h3WitnessModAct Q v)) := by
  intro d x _
  simp only [h3WitnessModAct]
  split_ifs with hd
  · set N : ℕ := (-d).toNat
    have hprod_eval : ∀ r : ℕ,
        f1ZProd 0 0 P Q (-(r : ℤ)) 0 ![x.2, 0, 0] =
        ∑ a ∈ Finset.range (r + 1), P (-(a : ℤ)) 0 ![x.2, 0, 0] * Q (-((r - a : ℕ) : ℤ)) 0 ![x.2, 0, 0] := by
      intro r
      have hle : -(r : ℤ) ≤ 0 := by omega
      have hnat : (0 - -(r : ℤ)).toNat = r := by omega
      simp only [f1ZProd, f1OfDrop, zero_add, hle, hnat, ↓reduceIte, f1DropProd]
      refine Finset.sum_congr rfl fun a ha => ?_
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hterm : ∀ b ∈ Finset.range (r + 1 - a),
          f1MultiSum (r - a - b)
            (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece (f1ToDrop 0 P) a) (0, ![x.2, 0, 0]) *
              f1IterY α (f1Piece (f1ToDrop 0 Q) b) (0, ![x.2, 0, 0])) =
          if b = r - a then P (-(a : ℤ)) 0 ![x.2, 0, 0] * Q (-((r - a : ℕ) : ℤ)) 0 ![x.2, 0, 0]
          else 0 := by
        intro b hb
        have hble : b ≤ r - a := by have := Finset.mem_range.mp hb; omega
        have hms := h3_f1MultiSum_yIndep (r - a - b)
          (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1Piece (f1ToDrop 0 P) a) (0, ![x.2, 0, 0]) *
            f1IterY α (f1Piece (f1ToDrop 0 Q) b) (0, ![x.2, 0, 0]))
          (fun α hα => by
            have hp : f1Piece (f1ToDrop 0 Q) b = fun w : F1PhasePt => Q (0 - (b : ℤ)) 0 w.2 := by
              funext w; simp only [f1Piece, f1ToDrop]; exact hQy _ w.1 0 w.2
            rw [hp, h3_f1IterY_of_yIndep α hα (fun p => Q (0 - (b : ℤ)) 0 p), mul_zero])
        rw [hms]
        have hiff : r - a - b = 0 ↔ b = r - a := by omega
        by_cases hbr : b = r - a
        · simp only [hbr, Nat.sub_self, ↓reduceIte, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop,
            Pi.zero_apply, Function.iterate_zero_apply, Nat.factorial_zero, mul_one, Nat.cast_one,
            inv_one, one_mul, zero_sub]
        · have hne : r - a - b ≠ 0 := fun h => hbr (hiff.mp h)
          simp [hne, hbr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : r - a ∈ Finset.range (r + 1 - a) := Finset.mem_range.mpr (by omega)
      simp [hmem]
    symm
    have hinner : ∀ a ∈ Finset.range (N + 1),
        P (-(a : ℤ)) 0 ![x.2, 0, 0] *
          (if d + (a : ℤ) ≤ 0 then
            ∑ b ∈ Finset.range ((-(d + (a : ℤ))).toNat + 1),
              Q (-(b : ℤ)) 0 ![x.2, 0, 0] * v (d + (a : ℤ) + (b : ℤ)) x.1 x.2
          else 0) =
        ∑ r ∈ Finset.range (N + 1),
          if a ≤ r then
            P (-(a : ℤ)) 0 ![x.2, 0, 0] * Q (-((r - a : ℕ) : ℤ)) 0 ![x.2, 0, 0] *
              v (d + (r : ℤ)) x.1 x.2
          else 0 := by
      intro a ha
      have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hda : d + (a : ℤ) ≤ 0 := by omega
      have hnat : (-(d + (a : ℤ))).toNat = N - a := by omega
      simp only [hda, ↓reduceIte, hnat, Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ => r - a) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
      · intro r1 hr1 r2 hr2 heq; simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2; omega
      · intro b hb; refine ⟨a + b, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢; omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        have hadd : (a : ℤ) + ((r - a : ℕ) : ℤ) = (r : ℤ) := by omega
        rw [add_assoc, hadd]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [hprod_eval r, Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : Finset.filter (fun a => a ≤ r) (Finset.range (N + 1)) = Finset.range (r + 1) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  · rfl

private lemma h3_part4d_overlap_witness :
    ∃ (O : IndependentOperatorTuple Bool),
      O.OY false true ⊂ O.UY false ∧
      let h := idCalibratedAffineHom (opToCalibratedAffine O)
      (opCompDtgt O O h false false).Nonempty ∧
      (opCompDov O O h false true false true).Nonempty ∧
      (opCompD3 O O h false true false false true false).Nonempty ∧
      (∀ q ∈ opCompDov O O h false true false true, q ∈ O.OOp false true) := by
  let OY : Bool → Bool → Set (Fin 5 → ℂ) :=
    fun i j => if i = j then Set.univ else {y | y 0 ≠ 0}
  let O : IndependentOperatorTuple Bool := {
    UOp := fun _ => f1ConicSector
    OOp := fun i j => {q ∈ f1ConicSector | f1PhaseToContact q ∈ OY i j}
    O3Op := fun i j k =>
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ OY i j ∧ f1PhaseToContact q ∈ OY i k}
    O4Op := fun _ _ _ _ => f1ConicSector
    phiOp := fun _ _ P => P
    COp := fun _ _ _ => f1ZOne
    UY := fun _ => Set.univ
    OY := OY
    phiY := fun _ _ y => y
    alphaY := fun _ _ => 0
    cY := fun _ _ _ => 1
    u1Torsor := fun _ _ => f1ZOne
    u1Shift := fun _ _ _ => 0
    Q := fun _ _ _ _ => (false, 0)
    tau := fun _ _ _ _ _ => 0
    e0 := 1
    beta0 := 1
    modPatch := fun _ => (false, false)
    modDom := fun _ _ => Set.univ ×ˢ {t : ℂ | t ≠ 0}
    modAct := fun _ _ _ v => v
    tauMod := fun _ _ _ v => v
    rootTrans := fun _ _ _ _ _ _ => 1
    rootSquareId := fun _ _ _ _ _ _ => 1
    baseCanonFactor := fun _ _ _ => 1
    totalCanonCocycle := fun _ _ _ _ _ _ => 1
    coneLocSys := fun _ => f1TrivialConeLocalSystem
    coneFrame := fun _ => 1
    skyFrame := fun _ _ _ => 1
  }
  let q0 : F1PhasePt := (![1, 0, 0], ![1, 0, 0])
  have hq0_sec : q0 ∈ f1ConicSector := by simp [q0, f1ConicSector]
  have hq0_y : f1PhaseToContact q0 0 ≠ 0 := by simp [q0, f1PhaseToContact]
  have hq0_OY : ∀ i j, f1PhaseToContact q0 ∈ OY i j := fun i j => by
    simp only [OY]; split_ifs
    · trivial
    · exact hq0_y
  have hq0_map : ∀ i j, opCompPhaseMap O (idCalibratedAffineHom (opToCalibratedAffine O)) i j q0 = q0 := by
    intro i j
    simp only [opCompPhaseMap, idCalibratedAffineHom, opToCalibratedAffine, id_eq, atlasCoord, O,
      one_mul]
    ext a <;> fin_cases a <;> simp [q0, f1ContactToPhase, f1PhaseToContact]
  have hq0_symp : f1ContactSymplect (O.phiY false true) (O.cY false true) q0 = q0 := by
    simp only [f1ContactSymplect, O]
    ext a <;> fin_cases a <;> simp [q0, f1ContactToPhase, f1PhaseToContact]
  refine ⟨O, ?_, ⟨q0, ?_⟩, ⟨q0, ?_⟩, ⟨q0, ?_⟩, fun _ hq => hq.1⟩
  · refine ⟨Set.subset_univ _, fun hsub => ?_⟩
    have h0 : (0 : Fin 5 → ℂ) ∈ O.OY false true := hsub trivial
    simp [O, OY] at h0
  · refine ⟨hq0_sec, trivial, ?_, ?_⟩
    · simp [AtlasInChart, O, OY, idCalibratedAffineHom, opToCalibratedAffine]
    · rw [hq0_map false false]; exact hq0_sec
  · refine ⟨⟨hq0_sec, hq0_OY false true⟩, trivial, trivial, ?_, ?_, ?_, ?_⟩
    · simp [AtlasInChart, O, OY, idCalibratedAffineHom, opToCalibratedAffine]
    · simp [AtlasInChart, O, OY, idCalibratedAffineHom, opToCalibratedAffine]
    · rw [hq0_map false false]; exact ⟨hq0_sec, hq0_OY false true⟩
    · rw [hq0_symp, hq0_map true true]; exact hq0_sec
  · refine ⟨⟨hq0_sec, hq0_OY false true, hq0_OY false false⟩, trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩
    · simp [AtlasInChart, O, OY, idCalibratedAffineHom, opToCalibratedAffine]
    · simp [AtlasInChart, O, OY, idCalibratedAffineHom, opToCalibratedAffine]
    · simp [AtlasInChart, O, OY, idCalibratedAffineHom, opToCalibratedAffine]
    · rw [hq0_map false false]; exact ⟨hq0_sec, hq0_OY false true, hq0_OY false false⟩

/-- Complete proof of Proposition H.3 (`T_h_3_complete_point_objects_v1`). -/
theorem S_h_3_complete_point_objects_v1_v1
    (hH0 : T_p1p1_cech_H0)
    (hCoeffUnique : T_p1p1_cech_H0_coeff_unique)
    (hPoly : T_p1p1_cech_H0_poly_section)
    (hH1 : T_p1p1_cech_H1_vanish)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) :
    T_h_3_complete_point_objects_v1 := by
  refine ⟨h3_part1a hH0 hH1,
    h3_part1b hH0 hCoeffUnique hPoly hH1,
    h3_part1c hH0 hCoeffUnique hPoly hH1,
    h3_part1d hH0,
    h3_part2,
    h3_part3,
    ⟨h3_part4a_flattener, h3_part4a⟩,
    ⟨h3_schur_lemma, h3_part4b_descent hF1⟩,
    ?_, ?_⟩
  · -- (4c) Holomorphic global cone local system framed rigidity + unconditional framed semilinear uniqueness
    have hcone := hF3.2.2.2.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, h3_part4c_framed_uniq⟩
    · intro E_S _ _ W h _ hh hAna
      let f : E_S → ℂ := fun s => h s ((false, false), false) f1CalibratedConePt
      refine ⟨⟨f, hAna ((false, false), false) f1CalibratedConePt hcone.2.1, fun s hs => ?_⟩, ?_⟩
      · obtain ⟨c, hc, _⟩ := hcone.2.2.2.2.2.1 (h s) (hh s hs)
        have hfc : f s = c := hc.2 ((false, false), false) f1CalibratedConePt hcone.2.1
        rw [hfc]; exact hc
      · intro v hv hpres s hs I x hx
        exact hcone.2.2.2.2.2.2.2 ((false, false), false) f1CalibratedConePt (v s) (h s)
          hcone.2.1 (hh s hs) (hpres s hs) I x hx
    · intro e _
      refine ⟨hcone.2.2.2.2.2.2.1 2 (by norm_num), rfl, by norm_num⟩
    · refine ⟨fun s => 1 + s, by simp, fun s hs => ?_, ⟨(1 / 4 : ℂ), ?_, ?_⟩⟩
      · intro h0
        have hs1 : s = -1 := by linear_combination h0
        rw [Metric.mem_ball, dist_zero_right, hs1, norm_neg, norm_one] at hs
        norm_num at hs
      · rw [Metric.mem_ball, dist_zero_right]
        norm_num
      · norm_num
    · intro W r hconn hcont h0W hr0 hsq s hs
      by_contra hne
      have hrm : r s = -1 := by
        have h1 : (r s - 1) * (r s + 1) = 0 := by linear_combination hsq s hs
        rcases mul_eq_zero.mp h1 with h1' | h2'
        · exact False.elim (hne (sub_eq_zero.mp h1'))
        · linear_combination h2'
      have hsub : r '' W ⊆ Metric.ball (1 : ℂ) 1 ∪ Metric.ball (-1 : ℂ) 1 := by
        rintro z ⟨t, ht, rfl⟩
        have h1 : (r t - 1) * (r t + 1) = 0 := by linear_combination hsq t ht
        rcases mul_eq_zero.mp h1 with h1' | h2'
        · have ht1 : r t = 1 := sub_eq_zero.mp h1'
          rw [ht1]; exact Or.inl (by simp)
        · have ht2 : r t = -1 := by linear_combination h2'
          rw [ht2]; exact Or.inr (by simp)
      have hpre : IsPreconnected (r '' W) := hconn.image r hcont
      obtain ⟨z, _, hz1, hz2⟩ := hpre (Metric.ball (1 : ℂ) 1) (Metric.ball (-1 : ℂ) 1)
        Metric.isOpen_ball Metric.isOpen_ball hsub
        ⟨1, ⟨0, h0W, hr0⟩, by simp⟩ ⟨-1, ⟨s, hs, hrm⟩, by simp⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz1 hz2
      have h2 : (2 : ℝ) = ‖(z - (-1 : ℂ)) - (z - 1)‖ := by
        have heq : (z - (-1 : ℂ)) - (z - 1) = (2 : ℂ) := by ring
        rw [heq]; norm_num
      have hlt : ‖(z - (-1 : ℂ)) - (z - 1)‖ < 2 :=
        lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
      linarith
  · -- (4d) Strengthened associator-descent witness + 2-chart proper-overlap sanity witness
    refine ⟨?_, h3_part4d_overlap_witness⟩
    let b : Bool → Bool → ℂ := fun i j => if i = false ∧ j = true then 1 else 0
    let c : Bool → Bool → Bool → ℂ := fun i j k => b i j + b j k - b i k
    let COp : Bool → Bool → Bool → F1ZSym := fun i j k => h3ExpP0Inv (c i j k)
    let modAct : Bool → F1ZSym → OpModSec → OpModSec := fun _ P v => h3WitnessModAct P v
    let tauMod : Bool → Bool → OpModSec → OpModSec := fun i j v =>
      h3WitnessModAct (h3ExpP0Inv (b i j)) v
    let tauModInv : Bool → Bool → OpModSec → OpModSec := fun i j v =>
      h3WitnessModAct (h3ExpP0Inv (-b i j)) v
    have hOpen : IsOpen f1ConicSector :=
      isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
    refine ⟨COp, modAct, tauMod, tauModInv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j k
      refine ⟨h3_expP0Inv_analytic _, h3_expP0Inv_firstUnit _, ?_, ?_⟩
      · intro d q hq
        rw [h3_f1ZProd_congr_left hOpen (h3_expP0Inv_adjoint (c i j k)) d q hq,
          h3_expP0Inv_prod (-c i j k) (c i j k) d q hq, neg_add_cancel,
          h3_expP0Inv_zero d q hq]
      · intro d q hq
        rw [h3_f1ZProd_congr_right hOpen (h3_expP0Inv_adjoint (c i j k)) d q hq,
          h3_expP0Inv_prod (c i j k) (-c i j k) d q hq, add_neg_cancel,
          h3_expP0Inv_zero d q hq]
    · intro i j k l d q hq
      rw [h3_expP0Inv_prod (c i j k) (c i k l) d q hq,
        h3_expP0Inv_prod (c j k l) (c i j l) d q hq]
      have hce : c i j k + c i k l = c j k l + c i j l := by simp only [c]; ring
      rw [hce]
    · intro _
      refine ⟨fun v hv => h3_witnessModAct_one hv,
        fun P Q v _ _ hPy hQy _ => h3_witnessModAct_prod_yIndep hPy hQy,
        fun P v1 v2 d x _ => by
          simp only [modAct, h3WitnessModAct, opModAdd]
          split_ifs
          · rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
          · simp,
        fun c0 P v d x _ => by
          simp only [modAct, h3WitnessModAct, opModSmul]
          split_ifs
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          · simp,
        fun k P v _ hfv d hd x hx => by
          simp only [modAct, h3WitnessModAct]
          split_ifs
          · refine Finset.sum_eq_zero fun j _ => ?_
            rw [hfv (d + (j : ℤ)) (by omega) x hx, mul_zero]
          · rfl⟩
    · intro i j
      refine ⟨fun v1 v2 d x _ => by
          simp only [tauMod, h3WitnessModAct, opModAdd]
          split_ifs
          · rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
          · simp,
        fun c0 v d x _ => by
          simp only [tauMod, h3WitnessModAct, opModSmul]
          split_ifs
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          · simp,
        fun k v hfv d hd x hx => by
          simp only [tauMod, h3WitnessModAct]
          split_ifs
          · refine Finset.sum_eq_zero fun r _ => ?_
            rw [hfv (d + (r : ℤ)) (by omega) x hx, mul_zero]
          · rfl,
        fun v hv => ⟨fun d x hx => by
          dsimp only [tauModInv, tauMod]
          rw [h3_witnessModAct_exp_comp (-b i j) (b i j) v d x.1 x.2, neg_add_cancel]
          have h0 : h3WitnessModAct (h3ExpP0Inv 0) v d x.1 x.2 =
              h3WitnessModAct f1ZOne v d x.1 x.2 := by
            simp only [h3WitnessModAct]
            split_ifs
            · refine Finset.sum_congr rfl fun r _ => ?_
              rw [h3_expP0Inv_zero (-(r : ℤ)) (0, ![x.2, 0, 0]) (by simpa [f1ConicSector] using hx.2)]
            · rfl
          rw [h0, h3_witnessModAct_one hv d x hx],
        fun d x hx => by
          dsimp only [tauModInv, tauMod]
          rw [h3_witnessModAct_exp_comp (b i j) (-b i j) v d x.1 x.2, add_neg_cancel]
          have h0 : h3WitnessModAct (h3ExpP0Inv 0) v d x.1 x.2 =
              h3WitnessModAct f1ZOne v d x.1 x.2 := by
            simp only [h3WitnessModAct]
            split_ifs
            · refine Finset.sum_congr rfl fun r _ => ?_
              rw [h3_expP0Inv_zero (-(r : ℤ)) (0, ![x.2, 0, 0]) (by simpa [f1ConicSector] using hx.2)]
            · rfl
          rw [h0, h3_witnessModAct_one hv d x hx]⟩⟩
    · intro i v hv d x hx
      have hbi : b i i = 0 := by cases i <;> simp [b]
      dsimp only [tauMod]
      rw [hbi]
      have h0 : h3WitnessModAct (h3ExpP0Inv 0) v d x.1 x.2 =
          h3WitnessModAct f1ZOne v d x.1 x.2 := by
        simp only [h3WitnessModAct]
        split_ifs
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [h3_expP0Inv_zero (-(r : ℤ)) (0, ![x.2, 0, 0]) (by simpa [f1ConicSector] using hx.2)]
        · rfl
      rw [h0, h3_witnessModAct_one hv d x hx]
    · intro i j k v _ d x _
      dsimp only [tauMod, modAct, COp]
      rw [h3_witnessModAct_exp_comp (b i j) (b j k) v d x.1 x.2,
        h3_witnessModAct_exp_comp (c i j k) (b i k) v d x.1 x.2]
      have hcb : c i j k + b i k = b i j + b j k := by simp only [c]; ring
      rw [hcb]
    · refine ⟨false, true, false, (0, ![1, 0, 0]), by simp [f1ConicSector], ?_⟩
      simp [COp, c, b, h3ExpP0Inv, f1OfDrop]

end ProjectiveTwistorEinsteinGerms.Cards

end
